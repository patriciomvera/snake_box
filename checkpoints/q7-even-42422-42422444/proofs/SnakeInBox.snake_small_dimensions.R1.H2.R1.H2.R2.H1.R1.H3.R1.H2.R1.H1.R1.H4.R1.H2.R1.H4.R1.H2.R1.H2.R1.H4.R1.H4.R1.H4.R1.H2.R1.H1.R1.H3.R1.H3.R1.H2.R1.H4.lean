import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s41414 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 2105585) (lf 9224047651573859532808) (lf 1138821)) (node (lf 270365) (lf 9372080975723843518480) (lf 8707773023381373927466) (lf 270365)) (node (lf 1056831) (lf 9371729710346070769708) (lf 1056831) (lf 1056831)) (node (lf 8389369933) (lf 765700456868823054) (lf 8389369933) (lf 8389369933))) (node (node (lf 95118293049483) (lf 3522857) (lf 7748542315054057996300) (lf 95118293049483)) (node (lf 129205167022219) (lf 9150666008041444212760) (lf 129205167022219) (lf 129205167022219)) (node (lf 128107132035269) (lf 7527172400960118521908) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241445) (lf 1062938032812687382) (lf 15638241445) (lf 15638241445))) (node (node (lf 7674638256168252833928) (lf 3539291) (lf 7748380189865518874644) (lf 7674638256168252833928)) (node (lf 3288702993) (lf 8855355975473992138780) (lf 3288702993) (lf 3288702993)) (node (lf 13893197967) (lf 9298276018015710412876) (lf 13893197967) (lf 13893197967)) (node (lf 1957999) (lf 909818394999078950) (lf 1957999) (lf 1957999))) (node (node (lf 1269787) (lf 5829873768000938803216) (lf 7748398207562563272730) (lf 1269787)) (node (lf 16711622809) (lf 9150503881753393463326) (lf 16711622809) (lf 16711622809)) (node (lf 14564384919) (lf 945844441561317384) (lf 14564384919) (lf 14564384919)) (node (lf 1153058409375531192) (lf 1126010968322555978) (lf 1153058409375531192) (lf 1153058409375531192)))) (node (node (node (lf 188431) (lf 3408145) (lf 882780301540491272) (lf 188431)) (node (lf 125906229469349) (lf 9371648634557661675544) (lf 945863681672626244) (lf 125906229469349)) (node (lf 2105533) (lf 9150503889449974857772) (lf 2105533) (lf 2105533)) (node (lf 6376087583) (lf 1071934784021995534) (lf 6376087583) (lf 6376087583))) (node (node (lf 7527046286980976582794) (lf 3473717) (lf 7453160223793056235534) (lf 7527046286980976582794)) (node (lf 90673421238059478307602444) (lf 8043492070646436053020) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 981897982156300426) (lf 8043681238323460374586) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 136905372803241) (lf 882794047985975322) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 99516339626117) (lf 3309935) (lf 7453223278585886048278) (lf 99516339626117)) (node (lf 1491124) (lf 7527028273677414498334) (lf 1491124) (lf 1491124)) (node (lf 14027448525) (lf 9298276022413756923988) (lf 14027448525) (lf 14027448525)) (node (lf 1080995317913600174) (lf 882798996258062378) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 102815008776331) (lf 6641539514444890226704) (lf 6272640672762163413028) (lf 102815008776331)) (node (lf 12819325083) (lf 9372080983420424912926) (lf 12819325083) (lf 12819325083)) (node (lf 8120901657) (lf 725160913262510092) (lf 8120901657) (lf 8120901657)) (node (lf 140204578660539) (lf 1071986461069115425) (lf 140204578660539) (lf 140204578660539)))) (node (node (node (lf 92919001391241) (lf 3490073) (lf 6272532573176966791180) (lf 92919001391241)) (node (lf 22542605918217) (lf 7379454317788934766616) (lf 9224435001823744327762) (lf 22542605918217)) (node (lf 112713432342661) (lf 7379508373079091216430) (lf 112713432342661) (lf 112713432342661)) (node (lf 778333) (lf 882786895388745748) (lf 778333) (lf 778333))) (node (node (lf 113810124972175) (lf 3195205) (lf 8707628892800135020558) (lf 113810124972175)) (node (lf 8707709976289488486564) (lf 6715398554930970476572) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306155323595) (lf 9372026955618059157562) (lf 130306155323595) (lf 130306155323595)) (node (lf 16846250155) (lf 1125988427864424474) (lf 16846250155) (lf 16846250155))) (node (node (lf 3691241495) (lf 3539321) (lf 8560172038198548529174) (lf 3691241495)) (node (lf 101716973625493) (lf 7379481342685233922078) (lf 101716973625493) (lf 101716973625493)) (node (lf 14631469267) (lf 88519813898248) (lf 14631469267) (lf 14631469267)) (node (lf 9445818464107209818288) (lf 1125993373518610465) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 85837127663781805736280084) (lf 9371720687753653223440) (lf 9224281854147646013476) (lf 85837127663781805736280084)) (node (lf 12685107381) (lf 8043618178033072422952) (lf 12685107381) (lf 12685107381)) (node (lf 52232909840411) (lf 882794047046451212) (lf 52232909840411) (lf 52232909840411)) (node (lf 68727329235005) (lf 5239505895649074839560) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 11476885643) (lf 3440927) (lf 675616917704327180) (lf 11476885643)) (node (lf 8560118005452542083208) (lf 7379517368183718068248) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1753288) (lf 8855364992568851546158) (lf 1753288) (lf 1753288)) (node (lf 2105567) (lf 738672804677034006) (lf 2105567) (lf 2105567))) (node (node (lf 26939175837705) (lf 3457357) (lf 9224434964440348983310) (lf 26939175837705)) (node (lf 96218744414351) (lf 8043600157037493141532) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854107422429315212) (lf 9372081006510169096264) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104396091621) (lf 1062939679260966945) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 31337759301641) (lf 3539327) (lf 8781695096670051434518) (lf 31337759301641)) (node (lf 8120639543) (lf 7379535385880762466334) (lf 8120639543) (lf 8120639543)) (node (lf 121510330785941) (lf 725160912994074632) (lf 121510330785941) (lf 121510330785941)) (node (lf 17114800343) (lf 141300398456900) (lf 17114800343) (lf 17114800343))) (node (node (lf 34636696870927) (lf 7600977371862391160848) (lf 909818391979180070) (lf 34636696870927)) (node (lf 8523341871) (lf 9150512894450206359592) (lf 8523341871) (lf 8523341871)) (node (lf 138003676356811) (lf 141296640360460) (lf 138003676356811) (lf 138003676356811)) (node (lf 115457138711704186097745982) (lf 639585921662042120) (lf 115457138711704186097745982) (lf 115457138711704186097745982))))) (node (node (node (node (lf 11074084997) (lf 3350935) (lf 8560027915313891016712) (lf 11074084997)) (node (lf 1319069) (lf 6420169582758764707864) (lf 9224317886243199926314) (lf 1319069)) (node (lf 466993) (lf 9371756731943835041836) (lf 466993) (lf 466993)) (node (lf 14832853197) (lf 1157532865903755278) (lf 14832853197) (lf 14832853197))) (node (node (lf 95117487743109) (lf 3309867) (lf 945832895347048460) (lf 95117487743109)) (node (lf 1053944578930204810) (lf 9372080980121890029592) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1663051) (lf 9298077846437966217268) (lf 1663051) (lf 1663051)) (node (lf 1062977070777794724) (lf 88520753315862) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 46732801155093) (lf 3440993) (lf 8560235087493820203028) (lf 46732801155093)) (node (lf 7583703057) (lf 8043735265026314502172) (lf 7583703057) (lf 7583703057)) (node (lf 14966972559) (lf 9298140911126400680014) (lf 14966972559) (lf 14966972559)) (node (lf 69826438094895) (lf 1157552658723962918) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 50031738740763) (lf 6862891436130552741904) (lf 7748515301152875118618) (lf 50031738740763)) (node (lf 67624193450027) (lf 8855364983772758523934) (lf 67624193450027) (lf 67624193450027)) (node (lf 14430134423) (lf 1157552656710696968) (lf 14430134423) (lf 14430134423)) (node (lf 69827377979451) (lf 1157554860700041298) (lf 69827377979451) (lf 69827377979451)))) (node (node (node (lf 1677860873) (lf 3522833) (lf 909801899304763400) (lf 1677860873)) (node (lf 810742502202318980) (lf 6641539518842936737816) (lf 1126007667170377796) (lf 810742502202318980)) (node (lf 1450145) (lf 9371873825534146887724) (lf 1450145) (lf 1450145)) (node (lf 6375989279) (lf 141296774578190) (lf 6375989279) (lf 6375989279))) (node (node (lf 2080514063) (lf 3473723) (lf 675618017215954958) (lf 2080514063)) (node (lf 95119232770189) (lf 9371657643955939688476) (lf 95119232770189) (lf 95119232770189)) (node (lf 1679437) (lf 9371864826031473524794) (lf 1679437) (lf 1679437)) (node (lf 1117024664621449384) (lf 945840589646340122) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 810733705035423876) (lf 3441009) (lf 738672810045767702) (lf 810733705035423876)) (node (lf 33538661720085) (lf 6862963501421172195358) (lf 33538661720085) (lf 33538661720085)) (node (lf 14027432137) (lf 9372081014206750490710) (lf 14027432137) (lf 14027432137)) (node (lf 62129856946281) (lf 1157536166317735978) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 837756402579759242) (lf 7822131135164449013776) (lf 8560036937906308562980) (lf 837756402579759242)) (node (lf 16845856939) (lf 8855211866882985787432) (lf 16845856939) (lf 16845856939)) (node (lf 14564384921) (lf 1157507577001721868) (lf 14564384921) (lf 14564384921)) (node (lf 1144052860663316666) (lf 141303082811500) (lf 1144052860663316666) (lf 1144052860663316666)))) (node (node (node (lf 756688309946753156) (lf 3244315) (lf 639588120685297676) (lf 756688309946753156)) (node (lf 89464347826477860678582280) (lf 6862963498122637312024) (lf 1062977063193772136) (lf 89464347826477860678582280)) (node (lf 125908377247941) (lf 8855274920576303972398) (lf 125908377247941) (lf 125908377247941)) (node (lf 761945) (lf 945837291111456788) (lf 761945) (lf 761945))) (node (node (lf 113811198697611) (lf 3408201) (lf 882783600075374606) (lf 113811198697611)) (node (lf 8707709976289488437388) (lf 7600842270470639566876) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 112713566560397) (lf 8855355999663247949896) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727060930605) (lf 1157516374705487908) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 100615985504407) (lf 3391869) (lf 7748542320551616135190) (lf 100615985504407)) (node (lf 12416639143) (lf 8043564129339985739806) (lf 12416639143) (lf 12416639143)) (node (lf 46734814781461) (lf 141302814277665) (lf 46734814781461) (lf 46734814781461)) (node (lf 958547) (lf 1157536168062566468) (lf 958547) (lf 958547))) (node (node (lf 103914386186381) (lf 7822230214356251344912) (lf 945846089486581796) (lf 103914386186381)) (node (lf 12685058221) (lf 9371783751342576058408) (lf 12685058221) (lf 12685058221)) (node (lf 67626072694811) (lf 945832893064945676) (lf 67626072694811) (lf 67626072694811)) (node (lf 114852675792886373586534460) (lf 7748263089678137262088) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 1155085) (lf 3195173) (lf 7748326142271943819276) (lf 1155085)) (node (lf 32438747504683) (lf 7822320290746845429784) (lf 32438747504683) (lf 32438747504683)) (node (lf 12101532535098593321028) (lf 8855392014166615818286) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 2105565) (lf 765694402843910166) (lf 2105565) (lf 2105565))) (node (node (lf 82209907429036952849072140) (lf 3457359) (lf 6051207677487115059220) (lf 82209907429036952849072140)) (node (lf 105015105872015) (lf 7822257242551085383708) (lf 105015105872015) (lf 105015105872015)) (node (lf 61029271330891) (lf 8043735291414593568844) (lf 61029271330891) (lf 61029271330891)) (node (lf 139104396091565) (lf 1157555957124677668) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 84626873552489231146975240) (lf 6346364587667236257808) (lf 1071939182471790614) (lf 84626873552489231146975240)) (node (lf 3825541145) (lf 7896044219945569435678) (lf 3825541145) (lf 3825541145)) (node (lf 990910679573217476) (lf 675614719553486856) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 17047683286) (lf 945866983227408458) (lf 17047683286) (lf 17047683286))) (node (node (lf 52228882882575) (lf 9298077826646756917264) (lf 945847188998209574) (lf 52228882882575)) (node (lf 12819325087) (lf 9298140890235679752232) (lf 12819325087) (lf 12819325087)) (node (lf 138003407855771) (lf 725160913396727822) (lf 138003407855771) (lf 138003407855771)) (node (lf 17114816703) (lf 7748299118475156291592) (lf 17114816703) (lf 17114816703))))) (node (node (node (node (lf 13221601413) (lf 3514795) (lf 9224119709167897591816) (lf 13221601413)) (node (lf 29140078370853) (lf 7526974227183351070744) (lf 1125993373519216682) (lf 29140078370853)) (node (lf 1564861) (lf 7527172396562072010796) (lf 1564861) (lf 1564861)) (node (lf 16980353237) (lf 945844441963970574) (lf 16980353237) (lf 16980353237))) (node (node (lf 112711552868493) (lf 3457325) (lf 1125976880844800012) (lf 112711552868493)) (node (lf 24741897609229) (lf 6641539521041959993372) (lf 24741897609229) (lf 24741897609229)) (node (lf 181424653697099) (lf 9298113875234985246772) (lf 181424653697099) (lf 181424653697099)) (node (lf 62129453998121) (lf 738675003700289562) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1243039680132481045) (lf 3539297) (lf 1062930883705405460) (lf 1243039680132481045)) (node (lf 16174686383) (lf 9298140883638609985564) (lf 16174686383) (lf 16174686383)) (node (lf 7583965263) (lf 9372026966613175435342) (lf 7583965263) (lf 7583965263)) (node (lf 132507192090799) (lf 1071947981584711718) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1270064576834273307) (lf 7822122127965194256400) (lf 909811794909413402) (lf 1270064576834273307)) (node (lf 11585104751533025091610) (lf 8855419026968287068190) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 1761431) (lf 1157555955245629448) (lf 1761431) (lf 1761431)) (node (lf 8523833435) (lf 1157562557281550418) (lf 8523833435) (lf 8523833435)))) (node (node (node (lf 40134926016521) (lf 3277077) (lf 945830696323792904) (lf 40134926016521)) (node (lf 1368103) (lf 7600770210677578252312) (lf 9224317903835385970762) (lf 1368103)) (node (lf 1613893) (lf 8855419034664868462636) (lf 1613893) (lf 1613893)) (node (lf 17114587355) (lf 1157507577538592788) (lf 17114587355) (lf 17114587355))) (node (node (lf 43433863553039) (lf 3375425) (lf 6272631653468280750094) (lf 43433863553039)) (node (lf 97318390243469) (lf 8043537106642709839900) (lf 97318390243469) (lf 97318390243469)) (node (lf 59929625469003) (lf 8043735281518988918842) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040960235) (lf 1044923634571608090) (lf 16040960235) (lf 16040960235))) (node (node (lf 954862087519248516) (lf 3539313) (lf 7453250300183650320406) (lf 954862087519248516)) (node (lf 11363716799950966136868) (lf 7822194193255813709854) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16174948497) (lf 9298276025712291807322) (lf 16174948497) (lf 16174948497)) (node (lf 111225898279995991998988336) (lf 1044928582843695146) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 981886983952621706) (lf 9297870661063897497616) (lf 8781415881189735350308) (lf 981886983952621706)) (node (lf 4094124077) (lf 7600842277067709333544) (lf 4094124077) (lf 4094124077)) (node (lf 16711885001) (lf 738678858970333196) (lf 16711885001) (lf 16711885001)) (node (lf 2072701) (lf 130852689182830) (lf 2072701) (lf 2072701)))) (node (node (node (lf 900812294652559497) (lf 3375389) (lf 6051207673089068548108) (lf 900812294652559497)) (node (lf 97318121824393) (lf 8855211858086892765208) (lf 97318121824393) (lf 97318121824393)) (node (lf 954875284611965060) (lf 9150485876150976970798) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1056857) (lf 1157552657516003348) (lf 1056857) (lf 1056857))) (node (node (lf 927837190414786698) (lf 3539273) (lf 8560235084195285319694) (lf 927837190414786698)) (node (lf 61027123585067) (lf 9371729701549977747484) (lf 61027123585067) (lf 61027123585067)) (node (lf 130306155323533) (lf 8855365006862502707272) (lf 130306155323533) (lf 130306155323533)) (node (lf 1639378441600868396) (lf 882795697723179044) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 100066162573463) (lf 3506557) (lf 909809595886157846) (lf 100066162573463)) (node (lf 1564855) (lf 7379508364282998194206) (lf 1564855) (lf 1564855)) (node (lf 51132995510293) (lf 141304022384673) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121131061) (lf 1157552660737228868) (lf 8121131061) (lf 8121131061))) (node (node (lf 6936696433977169445004) (lf 7822257235954015617040) (lf 1071946879053185060) (lf 6936696433977169445004)) (node (lf 16980091053) (lf 8043681228427855724584) (lf 16980091053) (lf 16980091053)) (node (lf 104576584825608357357961242) (lf 1044923633632083980) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153060609606779068) (lf 5534662808028219293704) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 42334217805837) (lf 3326245) (lf 738667312487628812) (lf 42334217805837)) (node (lf 102816082665643) (lf 9371846792941266337816) (lf 102816082665643) (lf 102816082665643)) (node (lf 14564270277) (lf 9371927869829187059758) (lf 14564270277) (lf 14564270277)) (node (lf 1777825) (lf 882794047717539862) (lf 1777825) (lf 1777825))) (node (node (lf 97316511015053) (lf 3391829) (lf 7748308132271480815636) (lf 97316511015053)) (node (lf 8781442908838841073806) (lf 9150422815860589019164) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12322848423588720623630) (lf 9371900864724097204300) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 130307497500845) (lf 1125990077601628196) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 84122774184073) (lf 7379382255796850196496) (lf 6272631660065350516762) (lf 84122774184073)) (node (lf 12416639145) (lf 9297996769550045495326) (lf 12416639145) (lf 12416639145)) (node (lf 990909030104334484) (lf 1157516372826439688) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 17047404726) (lf 1062960569982205985) (lf 17047404726) (lf 17047404726))) (node (node (lf 87421577519247) (lf 8855364976076177129488) (lf 1071947978564812838) (lf 87421577519247)) (node (lf 17114325175) (lf 9372026945722454507560) (lf 17114325175) (lf 17114325175)) (node (lf 9224371956933029675162) (lf 725164211931660302) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105473) (lf 6272568599774962565128) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 7231862348606289805445) (lf 3244301) (lf 8707628889501600137224) (lf 7231862348606289805445)) (node (lf 99517413531813) (lf 8043483061248158040088) (lf 9224281871739832057924) (lf 99517413531813)) (node (lf 2105535) (lf 7600977387255553949740) (lf 2105535) (lf 2105535)) (node (lf 16980353181) (lf 1157552657113350158) (lf 16980353181) (lf 16980353181))) (node (node (lf 112711552966797) (lf 3457327) (lf 6051207674188580175886) (lf 112711552966797)) (node (lf 59926403915789) (lf 7526983236581629083676) (lf 59926403915789) (lf 59926403915789)) (node (lf 129206509478091) (lf 9372026952319524274228) (lf 129206509478091) (lf 129206509478091)) (node (lf 132506789388489) (lf 1157516374034399258) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 117108525703317) (lf 3309933) (lf 7748326147769501958166) (lf 117108525703317)) (node (lf 11879653521) (lf 9372026939125384740892) (lf 11879653521) (lf 11879653521)) (node (lf 5436448785) (lf 9150566961834990714964) (lf 5436448785) (lf 5436448785)) (node (lf 140203773485263) (lf 1125991174495322145) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 120407194837147) (lf 9371648630159615164432) (lf 9224317877447106904090) (lf 120407194837147)) (node (lf 16845873339) (lf 9150666011339979096094) (lf 16845873339) (lf 16845873339)) (node (lf 8120901717) (lf 1157562552315494408) (lf 8120901717) (lf 8120901717)) (node (lf 140204713140459) (lf 127554154299496) (lf 140204713140459) (lf 140204713140459)))) (node (node (node (lf 110510650499205) (lf 3375385) (lf 1125974681821544456) (lf 110510650499205)) (node (lf 11678318759) (lf 9150296712871999160344) (lf 8707908153360427843666) (lf 11678318759)) (node (lf 178126521434181) (lf 9372026947921477763116) (lf 178126521434181) (lf 178126521434181)) (node (lf 14967038111) (lf 1157516373631746068) (lf 14967038111) (lf 14967038111))) (node (node (lf 87420906365067) (lf 3506497) (lf 7748380186566983991310) (lf 87420906365067)) (node (lf 130304812884133) (lf 7822194192156302082076) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928551661581) (lf 9298140900131284402234) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846282987) (lf 1071945232335880218) (lf 16846282987) (lf 16846282987))) (node (node (lf 30238650343447) (lf 3424633) (lf 8781415873493153955862) (lf 30238650343447)) (node (lf 12416622741) (lf 9150359766565317345310) (lf 12416622741) (lf 12416622741)) (node (lf 1522266157846528083) (lf 9372063014101892137072) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 132507192107217) (lf 1157555957527330858) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 51129237069845) (lf 7600833256674315042832) (lf 882795694703280164) (lf 51129237069845)) (node (lf 8389107765) (lf 9371729708147047514152) (lf 8389107765) (lf 8389107765)) (node (lf 1794139) (lf 765688905285771276) (lf 1794139) (lf 1794139)) (node (lf 68727732019293) (lf 1157562559160598638) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 13624254603) (lf 3490077) (lf 7748308127873434304524) (lf 13624254603)) (node (lf 128104447385737) (lf 7379508360984463310872) (lf 128104447385737) (lf 128104447385737)) (node (lf 14430101705) (lf 9298077843139431333934) (lf 14430101705) (lf 14430101705)) (node (lf 106390194915959185433296928) (lf 141297177231380) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 9346855575561) (lf 3260747) (lf 9224317870850037137422) (lf 9346855575561)) (node (lf 91277957943850287122137102) (lf 9297969746852769595420) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8707854109071898132676) (lf 8855419050058031251528) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057873069) (lf 945846087204503585) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 117659959279767) (lf 3408255) (lf 8781596017478249103382) (lf 117659959279767)) (node (lf 12819292327) (lf 6863008537417445982238) (lf 12819292327) (lf 12819292327)) (node (lf 102762974726248130400518164) (lf 630578723279699976) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 68727597867093) (lf 1071964474259128388) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 8117414157133615890572) (lf 7822320286348798918672) (lf 765703203903062054) (lf 8117414157133615890572)) (node (lf 4228341791) (lf 9150503887250951602216) (lf 4228341791) (lf 4228341791)) (node (lf 138003542139083) (lf 1071933684510367756) (lf 138003542139083) (lf 138003542139083)) (node (lf 69827243663423) (lf 7453124191697502322696) (lf 69827243663423) (lf 69827243663423)))) (node (node (node (lf 1207006484530167821) (lf 3408169) (lf 8560054939110678544396) (lf 1207006484530167821)) (node (lf 129205167038635) (lf 9298077831044803428376) (lf 129205167038635) (lf 129205167038635)) (node (lf 14027399305) (lf 9298276001523035996206) (lf 14027399305) (lf 14027399305)) (node (lf 1925349) (lf 1157540563022135318) (lf 1925349) (lf 1925349))) (node (node (lf 114908697043081) (lf 3424599) (lf 9224047658170929299476) (lf 114908697043081)) (node (lf 3288719401) (lf 8043681221830785957916) (lf 3288719401) (lf 3288719401)) (node (lf 16040730831) (lf 9371927886321861476428) (lf 16040730831) (lf 16040730831)) (node (lf 8855504637150434525356) (lf 882796790993436705) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7969714099905612644488) (lf 8043465042451602014224) (lf 738675009069023258) (lf 7969714099905612644488)) (node (lf 12416622745) (lf 7600977379558972555294) (lf 12416622745) (lf 12416622745)) (node (lf 12617996333166656897046) (lf 882794046778015752) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 13872528070710125068344) (lf 111058459639841) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 8191210140627843104910) (lf 9298140877041540218896) (lf 8560172049193664806954) (lf 8191210140627843104910)) (node (lf 516157) (lf 7527055302971760164908) (lf 516157) (lf 516157)) (node (lf 8389369947) (lf 1157515273717448718) (lf 8389369947) (lf 8389369947)) (node (lf 1056881) (lf 8559964864919107715080) (lf 1056881) (lf 1056881)))))) (node (node (node (node (node (lf 1130628) (lf 3187075) (lf 7748326140072920563720) (lf 1130628)) (node (lf 270361) (lf 5829873772398985314328) (lf 8560235099588448108586) (lf 270361)) (node (lf 499769) (lf 7527082324569524437036) (lf 499769) (lf 499769)) (node (lf 6241755165) (lf 1157518572252381198) (lf 6241755165) (lf 6241755165))) (node (node (lf 112710479093899) (lf 3162411) (lf 909804098328018956) (lf 112710479093899)) (node (lf 837765199746654346) (lf 9298239960631389061144) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 119310502109321) (lf 7822320306140008218676) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906676933) (lf 1157554856673509398) (lf 15906676933) (lf 15906676933))) (node (node (lf 1220629) (lf 3318163) (lf 747678909788897300) (lf 1220629)) (node (lf 7583703085) (lf 9298077833243826683932) (lf 7583703085) (lf 7583703085)) (node (lf 131406606491851) (lf 9372062994310682837068) (lf 131406606491851) (lf 131406606491851)) (node (lf 69826572574799) (lf 1157536166049300518) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 32437673631771) (lf 6346382602065745772560) (lf 8707628899397204787226) (lf 32437673631771)) (node (lf 1531963) (lf 9298077834343338311710) (lf 1531963) (lf 1531963)) (node (lf 14967038163) (lf 945830697196208136) (lf 14967038163) (lf 14967038163)) (node (lf 2056315) (lf 1157562556744679498) (lf 2056315) (lf 2056315)))) (node (node (node (lf 319503) (lf 3440913) (lf 7748542312855034740744) (lf 319503)) (node (lf 125905424130181) (lf 6198817661073102192664) (lf 9224317900536851087428) (lf 125905424130181)) (node (lf 1515697) (lf 9298077842039919706156) (lf 1515697) (lf 1515697)) (node (lf 8523604055) (lf 1071945231530573838) (lf 8523604055) (lf 8523604055))) (node (node (lf 7527046286980775231620) (lf 3359031) (lf 7748308128972945932302) (lf 7527046286980775231620)) (node (lf 97318390292645) (lf 8855148809891132719132) (lf 97318390292645) (lf 97318390292645)) (node (lf 1053955576194228362) (lf 8855337977568157040698) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 132506789159081) (lf 1157532866709061658) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 117108525670533) (lf 3342703) (lf 7748371183765775745046) (lf 117108525670533)) (node (lf 1523892) (lf 7822176178857304195102) (lf 1523892) (lf 1523892)) (node (lf 14027448521) (lf 9372062998708729348180) (lf 14027448521) (lf 14027448521)) (node (lf 1144046262788145326) (lf 1157532867782803498) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 120407194820747) (lf 6862900443329807499280) (lf 7231871364596804927524) (lf 120407194820747)) (node (lf 16845889723) (lf 7379472340983537303592) (lf 16845889723) (lf 16845889723)) (node (lf 14564384981) (lf 1157506477490077708) (lf 14564384981) (lf 14564384981)) (node (lf 138004481663163) (lf 1157555961956515948) (lf 138004481663163) (lf 138004481663163)))) (node (node (node (lf 110511187435657) (lf 3522841) (lf 7453124193896525578252) (lf 110511187435657)) (node (lf 57727112241189) (lf 8855193843688383250456) (lf 1071972167820623954) (lf 57727112241189)) (node (lf 125908377215173) (lf 9371756733043346669614) (lf 125908377215173) (lf 125908377215173)) (node (lf 778329) (lf 882794047583322132) (lf 778329) (lf 778329))) (node (node (lf 113811198713999) (lf 3227973) (lf 765690009763528718) (lf 113811198713999)) (node (lf 8707655931444491223180) (lf 6862972507520915324956) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912724082829) (lf 9298276008120105762874) (lf 114912724082829) (lf 114912724082829)) (node (lf 15772246187) (lf 1157562553523453978) (lf 15772246187) (lf 15772246187))) (node (node (lf 5838725143) (lf 3187075) (lf 8781532967083465801750) (lf 5838725143)) (node (lf 846777897163456660) (lf 7527055295275178770462) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14631485651) (lf 88520082333708) (lf 14631485651) (lf 14631485651)) (node (lf 9445818464106941382832) (lf 1125993376136511530) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 85837127663781805736280076) (lf 7527055287578597376016) (lf 8560235096289913225252) (lf 85837127663781805736280076)) (node (lf 12685107373) (lf 8855274917277769089064) (lf 12685107373) (lf 12685107373)) (node (lf 67626341195803) (lf 1157532865769537548) (lf 67626341195803) (lf 67626341195803)) (node (lf 114852675792889672658419772) (lf 5534653800828964536328) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 13624369291) (lf 3473695) (lf 9224047653772882788364) (lf 13624369291)) (node (lf 8560118009301034123400) (lf 7527091320773662916632) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1753294) (lf 9150512897748741242926) (lf 1753294) (lf 1753294)) (node (lf 1826977) (lf 738678859641421846) (lf 1826977) (lf 1826977))) (node (node (lf 44531361882121) (lf 3490125) (lf 1071934784425279502) (lf 44531361882121)) (node (lf 131403384971431) (lf 7379535384781250838556) (lf 131403384971431) (lf 131403384971431)) (node (lf 8707854109071898083468) (lf 8855365009061525962828) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507057823949) (lf 1157554857613033508) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 48929945346057) (lf 5756068777307456864272) (lf 1044917584707518486) (lf 48929945346057)) (node (lf 3825639465) (lf 7527109338470707314718) (lf 3825639465) (lf 3825639465)) (node (lf 117112149942421) (lf 1157506477221642248) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114800311) (lf 1126007669787672644) (lf 17114800311) (lf 17114800311))) (node (node (lf 52228882915343) (lf 7822338300747308433424) (lf 8560235097389424853030) (lf 52228882915343)) (node (lf 8523341855) (lf 8855392010868080934952) (lf 8523341855) (lf 8523341855)) (node (lf 138003676356763) (lf 1125976880844120076) (lf 138003676356763) (lf 138003676356763)) (node (lf 14093889002892771967038) (lf 9224011622776840503304) (lf 14093889002892771967038) (lf 14093889002892771967038))))) (node (node (node (node (lf 13221568645) (lf 3416479) (lf 738665113464373256) (lf 13221568645)) (node (lf 1319065) (lf 6641530511643681980440) (lf 1044928579823796266) (lf 1319065)) (node (lf 466977) (lf 7379535393577343860780) (lf 466977) (lf 466977)) (node (lf 16980353243) (lf 909805195020738574) (lf 16980353243) (lf 16980353243))) (node (node (lf 112709673787525) (lf 3326251) (lf 9224317869750525509644) (lf 112709673787525)) (node (lf 1053944579064422538) (lf 6198817663272125448220) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 50033081294923) (lf 9371864822732938641460) (lf 50033081294923) (lf 50033081294923)) (node (lf 1908841) (lf 141297311449110) (lf 1908841) (lf 1908841))) (node (node (lf 46732801187861) (lf 3473761) (lf 8707809040083765051412) (lf 46732801187861)) (node (lf 11879702701) (lf 8043744272225569259548) (lf 11879702701) (lf 11879702701)) (node (lf 16040714383) (lf 9371927887421373104206) (lf 16040714383) (lf 16040714383)) (node (lf 1648386740367253582) (lf 1062940778772611105) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 1270046982769180699) (lf 7379400270195359711248) (lf 882790197145141274) (lf 1270046982769180699)) (node (lf 67624193450011) (lf 9298086841542593069086) (lf 67624193450011) (lf 67624193450011)) (node (lf 14430134423) (lf 1062938031873163272) (lf 14430134423) (lf 14430134423)) (node (lf 8389615707) (lf 1157555960211685458) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 4899151881) (lf 3178773) (lf 8560235080896750436360) (lf 4899151881)) (node (lf 1026915284316102788) (lf 6862900447727854010392) (lf 8560235117180634153034) (lf 1026915284316102788)) (node (lf 2105521) (lf 8855392013067104190508) (lf 2105521) (lf 2105521)) (node (lf 8523603999) (lf 1125988427059118094) (lf 8523603999) (lf 8523603999))) (node (node (lf 3154255887) (lf 3506491) (lf 9224047654872394416142) (lf 3154255887)) (node (lf 130303739125925) (lf 6641584557038233780252) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928820162635) (lf 8043708259921224646714) (lf 59928820162635) (lf 59928820162635)) (node (lf 1080992018976014504) (lf 945844442769276954) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 954848893111279748) (lf 3457393) (lf 7748380190965030502422) (lf 954848893111279748)) (node (lf 64325524299813) (lf 7379472335485979164702) (lf 64325524299813) (lf 64325524299813)) (node (lf 14027432081) (lf 9150666044325327929434) (lf 14027432081) (lf 14027432081)) (node (lf 62129856946257) (lf 945849385739436065) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 981871590655615114) (lf 7895918111459421437968) (lf 8707610890496253411364) (lf 981871590655615114)) (node (lf 16845856923) (lf 9150359772062875484200) (lf 16845856923) (lf 16845856923)) (node (lf 14564368585) (lf 725164211797442572) (lf 14564368585) (lf 14564368585)) (node (lf 9372081034554964132026) (lf 1126029657402867745) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 900803498022609028) (lf 3277083) (lf 9224011624975863758860) (lf 900803498022609028)) (node (lf 89464347826477860678565896) (lf 7379472332187444281368) (lf 1126027458379677800) (lf 89464347826477860678565896)) (node (lf 117111747289221) (lf 9297996778346138517550) (lf 117111747289221) (lf 117111747289221)) (node (lf 761937) (lf 945844442366623764) (lf 761937) (lf 761937))) (node (node (lf 113811198828687) (lf 3424585) (lf 7748542316153569624078) (lf 113811198828687)) (node (lf 1433647) (lf 7822203199355556839452) (lf 1433647) (lf 1433647)) (node (lf 130306960629963) (lf 9150503904843137646664) (lf 130306960629963) (lf 130306960629963)) (node (lf 62129722466349) (lf 765702107411333156) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 118208171548823) (lf 3416479) (lf 8560199059796312801302) (lf 118208171548823)) (node (lf 1515703) (lf 8855220868584682405918) (lf 1515703) (lf 1515703)) (node (lf 64327135158293) (lf 141303082745889) (lf 64327135158293) (lf 64327135158293)) (node (lf 1007699) (lf 945863679390810145) (lf 1007699) (lf 1007699))) (node (node (lf 121506572230797) (lf 9371756716550672252944) (lf 9224317882944665042980) (lf 121506572230797)) (node (lf 12685058205) (lf 7527172394363048755240) (lf 12685058205) (lf 12685058205)) (node (lf 67626072629275) (lf 945844441829752844) (lf 67626072629275) (lf 67626072629275)) (node (lf 139105067180253) (lf 8707493781512778776584) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 24740957921293) (lf 3227941) (lf 8707556834106585333772) (lf 24740957921293)) (node (lf 163830319906859) (lf 7896107267041817853976) (lf 163830319906859) (lf 163830319906859)) (node (lf 12101532535098593320968) (lf 9371900848231422787630) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 1810593) (lf 765700457405693974) (lf 1810593) (lf 1810593))) (node (node (lf 82209907429036952849072136) (lf 3490127) (lf 6272568606372032331796) (lf 82209907429036952849072136)) (node (lf 131403384938639) (lf 7896044218846057807900) (lf 131403384938639) (lf 131403384938639)) (node (lf 52232104534031) (lf 8855392030659290234956) (lf 52232104534031) (lf 52232104534031)) (node (lf 132507057627309) (lf 90167738400801) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 84628054252200188107210772) (lf 6420151563962208682000) (lf 9224443976037650251798) (lf 84628054252200188107210772)) (node (lf 8120639529) (lf 8043618172535514284062) (lf 8120639529) (lf 8120639529)) (node (lf 8117540287063797563540) (lf 725164211529007112) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17047683254) (lf 1157540566511796298) (lf 17047683254) (lf 17047683254))) (node (node (lf 86441664369572614550798358) (lf 9371864802941729341456) (lf 9224317884044176670758) (lf 86441664369572614550798358)) (node (lf 17114325179) (lf 9371927866530652176424) (lf 17114325179) (lf 17114325179)) (node (lf 138003407790235) (lf 1157506477624295438) (lf 138003407790235) (lf 138003407790235)) (node (lf 140204578824415) (lf 8707529810309797806088) (lf 140204578824415) (lf 140204578824415))))) (node (node (node (node (lf 11074183301) (lf 3547567) (lf 7453250292487068925960) (lf 11074183301)) (node (lf 160531650773029) (lf 7600761203478323494936) (lf 7748542345840383574084) (lf 160531650773029)) (node (lf 1564857) (lf 8043681230626878980140) (lf 1564857) (lf 1564857)) (node (lf 14832803997) (lf 1157540562485264398) (lf 14832803997) (lf 14832803997))) (node (node (lf 95118293049477) (lf 3506477) (lf 5534689832924518449166) (lf 95118293049477)) (node (lf 59926403964965) (lf 6715326497336932417564) (lf 59926403964965) (lf 59926403964965)) (node (lf 181425459003467) (lf 9371900851529957670964) (lf 181425459003467) (lf 181425459003467)) (node (lf 66527500509225) (lf 738678859909857306) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1243039680132513813) (lf 3211625) (lf 9224434967738883866644) (lf 1243039680132513813)) (node (lf 11879686313) (lf 9371927859933582409756) (lf 11879686313) (lf 11879686313)) (node (lf 5436465169) (lf 9372062995410194464846) (lf 5436465169) (lf 5436465169)) (node (lf 140203907735759) (lf 1157555957258895398) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1270064576834289691) (lf 7895909104260166680592) (lf 8707809043382299934746) (lf 1270064576834289691)) (node (lf 94905178124558541550600218) (lf 9150566932148176764958) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8120901719) (lf 88519813791752) (lf 8120901719) (lf 8120901719)) (node (lf 8523833403) (lf 1062977062656868385) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 40134926082057) (lf 3293461) (lf 9224317867551502254088) (lf 40134926082057)) (node (lf 3154452519) (lf 7822131139562495524888) (lf 1044946172009840714) (lf 3154452519)) (node (lf 46734412161093) (lf 9298140892434703007788) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967070879) (lf 725164212334313492) (lf 14967070879) (lf 14967070879))) (node (node (lf 5301854223) (lf 3408193) (lf 7748371179367729233934) (lf 5301854223)) (node (lf 130304007577765) (lf 8855193845887406506012) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928551710733) (lf 8043744288718243676218) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846266603) (lf 1157552657918656538) (lf 16846266603) (lf 16846266603))) (node (node (lf 7822230220957885309060) (lf 3252619) (lf 7748398205363540017174) (lf 7822230220957885309060)) (node (lf 11363716799950966136852) (lf 7895981169550786134046) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 1728595) (lf 9372063002007264231514) (lf 1728595) (lf 1728595)) (node (lf 111225898279995991730552880) (lf 1157552658992398378) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1286173) (lf 6420241635954756255760) (lf 765702104391434276) (lf 1286173)) (node (lf 4094124061) (lf 7822203205952626606120) (lf 4094124061) (lf 4094124061)) (node (lf 14564270233) (lf 1157515273583230988) (lf 14564270233) (lf 14564270233)) (node (lf 68727732084845) (lf 141303217029230) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 9597722763) (lf 3391773) (lf 6272568601973985820684) (lf 9597722763)) (node (lf 128104447402121) (lf 9297933715856727310360) (lf 128104447402121) (lf 128104447402121)) (node (lf 1026932878649892996) (lf 7600977388355065577518) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 729121) (lf 1157554856539291668) (lf 729121) (lf 729121))) (node (node (lf 927837191354318991) (lf 3162443) (lf 8707809036785230168078) (lf 927837191354318991)) (node (lf 61026049810447) (lf 6862999529118679597084) (lf 61026049810447) (lf 61026049810447)) (node (lf 121509793800333) (lf 9150512912042392404040) (lf 121509793800333) (lf 121509793800333)) (node (lf 1639371844329504812) (lf 1157532867380150308) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 117658348617879) (lf 3539325) (lf 9224281846451064619030) (lf 117658348617879)) (node (lf 12282290327) (lf 7527082316872943042590) (lf 12282290327) (lf 12282290327)) (node (lf 64327135043605) (lf 137449759055994) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389566549) (lf 1062957271447273505) (lf 8389566549) (lf 8389566549))) (node (node (lf 8117288054694580748428) (lf 8043618164838932889616) (lf 9224443983734231646244) (lf 8117288054694580748428)) (node (lf 16980091037) (lf 9150485872852442087464) (lf 16980091037) (lf 16980091037)) (node (lf 104576584825608357357895706) (lf 1157552656979132428) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445872513899808129212) (lf 6124958618387998687240) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1206988891270283277) (lf 3162407) (lf 7748380185467472363532) (lf 1206988891270283277)) (node (lf 96218878664843) (lf 7822338305145354944536) (lf 96218878664843) (lf 96218878664843)) (node (lf 15638012101) (lf 9150666020136072118318) (lf 15638012101) (lf 15638012101)) (node (lf 2105553) (lf 1157532866440626198) (lf 2105553) (lf 2105553))) (node (node (lf 97316511015049) (lf 3424597) (lf 8559964871516177481748) (lf 97316511015049)) (node (lf 8781505959783715651726) (lf 9297996768450533867548) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100949364644900102929465358) (lf 8855419052257054507084) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127393965) (lf 1157562554194542628) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 101715094462601) (lf 7526956208386795044880) (lf 7453223280784909303834) (lf 101715094462601)) (node (lf 12416639129) (lf 9371783745845017919518) (lf 12416639129) (lf 12416639129)) (node (lf 990910679573102740) (lf 765686706262515720) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 66528306077785) (lf 1157554860163170378) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 7010483411371519295630) (lf 9298086833846011674640) (lf 1125991174495961126) (lf 7010483411371519295630)) (node (lf 12819226783) (lf 9298275998224501112872) (lf 12819226783) (lf 12819226783)) (node (lf 9224371956933029609626) (lf 1157509776159227918) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056895) (lf 7231799291609604079624) (lf 1056895) (lf 1056895))))) (node (node (node (node (lf 122889) (lf 3293453) (lf 765686711228645384) (lf 122889)) (node (lf 95119098552453) (lf 8855139800492854706200) (lf 8560235113882099269700) (lf 95119098552453)) (node (lf 1548473) (lf 7822338316140471222316) (lf 1548473) (lf 1548473)) (node (lf 6376087639) (lf 1062927584633036814) (lf 6376087639) (lf 6376087639))) (node (node (lf 6346382602072256233604) (lf 3506479) (lf 6124994650483552600078) (lf 6346382602072256233604)) (node (lf 90671650296583557193433100) (lf 7600770212876601507868) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 113813212455051) (lf 9372080995515052818484) (lf 113813212455051) (lf 113813212455051)) (node (lf 136904835899593) (lf 765696601867165722) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 99516071190661) (lf 3162479) (lf 8707556839604143472662) (lf 99516071190661)) (node (lf 16174686377) (lf 9372080982320913285148) (lf 16174686377) (lf 16174686377)) (node (lf 7583965257) (lf 9150666041026793046100) (lf 7583965257) (lf 7583965257)) (node (lf 140203773255855) (lf 1125991177113255974) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 102814874558603) (lf 6198817656675055681552) (lf 1044919783730774042) (lf 102814874558603)) (node (lf 103916399583387) (lf 9298239963929923944478) (lf 103916399583387) (lf 103916399583387)) (node (lf 5973385241) (lf 639588115115261964) (lf 5973385241) (lf 5973385241)) (node (lf 140204713140443) (lf 141302814376040) (lf 140204713140443) (lf 140204713140443)))) (node (node (node (lf 92919001325701) (lf 3408153) (lf 5460875833932270125068) (lf 92919001325701)) (node (lf 12215189671) (lf 9297870665461944008728) (lf 1044950570056351826) (lf 12215189671)) (node (lf 178126521466949) (lf 9298276000423524368428) (lf 178126521466949) (lf 178126521466949)) (node (lf 17114587343) (lf 765693303332282388) (lf 17114587343) (lf 17114587343))) (node (node (lf 96216999387275) (lf 3522881) (lf 747675611254013966) (lf 96216999387275)) (node (lf 130303739076749) (lf 8043555121041219354652) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114947140) (lf 9371927876426256826426) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943819) (lf 1157555956453589018) (lf 16040943819) (lf 16040943819))) (node (node (lf 47830836387863) (lf 3449251) (lf 765694407810039830) (lf 47830836387863)) (node (lf 12685058213) (lf 9297933719155262193694) (lf 12685058213) (lf 12685058213)) (node (lf 120410953392339) (lf 9372081028500401651824) (lf 120410953392339) (lf 120410953392339)) (node (lf 132507191877809) (lf 93466273333281) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 33537051025421) (lf 7822194185559232315408) (lf 9224254832549881741348) (lf 33537051025421)) (node (lf 4094009373) (lf 7379508369780556333096) (lf 4094009373) (lf 4094009373)) (node (lf 51133398278219) (lf 765700456734605324) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727732019261) (lf 137447141703713) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 10403045515) (lf 3522845) (lf 8559964867118130970636) (lf 10403045515)) (node (lf 6789194545579406164104) (lf 7527082313574408159256) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14362984648) (lf 9371864819434403758126) (lf 14362984648) (lf 14362984648)) (node (lf 1827037) (lf 1125988427461771284) (lf 1827037) (lf 1827037))) (node (node (lf 26939175854093) (lf 3293515) (lf 1044913186661007374) (lf 26939175854093)) (node (lf 97318524510351) (lf 6863008536317934354460) (lf 97318524510351) (lf 97318524510351)) (node (lf 8117504253868195217548) (lf 9298239987019668127816) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127639757) (lf 1044925280483049505) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1253401) (lf 3441023) (lf 945838392905187350) (lf 1253401)) (node (lf 12819292311) (lf 7379517371482252951582) (lf 12819292311) (lf 12819292311)) (node (lf 119311307530437) (lf 1157502079175065608) (lf 119311307530437) (lf 119311307530437)) (node (lf 68727597867061) (lf 1157555959272161348) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 17044242358287) (lf 7896107262643771342864) (lf 7748515307749944885286) (lf 17044242358287)) (node (lf 8523341883) (lf 9298077839840896450600) (lf 8523341883) (lf 8523341883)) (node (lf 138003542139035) (lf 1157555955514064908) (lf 138003542139035) (lf 138003542139035)) (node (lf 14093889002893577404510) (lf 7748272096877392019464) (lf 14093889002893577404510) (lf 14093889002893577404510)))) (node (node (node (lf 86321394720907) (lf 3424553) (lf 9224137725765430362124) (lf 86321394720907)) (node (lf 129204227498123) (lf 9371864807339775852568) (lf 129204227498123) (lf 129204227498123)) (node (lf 15638143177) (lf 9372062977818008420398) (lf 15638143177) (lf 15638143177)) (node (lf 1917156) (lf 1044923634303172630) (lf 1917156) (lf 1917156))) (node (node (lf 7674566190327676371080) (lf 3539287) (lf 6125057704176870785044) (lf 7674566190327676371080)) (node (lf 3288719377) (lf 7600977378459460927516) (lf 3288719377) (lf 3288719377)) (node (lf 14027448463) (lf 9150666036628746534988) (lf 14027448463) (lf 14027448463)) (node (lf 9298240007368015970476) (lf 882796797234806822) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 7969822190145161576596) (lf 8855121781696298680336) (lf 9224110711864247484442) (lf 7969822190145161576596)) (node (lf 16711622837) (lf 7822338308443889827870) (lf 16711622837) (lf 16711622837)) (node (lf 1540282755513507862) (lf 1157532865501102088) (lf 1540282755513507862) (lf 1540282755513507862)) (node (lf 13872528070709319761976) (lf 111061479882826) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 8191210140627843072142) (lf 9372026932528314974224) (lf 882798993238163498) (lf 8191210140627843072142)) (node (lf 516153) (lf 7600842279266732589100) (lf 516153) (lf 516153)) (node (lf 6241869853) (lf 747686058359308302) (lf 6241869853) (lf 6241869853)) (node (lf 2105599) (lf 8707538817509052563464) (lf 2105599) (lf 2105599)))))) (node (node (node (node (node (lf 9463472261) (lf 3252619) (lf 693629117190586376) (lf 9463472261)) (node (lf 270353) (lf 6198808653873847435288) (lf 8707809052178392956970) (lf 270353)) (node (lf 499761) (lf 8855247897879028072492) (lf 499761) (lf 499761)) (node (lf 8389369885) (lf 882783596853862414) (lf 8389369885) (lf 8389369885))) (node (node (lf 112711552835723) (lf 3244331) (lf 8560235083095773691916) (lf 112711552835723)) (node (lf 1053944579064430763) (lf 9372026936926361485336) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 128106595131529) (lf 7822338320538517733428) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906676901) (lf 1071945232067444758) (lf 15906676901) (lf 15906676901))) (node (node (lf 29139004497941) (lf 3375457) (lf 7453250299084138692628) (lf 29139004497941)) (node (lf 3288670225) (lf 9371864809538799108124) (lf 3288670225) (lf 3288670225)) (node (lf 131405532717199) (lf 9372081008709192351820) (lf 131405532717199) (lf 131405532717199)) (node (lf 69826572574767) (lf 945847192018108454) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 50029859676187) (lf 6420169578360718196752) (lf 765696606833295386) (lf 50029859676187)) (node (lf 67624059232283) (lf 9371864810638310735902) (lf 67624059232283) (lf 67624059232283)) (node (lf 122609976631447) (lf 1157540562082611208) (lf 122609976631447) (lf 122609976631447)) (node (lf 8523849851) (lf 1157552661676752978) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 319511) (lf 3457297) (lf 8560199052099731406856) (lf 319511)) (node (lf 99517413499013) (lf 6346391613663047041048) (lf 1044942873474957380) (lf 99517413499013)) (node (lf 1515681) (lf 9371864818334892130348) (lf 1515681) (lf 1515681)) (node (lf 6376054815) (lf 1157555955648282638) (lf 6376054815) (lf 6376054815))) (node (node (lf 7527046286980976582788) (lf 3359035) (lf 8559964868217642598414) (lf 7527046286980976582788)) (node (lf 130304007577771) (lf 9150296715071022415900) (lf 130304007577771) (lf 130304007577771)) (node (lf 1053962173263995018) (lf 8043699252721969889338) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 136904835670185) (lf 909815645750247450) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 117110136348821) (lf 3375473) (lf 8560027923010472411158) (lf 117110136348821)) (node (lf 1523894) (lf 8043537107742221467678) (lf 1523894) (lf 1523894)) (node (lf 16174948559) (lf 9372081013107238862932) (lf 16174948559) (lf 16174948559)) (node (lf 1144045712696787118) (lf 909820588183601185) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 120409073901723) (lf 7379409277394614468624) (lf 7453232293481722200100) (lf 120409073901723)) (node (lf 138001528610971) (lf 7527046293573482151976) (lf 138001528610971) (lf 138001528610971)) (node (lf 14564384969) (lf 675616912134291468) (lf 14564384969) (lf 14564384969)) (node (lf 1144052860663447770) (lf 129750157590561) (lf 1144052860663447770) (lf 1144052860663447770)))) (node (node (node (lf 110512261177481) (lf 3162395) (lf 7748272099076415275020) (lf 110512261177481)) (node (lf 57727112224777) (lf 9297915701458217795608) (lf 9224444009022999085138) (lf 57727112224777)) (node (lf 117111478853765) (lf 7600896323561772761134) (lf 117111478853765) (lf 117111478853765)) (node (lf 778321) (lf 1157532866306408468) (lf 778321) (lf 778321))) (node (node (lf 96217938911371) (lf 3293509) (lf 9224137726864941989902) (lf 96217938911371)) (node (lf 8707709976289488486540) (lf 7379481341585722294300) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 121509793849541) (lf 9372062984415078187066) (lf 121509793849541) (lf 121509793849541)) (node (lf 1941613) (lf 747687700647411745) (lf 1941613) (lf 1941613))) (node (node (lf 47832447049751) (lf 3219847) (lf 882787998121885718) (lf 47832447049751)) (node (lf 1499191) (lf 7600842271570151194654) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 88520216551438) (lf 1744981) (lf 1744981)) (node (lf 9445818463007429755056) (lf 1157562554597195818) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 85837127663781805736230924) (lf 9371729694952907980816) (lf 8707809048879858073636) (lf 85837127663781805736230924)) (node (lf 12685107357) (lf 9150422822457658785832) (lf 12685107357) (lf 12685107357)) (node (lf 67626072694859) (lf 909815644810723340) (lf 67626072694859) (lf 67626072694859)) (node (lf 114852675792889672658288700) (lf 6272523563778688778248) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 13624500363) (lf 3490079) (lf 6051225687487578062860) (lf 13624500363)) (node (lf 8560118009301034107016) (lf 7379535382582227583000) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1646665) (lf 9298086850338686091310) (lf 1646665) (lf 1646665)) (node (lf 1810649) (lf 747686058896179222) (lf 1810649) (lf 1810649))) (node (node (lf 44533509398537) (lf 3539277) (lf 9224443971639603740686) (lf 44533509398537)) (node (lf 131404458746027) (lf 7527109337371195686940) (lf 131404458746027) (lf 131404458746027)) (node (lf 1695823) (lf 9298086866831360507980) (lf 1695823) (lf 1695823)) (node (lf 132507057823917) (lf 1071946878649925665) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 48929945329673) (lf 5829855753602429288464) (lf 8781713111068560949270) (lf 48929945329673)) (node (lf 3825639449) (lf 7600896314765679738910) (lf 3825639449) (lf 3825639449)) (node (lf 119311307415701) (lf 675614713111035912) (lf 119311307415701) (lf 119311307415701)) (node (lf 16711868599) (lf 1157562556342026308) (lf 16711868599) (lf 16711868599))) (node (node (lf 52231030431771) (lf 8043699229632225706000) (lf 8707809049979369701414) (lf 52231030431771)) (node (lf 12819325111) (lf 8855419032465845207080) (lf 12819325111) (lf 12819325111)) (node (lf 138003407855819) (lf 1125988426924900364) (lf 138003407855819) (lf 138003407855819)) (node (lf 17114816751) (lf 5534689829625983565832) (lf 17114816751) (lf 17114816751))))) (node (node (node (node (lf 10000375941) (lf 3449251) (lf 7748380183268449107976) (lf 10000375941)) (node (lf 1319057) (lf 6862891440528599253016) (lf 9224416965435002257450) (lf 1319057)) (node (lf 401441) (lf 7527109346167288709164) (lf 401441) (lf 401441)) (node (lf 14832853149) (lf 909815644944941070) (lf 14832853149) (lf 14832853149))) (node (node (lf 95118293082253) (lf 3391789) (lf 1044912087149379596) (lf 95118293082253)) (node (lf 1417261) (lf 6346391615862070296604) (lf 1417261) (lf 1417261)) (node (lf 1486237360290627659) (lf 8855392017465150701620) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 66528037642313) (lf 1125982378402258966) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1243022086335823893) (lf 3490145) (lf 9224317874148572020756) (lf 1243022086335823893)) (node (lf 11879702697) (lf 8855419025868775440412) (lf 11879702697) (lf 11879702697)) (node (lf 8781650092566125297806) (lf 9150666037728258162766) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1648379043718479918) (lf 1062940782329954342) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 1270064574955225115) (lf 7526974222785304559632) (lf 9224254827052323602458) (lf 1270064574955225115)) (node (lf 67623924883483) (lf 8043735266125826129950) (lf 67623924883483) (lf 67623924883483)) (node (lf 1827031) (lf 1157554855733985288) (lf 1827031) (lf 1827031)) (node (lf 8389615675) (lf 115456506216481) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 22541666230281) (lf 3195157) (lf 8707809033486695284744) (lf 22541666230281)) (node (lf 1026919682362613892) (lf 7379409281792660979736) (lf 8707809069770579001418) (lf 1026919682362613892)) (node (lf 2105505) (lf 9371900847131911159852) (lf 2105505) (lf 2105505)) (node (lf 14967070935) (lf 1157562552718147598) (lf 14967070935) (lf 14967070935))) (node (node (lf 25840603766799) (lf 3522875) (lf 7748326143371455447054) (lf 25840603766799)) (node (lf 130304812884139) (lf 6862945485923151052828) (lf 130304812884139) (lf 130304812884139)) (node (lf 59928551710789) (lf 9298086856935755857978) (lf 59928551710789) (lf 59928551710789)) (node (lf 1117020815994978472) (lf 945840592800858138) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 954862087519273109) (lf 3482023) (lf 747680009300525078) (lf 954862087519273109)) (node (lf 64324987297813) (lf 7527046288075924013086) (lf 64324987297813) (lf 64324987297813)) (node (lf 16174948553) (lf 9298239996915272777818) (lf 16174948553) (lf 16174948553)) (node (lf 62129722695729) (lf 945849391041364010) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 981886983952629915) (lf 8043492064049366286352) (lf 747687705881919524) (lf 981886983952629915)) (node (lf 138001260044443) (lf 9297933724652820332584) (lf 138001260044443) (lf 138001260044443)) (node (lf 16711885013) (lf 1157509776025010188) (lf 16711885013) (lf 16711885013)) (node (lf 1135045110511911098) (lf 1126029660020228204) (lf 1135045110511911098) (lf 1135045110511911098)))) (node (node (node (lf 900812294115631236) (lf 3293467) (lf 5534689831825006821388) (lf 900812294115631236)) (node (lf 92919941079177) (lf 7527046284777389129752) (lf 1126030756914561134) (lf 92919941079177)) (node (lf 125907840311429) (lf 9371783754641110941742) (lf 125907840311429) (lf 125907840311429)) (node (lf 761889) (lf 1157540562887917588) (lf 761889) (lf 761889))) (node (node (lf 783713206245908618) (lf 3457353) (lf 909805197839646734) (lf 783713206245908618)) (node (lf 25841409253391) (lf 8043564128240474112028) (lf 25841409253391) (lf 25841409253391)) (node (lf 121509793849485) (lf 9298077857433082495048) (lf 121509793849485) (lf 121509793849485)) (node (lf 68726792233005) (lf 1157518573728776228) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 118209782161559) (lf 3441021) (lf 8707773012386257649686) (lf 118209782161559)) (node (lf 12416639127) (lf 9297942726354516951070) (lf 12416639127) (lf 12416639127)) (node (lf 64327403610181) (lf 17247928353) (lf 64327403610181) (lf 64327403610181)) (node (lf 8389599349) (lf 1157540566109143108) (lf 8389599349) (lf 8389599349))) (node (node (lf 121508719730843) (lf 7527109330774125920272) (lf 1044925281288912932) (lf 121508719730843)) (node (lf 16980091061) (lf 7600959370658021179432) (lf 16980091061) (lf 16980091061)) (node (lf 104576584825608357357961290) (lf 1157540562351046668) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 139105067180221) (lf 630578722407284744) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 42333143965709) (lf 3260709) (lf 6125057699778824273932) (lf 42333143965709)) (node (lf 163831125213227) (lf 8043681219631762702360) (lf 163831125213227) (lf 163831125213227)) (node (lf 99135754527527676485861384) (lf 8855419035764380090414) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1777873) (lf 1157518572789252118) (lf 1777873) (lf 1777873))) (node (node (lf 82209907429036952849055752) (lf 3227987) (lf 7231799298206673846292) (lf 82209907429036952849055752)) (node (lf 7010555477762724118670) (lf 8043618171436002656284) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 61028197556239) (lf 9150539935839179931724) (lf 61028197556239) (lf 61028197556239)) (node (lf 139104127590605) (lf 90170758955044) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 84628054252200188107210760) (lf 6641512492847125954576) (lf 1125982378402938902) (lf 84628054252200188107210760)) (node (lf 8120639513) (lf 8855274911780210950174) (lf 8120639513) (lf 8120639513)) (node (lf 990910679573217428) (lf 738678858701897736) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 139654621479094) (lf 1044946175029739594) (lf 139654621479094) (lf 139654621479094))) (node (node (lf 86441664369572614550798350) (lf 7822347307946563190800) (lf 1044926380800540710) (lf 86441664369572614550798350)) (node (lf 12819292335) (lf 9150666016837537234984) (lf 12819292335) (lf 12819292335)) (node (lf 9224371956933029675210) (lf 725162012908371982) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17114718399) (lf 6051207670890045292552) (lf 17114718399) (lf 17114718399))))) (node (node (node (node (lf 13221666949) (lf 3383707) (lf 7748398197666958622728) (lf 13221666949)) (node (lf 160532187643941) (lf 7822122132363240767512) (lf 8781560013969997512772) (lf 160532187643941)) (node (lf 1564849) (lf 9150485875051465343020) (lf 1564849) (lf 1564849)) (node (lf 16980353229) (lf 1044913185855119374) (lf 16980353229) (lf 16980353229))) (node (node (lf 112710479093893) (lf 3522861) (lf 7748299121773691174926) (lf 112710479093893)) (node (lf 59927477723179) (lf 6862900449926877265948) (lf 59927477723179) (lf 59927477723179)) (node (lf 181425459019851) (lf 9150666023434607001652) (lf 181425459019851) (lf 181425459019851)) (node (lf 1621357445551554600) (lf 1157515274522755098) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 86321931657349) (lf 3178861) (lf 6272586621870053474326) (lf 86321931657349)) (node (lf 11879686289) (lf 9150666010240467468316) (lf 11879686289) (lf 11879686289)) (node (lf 5436448841) (lf 9372081009808703979598) (lf 5436448841) (lf 5436448841)) (node (lf 140203907735727) (lf 91267250044961) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 87421711769739) (lf 8043483056850111528976) (lf 8781596019677272358938) (lf 87421711769739)) (node (lf 12685107371) (lf 9298140884738121613342) (lf 12685107371) (lf 12685107371)) (node (lf 5973401625) (lf 141296371925000) (lf 5973401625) (lf 5973401625)) (node (lf 69827243499579) (lf 1157554862176436328) (lf 69827243499579) (lf 69827243499579)))) (node (node (node (lf 84122371432581) (lf 3326229) (lf 1044909888126124040) (lf 84122371432581)) (node (lf 1324087980348211239) (lf 8043492068447412797464) (lf 8781713139655863271498) (lf 1324087980348211239)) (node (lf 1459212463857270853) (lf 9150666019036560490540) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14967038159) (lf 738671705165406228) (lf 14967038159) (lf 14967038159))) (node (node (lf 5301985295) (lf 3440961) (lf 8707601871202370748430) (lf 5301985295)) (node (lf 130304007577741) (lf 6862963500321660567580) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535388872717) (lf 8855419042361449857082) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726091) (lf 1062938033081122842) (lf 15906726091) (lf 15906726091))) (node (node (lf 1237015) (lf 3375481) (lf 8560054944608236683286) (lf 1237015)) (node (lf 93091568025198314593222676) (lf 8043555122140730982430) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 50033618231379) (lf 9372081016405773746266) (lf 50033618231379) (lf 50033618231379)) (node (lf 111225898279994892218925104) (lf 1062942977795899425) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 15944730714125) (lf 6862963493724590800912) (lf 9224137738959569895460) (lf 15944730714125)) (node (lf 8389107771) (lf 8855220874082240544808) (lf 8389107771) (lf 8389107771)) (node (lf 16711884953) (lf 747686058225090572) (lf 16711884953) (lf 16711884953)) (node (lf 68727732084829) (lf 1126030756914511905) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 10403029131) (lf 3440925) (lf 7231799293808627335180) (lf 10403029131)) (node (lf 97318121808009) (lf 9371720692151699734552) (lf 97318121808009) (lf 97318121808009)) (node (lf 1026937276696404100) (lf 8855355985369596788782) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1056849) (lf 1157555956050935828) (lf 1056849) (lf 1056849))) (node (node (lf 927837191354310794) (lf 3195211) (lf 8781596013080202592270) (lf 927837191354310794)) (node (lf 61026049777679) (lf 7379508363183486566428) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886822541) (lf 8855392028460266979400) (lf 130305886822541) (lf 130305886822541)) (node (lf 1639378441399271468) (lf 909817295487451172) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 963870386419859607) (lf 3359103) (lf 8560235088593331830806) (lf 963870386419859607)) (node (lf 1499303) (lf 7822230222052832739358) (lf 1499303) (lf 1499303)) (node (lf 102762089264516544363790356) (lf 630578716837249032) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8389566517) (lf 1062957275004371012) (lf 8389566517) (lf 8389566517))) (node (node (lf 8117414157133615939732) (lf 9297996761853464100880) (lf 1125990074984333348) (lf 8117414157133615939732)) (node (lf 4228341815) (lf 9371846801737359360040) (lf 4228341815) (lf 4228341815)) (node (lf 138003542139091) (lf 1062926485121409036) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153060608667254972) (lf 6272532570977943535624) (lf 1153060608667254972) (lf 1153060608667254972)))) (node (node (node (lf 1207006483456327693) (lf 3227943) (lf 747674511742386188) (lf 1207006483456327693)) (node (lf 129204361732267) (lf 8043699234030272217112) (lf 129204361732267) (lf 129204361732267)) (node (lf 13490495625) (lf 9298239972726016966702) (lf 13490495625) (lf 13490495625)) (node (lf 1712289) (lf 909815645481811990) (lf 1712289) (lf 1712289))) (node (node (lf 114908697059465) (lf 3473749) (lf 8781325800401094754324) (lf 114908697059465)) (node (lf 8781505959783715618958) (lf 9371783744745506291740) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12322920488879407095822) (lf 9150566957436944203852) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 9298240007368016167116) (lf 765703206922960934) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 101715094446217) (lf 7600743184681767469072) (lf 7748371185964799000602) (lf 101715094446217)) (node (lf 16711622839) (lf 7822320294045380313118) (lf 16711622839) (lf 16711622839)) (node (lf 1761367) (lf 765700456466169864) (lf 1761367) (lf 1761367)) (node (lf 66528306077753) (lf 1071967769371164705) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 8191075032088930599054) (lf 9298113855443775946768) (lf 7453367404769078444074) (lf 8191075032088930599054)) (node (lf 17114325167) (lf 9372062974519473537064) (lf 17114325167) (lf 17114325167)) (node (lf 6241869909) (lf 738668406630522894) (lf 6241869909) (lf 6241869909)) (node (lf 1056893) (lf 7453160220494521352200) (lf 1056893) (lf 1056893))))) (node (node (node (node (lf 188425) (lf 3326221) (lf 9224137723566407106568) (lf 188425)) (node (lf 125905692598437) (lf 9150287705672744402968) (lf 8707809066472044118084) (lf 125905692598437)) (node (lf 1548465) (lf 8043699245025388494892) (lf 1548465) (lf 1548465)) (node (lf 6376087631) (lf 1062938032275816462) (lf 6376087631) (lf 6376087631))) (node (node (lf 7526974222789667537028) (lf 3391797) (lf 6272568603073497448462) (lf 7526974222789667537028)) (node (lf 90673421238059478307651620) (lf 7822131141761518780444) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 120410282221707) (lf 8043618185729653817398) (lf 120410282221707) (lf 120410282221707)) (node (lf 128108474212521) (lf 765700457674129434) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 117108257235077) (lf 3211631) (lf 693636813771980822) (lf 117108257235077)) (node (lf 16174686353) (lf 6862945487022662680606) (lf 16174686353) (lf 16174686353)) (node (lf 5436416017) (lf 9298239993616737894484) (lf 5436416017) (lf 5436416017)) (node (lf 1144046262788374734) (lf 1157562554328760358) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 120407060603019) (lf 6346391609265000529936) (lf 1062934182240288794) (lf 120407060603019)) (node (lf 138001394393243) (lf 9372026940224896368670) (lf 138001394393243) (lf 138001394393243)) (node (lf 8120901705) (lf 725157614727577612) (lf 8120901705) (lf 8120901705)) (node (lf 139105067032763) (lf 1126027460996972648) (lf 139105067032763) (lf 139105067032763)))) (node (node (node (lf 110511187370117) (lf 3424537) (lf 5534662810227242549260) (lf 110511187370117)) (node (lf 12215238823) (lf 9371657641756916432920) (lf 9224416987425234813010) (lf 12215238823)) (node (lf 117111747322053) (lf 9372062976718496792620) (lf 117111747322053) (lf 117111747322053)) (node (lf 14966972575) (lf 765700457271476244) (lf 14966972575) (lf 14966972575))) (node (node (lf 113809185431691) (lf 3547567) (lf 9224119712466432475150) (lf 113809185431691)) (node (lf 130304812884109) (lf 9297933718055750565916) (lf 130304812884109) (lf 130304812884109)) (node (lf 100344827939109294114947084) (lf 9150666026733141884986) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943787) (lf 88521021751322) (lf 16040943787) (lf 16040943787))) (node (node (lf 3691192343) (lf 3473785) (lf 7453367393773962166294) (lf 3691192343)) (node (lf 12685058197) (lf 9371720695450234617886) (lf 12685058197) (lf 12685058197)) (node (lf 119861130461395) (lf 9372081032898448162936) (lf 119861130461395) (lf 119861130461395)) (node (lf 9445818464107210014928) (lf 93469293838378) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 51129237069837) (lf 8043555114444149587984) (lf 7748542328248197529636) (lf 51129237069837)) (node (lf 8389107757) (lf 7822230227550390878248) (lf 8389107757) (lf 8389107757)) (node (lf 67626206978075) (lf 1157518572118163468) (lf 67626206978075) (lf 67626206978075)) (node (lf 68727329366109) (lf 137449758998644) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 11476787339) (lf 3359007) (lf 8707538819708075819020) (lf 11476787339)) (node (lf 8560118009301034123428) (lf 7822230218754297856024) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14362984648) (lf 7822347324439237607470) (lf 14362984648) (lf 14362984648)) (node (lf 1827033) (lf 1157562553120800788) (lf 1827033) (lf 1827033))) (node (node (lf 44531361898509) (lf 3342667) (lf 9224416950041839468558) (lf 44531361898509)) (node (lf 131403519221931) (lf 7379517370382741323804) (lf 131403519221931) (lf 131403519221931)) (node (lf 8707800064226900869260) (lf 9372026963314640552008) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127639725) (lf 1044925284308811812) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13745439023113) (lf 3473791) (lf 9224317875248083648534) (lf 13745439023113)) (node (lf 12282290327) (lf 7527091324072197799966) (lf 12282290327) (lf 12282290327)) (node (lf 119311307530389) (lf 725157614459142152) (lf 119311307530389) (lf 119311307530389)) (node (lf 66528305913909) (lf 107759924707361) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 34636696870935) (lf 8043681215233716191248) (lf 882796794214907942) (lf 34636696870935)) (node (lf 4228309023) (lf 9371864816135868874792) (lf 4228309023) (lf 4228309023)) (node (lf 138003676356819) (lf 76973598842892) (lf 138003676356819) (lf 138003676356819)) (node (lf 14093889002893577404478) (lf 8559928836122088685576) (lf 14093889002893577404478) (lf 14093889002893577404478)))) (node (node (node (lf 95117487743115) (lf 3457321) (lf 7748515293456293724172) (lf 95117487743115)) (node (lf 102816082649227) (lf 8855419023669752184856) (lf 102816082649227) (lf 102816082649227)) (node (lf 14564270217) (lf 9372080992216517935150) (lf 14564270217) (lf 14564270217)) (node (lf 15906709733) (lf 1157552657650221078) (lf 15906709733) (lf 15906709733))) (node (node (lf 7674638256168252850316) (lf 3359067) (lf 8781388850795878055956) (lf 7674638256168252850316)) (node (lf 7583703087) (lf 7822338307344378200092) (lf 7583703087) (lf 7583703087)) (node (lf 14966972619) (lf 9298239989218691383372) (lf 14966972619) (lf 14966972619)) (node (lf 9298226494919463764140) (lf 1157532867514368038) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7969822190145161576584) (lf 9150269686876188377104) (lf 7748380193164053757978) (lf 7969822190145161576584)) (node (lf 12416524441) (lf 8043699237328807100446) (lf 12416524441) (lf 12416524441)) (node (lf 14564384979) (lf 909815644542287880) (lf 14564384979) (lf 14564384979)) (node (lf 113643749955257345633878072) (lf 141300801110090) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1318945) (lf 9298275985030361579536) (lf 9224254835848416624682) (lf 1318945)) (node (lf 516145) (lf 8855220876281263800364) (lf 516145) (lf 516145)) (node (lf 8389369941) (lf 1157516373229092878) (lf 8389369941) (lf 8389369941)) (node (lf 2105597) (lf 8781325793804024987656) (lf 2105597) (lf 2105597)))))) (node (node (node (node (node (lf 10000343173) (lf 3318163) (lf 6125057697579801018376) (lf 10000343173)) (node (lf 1319071) (lf 6346382606463792283672) (lf 945849388021465130) (lf 1319071)) (node (lf 499745) (lf 9297969755648862617644) (lf 499745) (lf 499745)) (node (lf 14832853205) (lf 882794047180668942) (lf 14832853205) (lf 14832853205))) (node (node (lf 86321394720901) (lf 3260715) (lf 8707809035685718540300) (lf 86321394720901)) (node (lf 1053937981860438154) (lf 9298275989428408090648) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 8560262142083443753096) (lf 8855355988668131672116) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15369543845) (lf 1157555956185153558) (lf 15369543845) (lf 15369543845))) (node (node (lf 46731190542357) (lf 3408225) (lf 8781559987581718446100) (lf 46731190542357)) (node (lf 7583703081) (lf 8043708243428550230044) (lf 7583703081) (lf 7583703081)) (node (lf 16040845519) (lf 8855392031758801862734) (lf 16040845519) (lf 16040845519)) (node (lf 62129856700463) (lf 1157540564095877158) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 50031738724379) (lf 6641530507245635469328) (lf 7453367395972985421850) (lf 50031738724379)) (node (lf 34638576050203) (lf 8043708244528061857822) (lf 34638576050203) (lf 34638576050203)) (node (lf 1761491) (lf 1044923633363648520) (lf 1761491) (lf 1761491)) (node (lf 69827377979483) (lf 1062964968028782625) (lf 69827377979483) (lf 69827377979483)))) (node (node (node (lf 1122313) (lf 3490065) (lf 8781559980984648679432) (lf 1122313)) (node (lf 125906229502117) (lf 6420178589958019465240) (lf 1062957271984472132) (lf 125906229502117)) (node (lf 2105529) (lf 8855364991469339918380) (lf 2105529) (lf 2105529)) (node (lf 8523604047) (lf 88520216444942) (lf 8523604047) (lf 8523604047))) (node (node (lf 1171471) (lf 3391803) (lf 8707538820807587446798) (lf 1171471)) (node (lf 103915460059301) (lf 9297870667660967264284) (lf 103915460059301) (lf 103915460059301)) (node (lf 1053962173398212746) (lf 9298077849736501100602) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1117024664621449416) (lf 1157536165243994138) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 117110136283269) (lf 3408241) (lf 8781388851895389683734) (lf 117110136283269)) (node (lf 1482805) (lf 6420241643651337650206) (lf 1482805) (lf 1482805)) (node (lf 14027448465) (lf 9372026971011221946454) (lf 14027448465) (lf 14027448465)) (node (lf 1974385) (lf 909820594022334506) (lf 1974385) (lf 1974385))) (node (node (lf 120409073868939) (lf 7526983229984559317008) (lf 7748380198661611896868) (lf 120409073868939)) (node (lf 12550758555) (lf 7822194198753371848744) (lf 12550758555) (lf 12550758555)) (node (lf 16711885015) (lf 725162012774154252) (lf 16711885015) (lf 16711885015)) (node (lf 1144052860663447738) (lf 129753177555052) (lf 1144052860663447738) (lf 1144052860663447738)))) (node (node (node (lf 110512261243017) (lf 3195163) (lf 8707502790911056789516) (lf 110512261243017)) (node (lf 89462576903014139050622984) (lf 6420241640352802766872) (lf 1126015363751772242) (lf 89462576903014139050622984)) (node (lf 125907571875973) (lf 8043618181331607306286) (lf 125907571875973) (lf 125907571875973)) (node (lf 778273) (lf 909808493555621908) (lf 778273) (lf 778273))) (node (node (lf 113810124955787) (lf 3342661) (lf 7748515294555805351950) (lf 113810124955787)) (node (lf 8707709974640019669132) (lf 7527055294175667142684) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886871749) (lf 9372080998813587701818) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727060930637) (lf 747687708901818404) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10256777044239291973655) (lf 3375485) (lf 9224254824853300346902) (lf 10256777044239291973655)) (node (lf 1396149973103861782) (lf 7822203200455068467230) (lf 1396149973103861782) (lf 1396149973103861782)) (node (lf 64327135158341) (lf 88521021857818) (lf 64327135158341) (lf 64327135158341)) (node (lf 1007733) (lf 909834887673495620) (lf 1007733) (lf 1007733))) (node (node (lf 86322065875085) (lf 7527082309176361648144) (lf 8781596025174830497828) (lf 86322065875085)) (node (lf 16980091067) (lf 9297996775047603634216) (lf 16980091067) (lf 16980091067)) (node (lf 50033349713947) (lf 1157536164304470028) (lf 50033349713947) (lf 50033349713947)) (node (lf 114852675792889672121417788) (lf 7453115184498247565320) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 7453250302387237781643) (lf 3178789) (lf 6272586616372495335436) (lf 7453250302387237781643)) (node (lf 1400875) (lf 8043618169236979400728) (lf 1400875) (lf 1400875)) (node (lf 57729259970569) (lf 9371873826633658515502) (lf 57729259970569) (lf 57729259970569)) (node (lf 1810641) (lf 1157516373765963798) (lf 1810641) (lf 1810641))) (node (node (lf 82208726765350394861289480) (lf 3359055) (lf 1125977980356427790) (lf 82208726765350394861289480)) (node (lf 131403384971407) (lf 7600896313666168111132) (lf 131403384971407) (lf 131403384971407)) (node (lf 61028331806795) (lf 9371873843126332932172) (lf 61028331806795) (lf 61028331806795)) (node (lf 139104396091597) (lf 1071946882073083940) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 48932092846101) (lf 6198790635077291409424) (lf 1062931983217033238) (lf 48932092846101)) (node (lf 8120639541) (lf 7822257243650597011486) (lf 8120639541) (lf 8120639541)) (node (lf 121510330671253) (lf 725162012505718792) (lf 121510330671253) (lf 121510330671253)) (node (lf 17114521783) (lf 945866977925742625) (lf 17114521783) (lf 17114521783))) (node (node (lf 34636696838159) (lf 8855355968876922372112) (lf 8781596026274342125606) (lf 34636696838159)) (node (lf 12819325103) (lf 9150566937645734903848) (lf 12819325103) (lf 12819325103)) (node (lf 120410684874907) (lf 1157562552583929868) (lf 120410684874907) (lf 120410684874907)) (node (lf 17114816735) (lf 7453151213295266594824) (lf 17114816735) (lf 17114816735))))) (node (node (node (node (lf 11074117765) (lf 3482023) (lf 747672312719130632) (lf 11074117765)) (node (lf 1351717) (lf 7379400274593406222360) (lf 1062942978333311018) (lf 1351717)) (node (lf 96718788214909369626001440) (lf 8043618180232095678508) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832804045) (lf 1157536164438687758) (lf 14832804045) (lf 14832804045))) (node (node (lf 112710479126669) (lf 3440941) (lf 1062926485658894348) (lf 112710479126669)) (node (lf 59926672416811) (lf 6420178592157042720796) (lf 59926672416811) (lf 59926672416811)) (node (lf 1486237360290627659) (lf 9150539922645040398388) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 66528037642281) (lf 1125988427595989014) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1243039678521868309) (lf 3514795) (lf 1044916485195890708) (lf 1243039678521868309)) (node (lf 11879702673) (lf 9150566931048665137180) (lf 11879702673) (lf 11879702673)) (node (lf 5436465225) (lf 9298239990318203011150) (lf 5436465225) (lf 5436465225)) (node (lf 13503584177088541343790) (lf 1157554857747251238) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 10404369013426501156891) (lf 7600761199080276983824) (lf 7748542322750639390746) (lf 10404369013426501156891)) (node (lf 11585104751533025091626) (lf 8043744273325080887326) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 14967038103) (lf 1071945231127920648) (lf 14967038103) (lf 14967038103)) (node (lf 68727731871803) (lf 141301337981010) (lf 68727731871803) (lf 68727731871803)))) (node (node (node (lf 40133852274697) (lf 3227925) (lf 8781596009781667708936) (lf 40133852274697)) (node (lf 1026919682631049348) (lf 7526983234382605828120) (lf 8781596046065551425610) (lf 1026919682631049348)) (node (lf 9445588753034933305504) (lf 9371909854331165917228) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967070927) (lf 725162013311025172) (lf 14967070927) (lf 14967070927))) (node (node (lf 43432789811215) (lf 3350935) (lf 6125057700878335901710) (lf 43432789811215)) (node (lf 130303739125901) (lf 7379454319987958022172) (lf 130303739125901) (lf 130303739125901)) (node (lf 42336231399437) (lf 9371873833230728282170) (lf 42336231399437) (lf 42336231399437)) (node (lf 1117024664621220008) (lf 1157540563290570778) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 954862087250813060) (lf 3506545) (lf 7231889371298733047830) (lf 954862087250813060)) (node (lf 11363464596172608667668) (lf 7600833264370896437278) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 14027399313) (lf 9372026973210245202010) (lf 14027399313) (lf 14027399313)) (node (lf 111225898279995991999184976) (lf 1157540564364312618) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 981886983818403978) (lf 8855148803294062952464) (lf 7748398213060121411620) (lf 981886983818403978)) (node (lf 9224227824150619963546) (lf 7379481348182792060968) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14564368537) (lf 738667307118895116) (lf 14564368537) (lf 14564368537)) (node (lf 1144052309766652090) (lf 1157562559026380908) (lf 1144052309766652090) (lf 1144052309766652090)))) (node (node (node (lf 900812294652502148) (lf 3326235) (lf 7453151215494289850380) (lf 900812294652502148)) (node (lf 128104447402149) (lf 8043555118842196099096) (lf 128104447402149) (lf 128104447402149)) (node (lf 1026937276964864197) (lf 8855337970971087274030) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 729169) (lf 1044923634168954900) (lf 729169) (lf 729169))) (node (node (lf 927828394321764490) (lf 3490121) (lf 9224281842053018107918) (lf 927828394321764490)) (node (lf 61026049810471) (lf 8855220867485170778140) (lf 61026049810471) (lf 61026049810471)) (node (lf 130305886871693) (lf 9371864833728054919240) (lf 130305886871693) (lf 130305886871693)) (node (lf 1639378441600868428) (lf 882795691481792545) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 118209782210711) (lf 3473789) (lf 8781559988681230073878) (lf 118209782210711)) (node (lf 12819292311) (lf 6862999530218191224862) (lf 12819292311) (lf 12819292311)) (node (lf 64327672045637) (lf 10805583988) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121131093) (lf 1044942876494856260) (lf 8121131093) (lf 8121131093))) (node (node (lf 121508719730837) (lf 7600896307069098344464) (lf 1062939679798427684) (lf 121508719730837)) (node (lf 12684992669) (lf 7822320299542938452008) (lf 12684992669) (lf 12684992669)) (node (lf 104575551798932480008470554) (lf 1044912086343491596) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1153060609606910140) (lf 5460875831733246869512) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 42334217707533) (lf 3309861) (lf 7748371178268217606156) (lf 42334217707533)) (node (lf 163831125229611) (lf 9298059816646293913624) (lf 163831125229611) (lf 163831125229611)) (node (lf 14027399365) (lf 9298140893534214635566) (lf 14027399365) (lf 14027399365)) (node (lf 2105561) (lf 882787994900373526) (lf 2105561) (lf 2105561))) (node (node (lf 79724190736521) (lf 3277139) (lf 7453160227091591118868) (lf 79724190736521)) (node (lf 8781505959783715651750) (lf 8855274910680699322396) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 61029271330831) (lf 9298113888429124780108) (lf 61029271330831) (lf 61029271330831)) (node (lf 139104127590573) (lf 141298250973220) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 84628054252200188107194376) (lf 6862873421732043227152) (lf 6125057707475405668378) (lf 84628054252200188107194376)) (node (lf 12416639157) (lf 9150422816960100646942) (lf 12416639157) (lf 12416639157)) (node (lf 972894631594852500) (lf 747686057956655112) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16644751542) (lf 1157552661139882058) (lf 16644751542) (lf 16644751542))) (node (node (lf 86441664369572614550765582) (lf 8043708236831480463376) (lf 1062940779310055462) (lf 86441664369572614550765582)) (node (lf 12819292319) (lf 9298239969427482083368) (lf 12819292319) (lf 12819292319)) (node (lf 8191345281055680184474) (lf 1157507577135939598) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445881521099197104318) (lf 6124994647185017716744) (lf 9445881521099197104318) (lf 9445881521099197104318))))) (node (node (node (node (lf 13221798021) (lf 3178765) (lf 8560054936911655288840) (lf 13221798021)) (node (lf 160532187676709) (lf 7895909108658213191704) (lf 909834884653596740) (lf 160532187676709)) (node (lf 1564833) (lf 9371846803936382615596) (lf 1564833) (lf 1564833)) (node (lf 14832738461) (lf 1044923633766301710) (lf 14832738461) (lf 14832738461))) (node (node (lf 112711552835717) (lf 3359023) (lf 666610817961197582) (lf 112711552835717)) (node (lf 59926403964941) (lf 7379409283991684235292) (lf 59926403964941) (lf 59926403964941)) (node (lf 120410416455883) (lf 9298239976024551850036) (lf 120410416455883) (lf 120410416455883)) (node (lf 1621361843598065704) (lf 747686059164614682) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 99516339658901) (lf 3244397) (lf 7231817313704694988822) (lf 99516339658901)) (node (lf 16174686381) (lf 9298239962830412316700) (lf 16174686381) (lf 16174686381)) (node (lf 7583965261) (lf 8855419056655101018196) (lf 7583965261) (lf 7583965261)) (node (lf 132507191861423) (lf 141298385190950) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 102815008792731) (lf 9297861653864642740240) (lf 945840591928442906) (lf 102815008792731)) (node (lf 12685107355) (lf 9371927861033094037534) (lf 12685107355) (lf 12685107355)) (node (lf 5973385289) (lf 1125988426656464904) (lf 5973385289) (lf 5973385289)) (node (lf 8255135803) (lf 1157555961688080488) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 92918464454789) (lf 3211543) (lf 1062924286635638792) (lf 92918464454789)) (node (lf 100617059377319) (lf 8855148807692109463576) (lf 1062960570519355466) (lf 100617059377319)) (node (lf 178125984563269) (lf 9298239971626505338924) (lf 178125984563269) (lf 178125984563269)) (node (lf 17114587351) (lf 747686058761961492) (lf 17114587351) (lf 17114587351))) (node (node (lf 43433863667727) (lf 3473729) (lf 738668411999256590) (lf 43433863667727)) (node (lf 103915460010125) (lf 7527046286976412385308) (lf 103915460010125) (lf 103915460010125)) (node (lf 51132458639373) (lf 9150566947541339553850) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906726059) (lf 1157554856941944858) (lf 15906726059) (lf 15906726059))) (node (node (lf 2080579607) (lf 3408249) (lf 8707628897198181531670) (lf 2080579607)) (node (lf 12416622757) (lf 8855211861385427648542) (lf 12416622757) (lf 12416622757)) (node (lf 6107603027) (lf 9298276037806919712880) (lf 6107603027) (lf 6107603027)) (node (lf 132507192107241) (lf 1157554858015686698) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 33537051025429) (lf 7527046280379342618640) (lf 7748515306650433257508) (lf 33537051025429)) (node (lf 4094074909) (lf 9150368779262130241576) (lf 4094074909) (lf 4094074909)) (node (lf 9150562459341049888920) (lf 1157516373094875148) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 68727732084797) (lf 1126030759531855982) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 11476770955) (lf 3473693) (lf 7453160222693544607756) (lf 11476770955)) (node (lf 101716168319113) (lf 7379481339386699038744) (lf 101716168319113) (lf 101716168319113)) (node (lf 1026937276964839556) (lf 9150503890549486485550) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 663585) (lf 81371645354004) (lf 663585) (lf 663585))) (node (node (lf 1187857) (lf 3244363) (lf 945833994858676238) (lf 1187857)) (node (lf 91277957943850287122169870) (lf 7822230220953321111580) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130306960629901) (lf 9150539933640156676168) (lf 130306960629901) (lf 130306960629901)) (node (lf 132507057873101) (lf 1157536165915082788) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 117659959230615) (lf 3383707) (lf 8707809041183276679190) (lf 117659959230615)) (node (lf 1499287) (lf 8043591150937750011934) (lf 1499287) (lf 1499287)) (node (lf 102762974726248130400632852) (lf 725156514947497992) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852433461) (lf 1157554859760517188) (lf 7852433461) (lf 7852433461))) (node (node (lf 8117414157133615939724) (lf 9371783738148436525072) (lf 7748398214159633039398) (lf 8117414157133615939724)) (node (lf 4228341807) (lf 8855355982071061905448) (lf 4228341807) (lf 4228341807)) (node (lf 121510733439131) (lf 1157554856002420748) (lf 121510733439131) (lf 121510733439131)) (node (lf 2089087) (lf 7231763262812585050120) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1207006484530069517) (lf 3309863) (lf 7748398199865981878284) (lf 1207006484530069517)) (node (lf 102815948431499) (lf 8855355973274968883224) (lf 102815948431499) (lf 102815948431499)) (node (lf 15638077641) (lf 9372026949020989390894) (lf 15638077641) (lf 15638077641)) (node (lf 9445732885817342951584) (lf 945844442500841494) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 97316510998665) (lf 3359063) (lf 675621315750838292) (lf 97316510998665)) (node (lf 8781505959233624260750) (lf 7822320292945868685340) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027448523) (lf 9298140910026889052236) (lf 14027448523) (lf 14027448523)) (node (lf 9298240007368016167084) (lf 1157518573862993958) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 6789122479188201341064) (lf 7822104113566684741648) (lf 8707601877799440515098) (lf 6789122479188201341064)) (node (lf 12416622761) (lf 8043681222930297585694) (lf 12416622761) (lf 12416622761)) (node (lf 12617996333166656897046) (lf 1157518571849728008) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 13872528070710125199416) (lf 1157555959674814538) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 8191210140627843104918) (lf 9371900831738748370960) (lf 7748515309948968140842) (lf 8191210140627843104918)) (node (lf 17114325151) (lf 9372080988917983051816) (lf 17114325151) (lf 17114325151)) (node (lf 6241869901) (lf 738678859104550926) (lf 6241869901) (lf 6241869901)) (node (lf 1056889) (lf 7748308125674411048968) (lf 1056889) (lf 1056889))))) (node (node (node (node (lf 319497) (lf 3375377) (lf 7748515291257270468616) (lf 319497)) (node (lf 99517145063557) (lf 9297861658262689251352) (lf 8781596042767016542276) (lf 99517145063557)) (node (lf 1548449) (lf 8855355984270085161004) (lf 1548449) (lf 1548449)) (node (lf 8523604059) (lf 1157554856136638478) (lf 8523604059) (lf 8523604059))) (node (node (lf 7527046280383705464964) (lf 3424565) (lf 7231799294908138962958) (lf 7527046280383705464964)) (node (lf 90673421238059478307651596) (lf 7895918118056491204636) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1053962173398221003) (lf 9372080996614564446262) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 136905372803273) (lf 1157518573057687578) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 117110136316053) (lf 3285391) (lf 6125057705276382412822) (lf 117110136316053)) (node (lf 12550856885) (lf 7379454321087469649950) (lf 12550856885) (lf 12550856885)) (node (lf 7583965201) (lf 9372026969911710318676) (lf 7583965201) (lf 7583965201)) (node (lf 1144046262788374702) (lf 882798990016725025) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 120409073885339) (lf 6420178585559972954128) (lf 1125984577426194458) (lf 120409073885339)) (node (lf 12819325099) (lf 9298275992726942973982) (lf 12819325099) (lf 12819325099)) (node (lf 5973286937) (lf 1157503178955145228) (lf 5973286937) (lf 5973286937)) (node (lf 140204578791611) (lf 1157562558757945448) (lf 140204578791611) (lf 140204578791611)))) (node (node (node (lf 110512261111941) (lf 3473689) (lf 6051171644292049518604) (lf 110512261111941)) (node (lf 1384489) (lf 6641584554839210524696) (lf 1062964968565866578) (lf 1384489)) (node (lf 125907840344261) (lf 9372080991117006307372) (lf 125907840344261) (lf 125907840344261)) (node (lf 17114587295) (lf 1157518572655034388) (lf 17114587295) (lf 17114587295))) (node (node (lf 96217938927759) (lf 3178821) (lf 7748398200965493506062) (lf 96217938927759)) (node (lf 6936768500368374268044) (lf 9371720694350722990108) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344827939109294114897932) (lf 9298239979323086733370) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16846250187) (lf 141297579884570) (lf 16846250187) (lf 16846250187))) (node (node (lf 47832447000599) (lf 3506553) (lf 7748515298953851863062) (lf 47832447000599)) (node (lf 12148056213) (lf 6862972508620426952734) (lf 12148056213) (lf 12148056213)) (node (lf 14363033811) (lf 141296371245064) (lf 14363033811) (lf 14363033811)) (node (lf 9445818464107210014896) (lf 141298653626410) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 85837127537679366701088780) (lf 9297933711458680799248) (lf 909817292467552292) (lf 85837127537679366701088780)) (node (lf 8389107741) (lf 7379535391378320605224) (lf 8389107741) (lf 8389107741)) (node (lf 52232909905947) (lf 882782497342234636) (lf 52232909905947) (lf 52232909905947)) (node (lf 68727329366077) (lf 141304022384756) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 13624270987) (lf 3408159) (lf 8781325796003048243212) (lf 13624270987)) (node (lf 8560081976655523119240) (lf 9297969744653746339864) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1687752) (lf 8043708253324154880046) (lf 1687752) (lf 1687752)) (node (lf 1827025) (lf 725164212468531222) (lf 1827025) (lf 1827025))) (node (node (lf 44531361898505) (lf 3391821) (lf 1062927585170522126) (lf 44531361898505)) (node (lf 131403519221903) (lf 7822239228152575868956) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707854109071898132620) (lf 9372062992111659581512) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 130307900154029) (lf 1157552658589745188) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 48929945346069) (lf 3506559) (lf 8707908120375079010326) (lf 48929945346069)) (node (lf 3825655833) (lf 8043600158137004769310) (lf 3825655833) (lf 3825655833)) (node (lf 121510330785989) (lf 1157503178686709768) (lf 121510330785989) (lf 121510330785989)) (node (lf 68727329169461) (lf 107762944999492) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 52228882915351) (lf 9371846788543219826704) (lf 7748542329347709157414) (lf 52228882915351)) (node (lf 4228243487) (lf 8855364989270316662824) (lf 4228243487) (lf 4228243487)) (node (lf 122610245066907) (lf 88520082227212) (lf 122610245066907) (lf 122610245066907)) (node (lf 14093889002893577273406) (lf 8707502788712033533960) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 112709673787531) (lf 3506473) (lf 882782500563746828) (lf 112709673787531)) (node (lf 129205167055019) (lf 9371927857734559154200) (lf 129205167055019) (lf 129205167055019)) (node (lf 15638012041) (lf 8043618184630142189620) (lf 15638012041) (lf 15638012041)) (node (lf 15638241477) (lf 1062931982679547926) (lf 15638241477) (lf 15638241477))) (node (node (lf 7674638256168252850312) (lf 3391835) (lf 7231871355800711905300) (lf 7674638256168252850312)) (node (lf 3288703017) (lf 8043699236229295472668) (lf 3288703017) (lf 3288703017)) (node (lf 16040714443) (lf 9372026965513663807564) (lf 16040714443) (lf 16040714443)) (node (lf 9298240007367613317292) (lf 909818389160312865) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 7969822190145161560200) (lf 9297843639466133225488) (lf 747682208323780634) (lf 7969822190145161560200)) (node (lf 16711622825) (lf 8855355976573503766558) (lf 16711622825) (lf 16711622825)) (node (lf 1777879) (lf 945830694041690120) (lf 1777879) (lf 1777879)) (node (lf 16712016057) (lf 1126010965704917025) (lf 16712016057) (lf 16712016057))) (node (node (lf 270367) (lf 9372062961325334003728) (lf 7748542331546732412970) (lf 270367)) (node (lf 516129) (lf 9297942734051098345516) (lf 516129) (lf 516129)) (node (lf 6241820701) (lf 765690004797399054) (lf 6241820701) (lf 6241820701)) (node (lf 2105593) (lf 675614718681071624) (lf 2105593) (lf 2105593)))))))
set_option maxRecDepth 524288 in
private def p41414 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd9c3478a7b160a16849d153d78d8a1ffc3fd8d030ffa34144008cff0ce619bc2158421057e4d8c33e868327ae322c3ad8f9b0d1a1a3c6678bdd007e121a9ebc7ff0ff6340c3fe8d05100233fc3f886730cde109c21083430236049c003812114f633c42438b050b420db43ac93d7199d4f8e00282c8a7c310ac21082c900ae0b029efc1b3051a1b2403580a51bad4f7640087ff1f363bbc12c86aea7b71df4236893d27b324b446653d78d1a4e8a9eac2bb0ded4f4e40087fb0cc210b420c851b0a3a143c5ce89fb1a2203040fd53d1800a000a9e7c8cb127624a29e6c8010ff610ac213868b279e1a3434993cd17e14f3e34588010ffe1fec21584271a721a445fa93cd80064f2e00b93c9801609929e3c42b084e097413193c58012000a9e1c05700054f0621893a8a77f204c44053bd84b208aa9ddc7591f514ee60068002a76f016400153b5812e000a9d9c4590ed94ec60318002a75f020c00153aba75607129d6c08500054eae33786692753040c2b953a78612147c39a53a587721f229d1c3bf0c0a1df43e493a1926e4e7e4a58948a73b047c0bf539ba72e10ea9ccc7ff10021aa29cbc8c710e2085a9cac86f2727240c4625391913e4e3e49d894c9087204c421538d807e000a9c5c6b50cf220043ff87fd0ce61aa4353821926761bfa9c4c7fb0ffe1daa9c3c1870f1e3b0a9c2c60503894e0e79b8dd705223b8a9c0c8010ffa19cc3348685002e1bdc37f86b509b54dfe1d38324a6fb004c9bdc06100054de61d5832499eb20043ff8cf50d8e34aa9bbc05b03614dd640087fd0d621bd29b9c3ab03514dc63478ba4a6df19cc3378011000a121a9b6c58908c54dae7dc93698e8e3eca9b3c05b00054d961968216a6c720043fe86b70de94d86306819d03ad4d7e1f481a103f14d763508780a6b74d6c1da83b115794d6e55a83bd15e54d663fb85930c361962992d32503894d5e20c866103f14d560cd8002a6a70de419046ed8dda19ea9a8c055013d4d3e10c8342a69b0f14191534b8cb21f7c4aa8904a61b1ffc986534984120f141f2842ea68f0de41b98320a68b1a1c11653438d0208b29a0c30b05894cfe02a80028e8b20042968744a67b37046e1842ea67710f430784daa6731a7433d533790021d1299ac6070c12115a999c8b3081d4cc61f68324a65f1ca4386532d8fbe4c5e98b840ea657086413248ab90b20e4440888aaa653204c4885327901a24e2992c65910a6252c483532392962232990c37706e20c8298fc2090c2e02640eb531d929623c2486c811121a196298dc3bd2633180436682a1097e224c471c90f11c54c5e458895592ae2552423c847106f251441b51c1a396171c8e0531592962272989c9370ef121264998848a6233b4c768842ea61f19fc22a530d8d4a1e02985ca3b0eb628e2984c313079208646d8cdb31b6210ba983c3130792086415f530587860c8a981c6bf09b13bc67788ef3085d4c0610592e50cde10ba97fc43d0ad14bf60e2833510aa4bee49d889ea5f31b0433d52f78cfa19ea97ac3c9062610ba979c6850d0e13620bbc20b02ed07ce10381f2a5e310f424352ef8d6619ea976ce371c7210ba975cef51dee10ba425c193109609b2443c7ad0ffa18543ea484b9096247c44352e9863e28aa71fc33f025138f671e8e3f085d49fe248927f04d94b9e1aa823ca5cb082c0be52e3840e0fa40f952d5877e4b52970c6c3094d4b7e3f28770a5b31b0496c52dd8b0e150a96dc3af064522964ab88a4a5b30ea414552d78d7219ea3f1c7f30fc54b563fa8605081e071445992d39296214a968c7f90e664b3e207892b125a22da966c2bb045d4b2e2b18540a593252c49352c78cb223f44ab8904a58b015c154809aa587255c47b52c1924a239e4ab88e6a57f1b444a1c883122b250c48a52bda4fe124a401c26b1106200c48a86d4a577200c48a86cea57320043fe87fb1a2a1c1468752b78ffa2ffc62c52b5859e0b5470152b38ce619a4001800b256300142714bc58856108400b801105912f0e40087ff178a2efc3468bc291174a2443948099012222a957c495255b49fc13752ab8b120562954c00904554a9e00980029cf3002c00148d79266235a442d26d1cf120164428213100a21aa94ed29d1f1521c640488709cf31ffc3fd876b06ae009473c52a58e923ea2951c7491e7d4a4640087fd2521219e4018867042d4a8610b929fa512220a94ec7491f654a5640087fd252920ae4a1882aa53706d40c85299824e000a94bc06f1bad23be48f88eea52b0aac37b5293859e09aa948c4c70de922fe45f8492a51f042472c528d8cde19a400980170ae54a2e0da8112a513250c43348179286205a943c05301a14a160088002a5071d34687526ba4fa12525ffc8010ffa49ac5ff48bf91a6200c43388bf042a1d5c21d5281a4e610da93fc88924fb240c46d527b895a124a93cc74d19f549de0089262a4eb124c21d927391a649c64a188bea4df17bc936c7ff0ff6161c3b4526b90021ff436586cd18e92ffe5ff86c717f949a614c84b324cf06d403c5265800a498e0298002a4c312b421d525f9266221292ec5890a85496692c8f6aa4b71b2c3668d2ca4b31d247be42e390021fec171871e9cf33a2c3a48e78a4af3ccc1678f96a4ab0d543b552539f160b3c78352518a360c1c3488732a49f10ac213823704b9) (ReplayFast.packedGroup 6 0xa8439a92c9111933c63bb8069041e1fec3fe8d05100233fc6788027008a27ac10283090a3e03b4410880b111a4bf46458219184a1b241de82a0a5fb1fec678804714f601144f587ff1a061ff4682875b262933c63bb800f0ff61ffc68187fd1a0a19a4216842125fa1d6c3ac8c8b19e208649c2812527e54e16339842d08560294051805301fd4bf63bb800f00d2083c3ff87fb1a061ff468286730cde10b42158427270a27ac07f805327ca2c140518605077e0864645836725fa040c082939ca5fb080497e53e58eee0b443fd87fd1a0a200467f808d27c94e1616887fb0ffa34144008cff270a08649f2538590021fec67f851f061208143bb8069041e1ffc68187fd1a0a1fc4337842d084e322c1dc8367262a29ec0bf8103066a227444f880b101a2084459885501d2103c9fa938516094fd605387fb085a071c9ab8b8503c23afa98ac7fb0eee003c334842d08424c540818105160a4fce99f81d4a717202c44e8330a62b1ffc3fd8d030b420d9c3fe8d050772200467f851f061208143bb8069041e1fc4330842d08320cd444e880b104220ec45980e902d6103c053813503ce07ec5c24777841e0b443ff87fb1a061ff4682880119fe19bc334842d0856109c21087770d161a343478ccf17ba316c4f5938b040a4fcc162821919160ee49fa81d9160a4c54131817f14f60b8c0828e550e52394a98ac367004e011c53d85a1020a05bc19a931510754fd63ff87fb1a060d9c3fe8d050772200467f868f17ba1a3466782d102060cd444e880b10764fd4013804714f64fde2d0816ea7eb1a2c215842704c63ea43948fb305c71af417153f3a7161fec4008cff05a21ff468293e5984a1b247d4538b8ff61ffc681880119fe1ddc3468ccf0d1e2f7462d89eb05a21ff46828669085a10843ad8759191633c410c821f184a4f7c582812503b1316e339842d08560114080477785a21ffc3fd8d030ffa34144008cff0cd210b421087771916316c10c938b184a2c1436481d91f5204943ac8cf098b7316c40086810ffe1aa29cec17f14f54e2e3fd87771916316c16887fd1a0a200467f8673085a10ac10c821f04b2309408093df13d5339e34088010ffe093c35447778ff61ff468287ff1a060d9c1dc875b041e1fc4198889d101624dc3bb4c5b8ff61ff468287ff1a060e263a68f9a85a30e243fe88010df61fec3ff8d031a0a19bc334842b08424f943ac8cf105a20afc9b186830dff49b42b442d18ff61ffc68187fd1a0a1d6467886ff0712200437d86c519fe1fc42158419041e0864155822717ba1bd49ba836b060e1a3c359938b1e6635247cb8f9f0f6e4e74013824b10f6203445a8929081e1cd416885110a3e316c67389eb01860bca9cec3890dfe20043fe86fb044e1bd49c587ff0ff6340c67f821917ba1a3c339866f085a10ac21381011b1227ac016939d14f54f9637f83890ffa200437d87fb0ffe340c67f93e50432089c9f8cbdd0d1e1aa47cd46ff87121bfc3fe88010df61fec3ff8d031a0a33fc339842d0856322c3ad8de127ca0aac34286f526ea08b435986b51f7e4f5c9f8824d020236544f580d926ce38a29f8cfb31e7e1fec215841905de3c5c1678c5aa7cb1ff440086fb051a10ac21082bf1dde4d8c33e86831f363d84346868f19f310dc654d39504250e2637f87fd10021bec36287fb0ffe340c6828cff0fe219a4216842100d20aec15793e5004e4fbc67c93f119160ee41b38f3f1f363534346868f199e2f74022804713d629ec184851f0b4203b44108823104a202c406880f129220f445b87c90f8605bc207860502060e2458281d526aa32a29f8c0690ffa200437d82bb27ca009c9f78cf90dfe1fec3ff8d031a0a33fc216842708423e6c6a683430d1a1a3c0818ccf17ba0114023800313d629ec02a805301020c241b693571d7e38a458292d503c22e129f7c7ff0ff6340c3fe8d05084e10843ad8759191633c41a18103024a047c5828a7b040218141df81c50b420db40b793ed90a6252c41d53e58ffe1fec68187fd1a0a4fb43ad93e519154fb63fe88010df60aec3ff87fb1a0633fc215842719f209945ee93eb8d1e3e6a67cc7fd10021bec15780690d8a1fec67f87f10ce6198421584190d1619f437a93750d661ad467c8b05011a27ac10283090a3e1cd44978811104e03a405382f30a1a316c0588ce699f31fec3fe8d050fe219a433084210832080430283bf0f9225444088859038606041d785f31952061c67c53e9901e24aa9f2c7fd10021bec15d80690dfe1fec3ff8d031a0a109c2108759068633c40818125023e2c1453d82010c0a0efc0e285a106da214c405883b02de4f945ee802d13d64f9e03e8002a7cb1fec3fe8d050ffe340c3ac8cf1084e200437d82bb08420d0c0928b05077e1b1430287f10402040c03481c510b220444a887c7055e1bfc21582650cfa1bd435a933f27af1e0c3fd87fd1a0a19a4330842108320ebc2f98ca90f1e33e237fc7fd10021bec3fd842708424f5c00686ff000a4f94645800f06851bfe3ff87fb1a06200467f868b0d1a4dbc66746fb8dfe19e437d53e58ffe1fec68183670ffa34143ad86c50fe219bc216842727ae024c0068b0502fe4e8c2d08a7aa7af1b143ff87fb1a061ff4682880119fe1fc43378669085a109c21093d70012089410d801319162f740bf81d90eb6)) (q (ReplayFast.packedGroup 6 0x34e4334842d08420154041808103aa0b4437d8c3902321b349dd8d1e85ff0014001842d084e19bc0bd81030ffa1fec4008d3b0ffe34e4330841900a607ec5ce82ff1632046404180811a3e0b4437d8c390eb21b347d442ff83fe014c02b802700d21ff43fd88011a761ffc69c87f10856106430283bf280a214c40588791166506461c941717e20dac17f840f07be0f6463b938919820bb4118831f048e084464c54178ff61ffc4008d39008e010466e89fb0602505aa0cc7fd0ff6200469d860503fe01a4a028853101620840298057004e10ac20c807d010a27ec168851901da0bec1828c7717e20bb411b9388a82f20043fd87fd1a76181428e87f10b3a080448386590c4a349c410866f084e03b4013802f150a4b94a0ac14d2711504e40087fb0ce619a4216842b0842136c24e805f00c6126c69780fd03ae4d5c68889fb16322e7405781851be550464878840a81f0bf439a5257a4ae3c22a06cf231eb60b3c77e540b80be000a681c6911a05502640087fb05d61c7aa03c14d25c950161df81c4a74b1d6c9d2540386ce1df269fc8010ffe08fc34786af1f352f5640087fb17aa1a3469f4bd590021fec5ea8cdca65710ac213932aa7af1a3c9eb540190ba24129ffc65927fb20f449d8908901f203c412485d92ae21729fdc1a300054e3e9c788f2a7f302f400153f580ca000a9f8c7531ec14fbe00a8456a7c305bc9f681c4a72310b411e8151018a4e429efc42d08c6054c0639391832a4d5a97ec7ff0ff64bf2199d39106654e562868462a7171fec3b5538580aa4d5a97ec5910ed130960b881568eef20043fe87fb0eee309469d528f885610841648777100d3a0e03282c49a9704044fd4d3f8d262fc25eac68f17a9340e0188d8899ff1ff43fd87ff1a7a200469d86730cde121c670868d005e3622678c6590efa4c9c4844c258d9630fa403c7fd0ff6200469d8673085a10ac21081010592280461f806f0d96375a3bbc8010ff61dda3e0c8010ffe1abc3fd8d39150a2fc466e8693006636223bbc6c70d9a30e2168c77705a21fec4008cff0ffa34143e086c9184a4f844038002999f1d6c9474bdd8eb60ee4199877d113a252c49b4b8586ba1db23e0c2d10eee2c140348cf10f8129ee21d89eba72a08523e0cb05100e1ddc1688669085a10844f587c106a6000c9f0805500a64e140ea935702a2045c19047c1960a201c93187c093d70b446c687771dc61fec215842717b91f06667868b10021fec67f8673085610b407f89eb06121fc428f87351256203c48588b71252203449c82d11c3e352c3ff8d030ffa3414330842708421064741930103f629ec5c285a106da07a40f3877d0cb21f042074cf1804e4fbc7d44b05900e1ddc16887fb0ffa34144008cff0cd210b4215842105923094364938319e227ac9ef92fd16092f7612d8f0f04822f72678c77705a220043fd8cff0ffa3414210842b059230943649383100e19cc2168c8b81fa231602e8002900f333c3bb82d10ff61ff4682880119fe1ffc334842d0856108440388c5059230943648dd71b1a001c0ec8b0500d627ac01b80390d5d23164038ccf0d161ddc16887ff0ff6340c3fe8d05100233fc3f8866f085a109c0348005001a4fbc6c68d3f02fe1b2453d8c250b420db4044877d13d62504184851f01da204e4098828900f1ddc16887fb0ffa34144008cff0cde10b42138421004e4e2c006817f14f6201c4f58089010e309458286c91ca604141a18c8a900f1ffc3fd8d03085a109c013866f271600340bf8a7b06da16840088069199e33c434582d10ffa34144008cff0612147c0178807184a024c58288c519164b263ad81051cb123162108777084e0d0a403c7f10d924b2439a8f57125210dc40688c51272201c3be886f0eb608529c5c027084e10ac3bb87fb19e22f7412d800105a21ff4682880119fe19cc334842d08420b240808c2513d61b249c18dd700d603645828e1f03ae0b841418197019933c6013877705a21fec3fe8d05100233fc339866f085a10ac213842119e20b240808c2513d61b240168ee31bae29ec108806b02fe322c0908b0499e31ffc3fd8d0306d6009c667868b0eee1ff4682880119fe1fc4337842d084e1084006817f14f6168401689eb068602240438c8b184a2c143ad86c92745333e3bb82d10ffe1fec681880119fe10ac2108cf105924e2c5ee868f27e24dbc0028089199e362401889eaa7e31ddc168931519e14f961208f08a7af00b46c4539d83b638629c5c777085633c4213826505a21084215877726f70b240029315a7c2000a678c77705a21fec3ff8d030ffa34144008cff0cd210b42158427084230943648f950d1a1a3c6678bdd04ca009c022803f13d64f7c5828cf127064bf69bd81d699e320043fd8cff13d6147c16887fd1a0a30943648d4b077a0c0c3bb87f100d2027c9f780ed00ae016402a882127ae202c4a487c28eef0b443fd87ff1a061ff4682880119fe1ddc0078cf117ba1a3c97e8c2504561b243408f94a5fb1ffc3fd8d030ffa34143a692fd044e1ffc3fd8d03100233fc67893f0a5fb1ffc3fd8d03100233fc6788bdd0d1e1ddc00787fd1a0a322c116875b0d023e6a678c77700d2083c3fd87ff1a061ff4682880119fe1fc46788ccf0b3a146c34692c9184a0864645875b07720d9c3be938b126d4b2618186c9077a) (q (ReplayFast.packedGroup 6 0x181417f87ff1a721fc4339866919ba0a6c68f87590f921b1444e84e305a210cc7b0489d8d0e1152446c6c50ce619a4215842100c2018c162833189be1ddc168429b841e037c405889d0ffa1fec4008d3b077e1ffc69c8e31111a0a6c64c875b06ce0cc2446c59300120bfc40087fb0ffe34e4339842d08562f543578dd3036a0134759936701f90a6e71881030b26002410780df1016252444687fb1002088410c824d04b230e414d866f0cd215cc22993ab278d0a6e3fe87fb100234ec1df82ff0ce610b421580fd13f601ac1808db70536367c1339426a7571ff43fd88011a760efc30282ff0fe219cc33486610842106402e805b00be137c36286f70f8e1acc2f983af286138c610780df101622743fe87fb100234ec1df87ff1a724d5c64c833f0ffe1fec33786691c6215b42c583570ed9237e40087fb01ae01ac46f8c38a6af1d6c1b3833491bf002410c804c8b27037c40588530ffa1fec4008d3b0c0a080417f87ff1a7219cc216842b020227ec9898d1f26ae1d6c64c88df280a01ac61c82190b2633743e0811f2631164e17f87fb100219cc215842d020227ec3fe8d3b0c0a080406f880b10a64d5c3ff8d390eb6326446f940500da2c149898d1f0cde164c97848df90021fec9898d1f0ce610ac21682ff020227ec46f88530ffa34ec302866f0cd2109c08193ab02fe15cc5428431087a0b440368519282a12fa9abc8010ff6037c40593131a3e19cc215842d05fe04044fd894910a61ff469d83bf0c0a1fc433784270f8a1f243629357020605fc542810519324eac2c98487087a0b4403694158eee356c10c802d17e14eae3fd8801085a109c337810302fe2a140828c990ce610ac17f810113f633743e08e8b043201ac61c53578f061fec4008673085610b417f810113f61ff469d83bf0c0a08043348661280a07040368181160a138c21e8cdd2632158c2f88f8f0b9234ba98cc7fb100219cc215842d05fe04044fd866f084e05fc6b1802f15094c4e3fd88010ce610ac21682ff020227ec4a488f110a61ff469d83bf0c0a08043ff8d390fe219a43ac85990f921b1441094050ab201b421884e31609208640087fb0cde10b42138103020e2082745c7fb100219cc215842d05fe04044fd87fd1a760efc30282010cde109c0e28d5b020600bc410c17f1509164e67387fb100219cc215842d05fe04044fd8593087a0b4403688851b6d164e34087fb100219cc215842d05fe04044fd80df1016252442987fd1a760efc30287ff1a721fc433486a90b2601ac0368c39160a08642718c990d8a4e922c9c2012755037e3fe87fb100234ec1df820105fe1ffc69c86730cde19a4216842b10764c4c64c80df150a16841b6816d02d6009c08181070202347c4fd802d005e2fc466e8593041e086461c806b0ae60c04218843d05a2146498c4593884e09ce210834281bf19bc216842701be05eca0c8e8a81bf24dc17f87fb0ffe200469c87f10ce610b421594151a4e164c06f89fb020251040208bf106d61dea06fc7fb0ffe200469c94151a4e164c9898c99126e241c42f87fd1a76181410082ff0fe209cc9ab83fb06d62fc49c48821029205c45ce86250cb207bc06f80dd1ab54d5e49b87fb10024c4c64c87ff1a72505469385930fe24d5ca0c8778a6b30c7c66053578ff6200449b87ff1a72164c13989070cde10b4213842102fe20849ab800906854d5e21684270cde05fc06b804d00061fec3ff88011a72164c3fe8d3b0c0a080417f87f126ae2e7431286590a322c1423a9412a6af05249c44821885a109c337817f004e1fec3ff88011a72164c48388210ffa34ec30282010fe2011c01d8cdd0a3a19649ac80eb0c4a34bc0538b9d27f64d5a139c2ff10021fec337842d084e1024182830105f62fc461c8c77260e09cca1d817f0076000aa1dc7fb0ffe200469c87f1283205c43be868b26554c4e41d87fd0ff6200469d87ff1a721d6ca1d8a852626164c69394151d155106020804317a94c4e3fd88010ffe34e41b387fd1a761d6c3f89312a87f1fec40082d108a601b402189faa87b19cc3378487002a10f4098543b86ce08042d0810502d550e61018605020a501217fc2ff24ab1ffc3fd9254a86f20fc43ec92d10f94f8610193e0a86b24ec41e54338ce610b421580c301fd333e3fe87fb100234ec3ff8d390cde19a42138421199d22d645a840ea70b10b4029938485ff0bfc00188010ffa1fec216842b0832015c029805528660bb49ab8c77173a02b44fd807f00fa0b4437d87771e6e509c78742ff8ff6200417f8a850ffa34ec3ff8d390cde19a42138421001e00340088ccf8ae60d0c68f8ccf193150ce02988851bf950c6660942f8f1e34baa16c67f0d4d50ae340867aa853142c391542790021fec2158419014e0b341768c76a84b003c0015423863e3262a10c20302de03b4a0fc83d1276208aa0dcd1f024a32629ddc6810d4d0bfe17f93bb283650663fe87fb100234ec3ff8d390eb21d6c68f811f19314eeea0b82ff10021fec001805300aa4eec58c9419283550761698f129147255c451541b910a3c5c1a99388a8331fec400842d26ae2e743fe8d3b0ffe34e433786690eb21d6c68f8c990ada16240ac8353063e330444281831d31505e337842d084e0034002817e85ff10ac213842108320bfc98053bb8ffa1fec4008d3b0ffe) (ReplayFast.packedGroup 6 0x1fec4008661085a1064071861d0c4234445ce850103f5038e2dc80e100c606cc0d780e10302037c09a88010ff619bc21684270b9e05ec0718a85020a326418f9388902b0afc37b45cf8b72038403183a7030212243fe87fb100234ec1df860504020bfc33986690856108408181c110a2216440a881111fa25442e7853311e20b1461c800300260054271827a91e3038403187fd0ff6200469d83bf0c0a1ffc69c87f10cde19a436286b50f9212943ac84c70ad2347a071c0df026a0bfc40087fb0cde10b4213817b1b46038c542444b82f62a12070c0df026a0bfc40087fd0ff61984216841903ee2e740708d2f030a18846d6844b150a4e240718105193223c476186bf0f4923c63fe87fb100234ec3c7935881c71fec3ff88011a720db42d087fd1a760efc302820105fe1fc4339842d08560704429880b1076241c0b78659004e038c6a5444b8ff6200420c866101be04d421681f7173a0614337842711e1038606f81350ff62004337842d084e03842258a8511e305eca0c8ebe889703843fd88010832198406f8135085a07dc5ce87fd1a761ffc69c86690276349c478844b1a3e14ec2f886bf0f4d23c63fd88010ffe34e407087fd1a7622cc68f844b8eb23afa070c7fb1002106433080df026a10b40fb8b9d0842077c0c18cc111e2347c4a48a85020e112c3c183af00ca0384001494990021fec4788d1f0832198406f8135085a07dc5ce81831982077c337842708424b940bd80070206000c22580650f060eba478c7fb1002106433080df026a10b40fb8b9d03063304337842711662a140bd87fb1002106433080df026a10b40fb8b9d030633044598a8503b6506408e800300be38a2459c7fb1002106433080df026a10b40fb8b9d0ffa34ec3ff8d390fe219a42d0836d0276349c9c4853b0be21e0c2c9875b2845164e1df86050f8a4e843bc444b8ffa1fec4008d3b077e181410082ff0ffe34e43f88673085a10ac3ac85990f8a25244a6895110162034408883b120e23cc42c86590ab2501425a8b05092e3444289850f13f633740808c5b0086009c5f88a8506d605ba070c7fb1002106433080df026a10b40fb8b9d03be077433784270896164c68f88b302f60384542800b199d22ce3fd87ff100234e42cc80df026a1ff469d83bf0c0a080417f87f10ce610b4215842708421064081800702024c0498989fb150a202c1b6883b1166241c0b7840f01ca19622c9c7fb100210643308135085a07dc5ce866f0cd2164c08e8015150a04ec69388218a7615a22c9c7fb100210643308135085a07dc5ce866f0cd2109c0bd8a850276349c29d856c8897037c09a88010ff619bc334842d084e004c004801702f62a1409d8d2701c2347c224c53b0ad503863fd87ff100234e4216842701be04d4337817b150a0db4339842b05fe04044fd87fd1a760efc10087f1262620844058da31ac622cc070840e853720043fd8015001611042258cdd1a3e208498c427b884210ac15f88010ffa0b4437d87772705037e3fe87fb100234ec1df860504020bfc3ff8d390fe210ac213842101be202c429894904f6164c36293a50f921f1c64c87590686347c08181270382060414d8c39057e000c3c187fd0ff6200469d86690cc2019413b88f085371ff43fd88011a76181410080df1016214c213827b0fe21ffc69c89490b261b149d28c9908420efc3e48343020650143ac8d1f024e0a6c17f8673085a10ac146806b13f603f400193ab0892504a2c9c29b04f6037c405885305fe20043fd86730cd210ac213842108320b2427184df1872164c6458db1052636f403292b326263a2c68f843d19b9322e2c987fb10020bfc210842b04f60b2461c86690ce60a6c26f842d00d60a5c14c89fb1d9a040403292b28b271fec40082ff084210ac13d82c9187219a4339829b09be10b46eb938300d601944fd92b302010a6e13d82ff10021fec215842105a20a6c1648c390eee01c46eb429b85a209ec06f880b1292214c3fe87fb100234ec1df860504020bfc3ff8d390fe219cc216842b084e108436286fb274a1f2415f8c990eb20d0c68f8103024e50140368c8b13f509ee06f880b12921ff43fd88011a760efc30287ff1a721fc433786690b260a6c13d86c5274a1f2464c87591a3e0cfc23a857291e333042f9942e84f70a6c2c9800901be202c47887fd0ff6200469d860505fe1ffc69c86730cd210ac210827b09c6137c218843d0d0e347c3ac85990ab2041c542804725663a0c115427b8b26002416893c704f6164c168800905fe10ac213842108324cf46eb84ad0eee371c9fa82c484f7164c168800905fe20043fd87fd1a7610ac2108e31278e375c3d987770006379c162827b04ee1e9a9e3c2ff10021fec339842d08561084036807113f630e407e88c5058938c62c9829b01be202c718844300121fec40087ff1a72509ca1f8a850b424f1aa13c2ff1bc14f1e3fd88010fe20a6c22185930012009c10087ff1a7250fc542836d02da2104408893f0ef138c6168800912921ff43fd88011a760efc30282ff0ffe34e43f8842b0842347c3ac85990f921ddc16293c71c6250563438456a78f23c442986050402501425c85589c630bfc40087fb0856109c2108419020e2a14021800313f601940368dc7095a4cf214dc5930012037c40589490ffa1fec4008d3b077e)))) (q (q (ReplayFast.packedGroup 6 0x4e9a688c1031a0715cc6924cdd85ea31f2667c7fd0ff6345406f8c7d0e0e1ff43fd8d15100231f439180b11c493306487882699770c2428f80e8993307ec0f48ba099171fec3fe8a89085a19bc3348421267e075458d81071a4a15ac2c48003270a054a62dc7ff0ff61da261cca0117e34f5c5fb4bc98ffa1fec9c2805500a62e849ce8eb296333dbc2f78eb30b8e34d2582c51b0d1a16749ed411b8236000a57acd0319c10a6e40087fd05360b42568c0df0ffa1fec364806b1635227e005889e90b3243c42c4a8588ea013a4a4c6c30cf51f063e08b1315ea062455447c18f822dcc0c28cba91bf374c75981b51ca1232621e84e291671ff43fd86690cc217cc35987a685ff20043fe82d10df61ddc17f4853a59e1cd2408c4750099202e06f87ff0ff633143478bc88f83061c0c18b9688971fec2258ad08f570e3413645cf90021fec38e444b8ffa1fec63e8c71270e3132198c1871d850bfe3fd842b0842375c16280e181c2266403889c081c301b40378abe81bf108417f8669085a1fec40080df1632076407080070662075c3fe8d3b00064d54446936119823ea4697878f1f7e1acc3d540e186620bfc6f080e10ff62004339842b085a0bfc08089fb066219a421080df1632075c0ec8d9501b238a402d844b002a136c27186b50a02129c0cc80ce88971fec400842d05fe19a421080df1632068e9b381d681c31fec4008673085610b417f810113f60cc4334842101be2c640eb81d91b2a378406c8e2901c2016c5f8802d150a045400140e185fe1fec40083311bc203840d18cdc8663108417f8669085a1fec40080df163207643fe8d3b0ffe34e43ac875b2835068e3fd88010ce610ac21682ff020227ec334842101be2c640eb81d91b2a00bc06c8a851c5204549b340e18ff62004339842b085a0bfc08089fb01c2108433480df163207640eb87fd1a761ffc69c866f034632643ad8d951bc20364714805b0662000c00a8013090e0afc34e9362866319a417f8421085a1fec40080df1632075c02d81d90856038e95382c881c30b4417f88010ffa1fec61c86fb0eee4a5a06fc2ff0ffa1fec4008d3b0ffe34e4339842d0856109c210841901be04d40718101260227ec54280e105a201b46ad802f005a33745f88de10eb632640d1829b8df61ddc6eb41a3885610849958219260e1a74099d363059103863fd87ff100234e421584190842109c06f813501c64c04542836d0b4219cc21682ff020227ec07087fd1a760efc30281330eb21d6c68f8c9908964cec66e87c1005e356c2e7806b02064d3c61c41338ce60bfc070866909b60a6c26f86c50ff61ffc4008d3908561064210842701be04d40719301150a0db42d0842d020227ec0d987fd1a761fc46ca93a31bc20574017802d0d1601ac72c8cdd17e230e499d932b0265038e3fe87fb100234ec30283bf004e038c68f844b06622a143ff8d390b420db42e781051932040c3378669084e10842b9834300161a1c44f87fd0ff6200469d8605077e009c0718d1f08960cc454287ff1a7216841b685cf020619bc33481051932109c210857300160d0c10081a303860bfc339842d085610f446f938913f60c7c07e8cc10006013c02d805d0176086474f8c7704d230e20d1c7fb1002009c0718d1f06622a143fe8d3b0c0a0efc22587ff1a7216841b685cf020a326408180e101be04d417f87f10ce619bc334866110a621644058811119225442b68573086222cc582843d09be337436293890f8e0c7c3c18cc10f1e34bc2f9853b1a4e04ec5ce93d303464f3423648b38ffa1fec4008d3b0c0a0efc01380e31a3e112c1988a850ffe34e42d0836d0b9e040c3378669020a32642138421068615cc343800b0952227e23a8452901b3a9c2598dac8b9f080462d43318896038406f81350ffa1fec4008d3b077e181410082ff0ffe34e43f886730cde19a4216842b084e10840bd9419023e040c64c81c110aa21644068811113e25449ab87c9041e1b1416483308897038406f813505fe20043fd86730cde19a4330842d084e10640c081f7173a060c0c28cc11a5e17bc4598a8502f650642b18de11ec23df426d84af05a1038e07080df026a1ff43fd88011a760efc30287ff1a721fc433786690cc210b421384190eb21664071818103ee2e740c28d2f0be617bc3c185330f8a253440688f30aae040c083844a81c71fec3ff88011a7216643fe8d3b0eb2038406f8135077e181410082ff0fe219cc3378669085a109c6458a8502f6040c0e0885510b2203440888f312a215643e4843109b60b4425c8de081c3037c09a87fd0ff6200469d83bf0c0a1ffc69c866f085a109c07081810b9e009c0718d1f19162a144a4817a99171664100836d020e316e0b793ed038125262e780e111e3018c41dc0070005038e2e780e110021fec0718d2f0bce018c33786691cf215a22e7c8010ff603840c0883b0b9e347a41dc7fb0ffe200469c842b0832108421380df026a4c04542836d0b4219cc21682ff020227ec3fe8d3b077e181410087f10cde1d6408393130382202c42a883b126e20340b7877d11e600bc345855919ba10c424345cf81c2018c00187fb100210ac20c8421084e037c09a9301150a19cc21682ff020227ec07080e31a5e179c2f585cf19ba00bc6cc874b1b09173e3378669088a15a2071c0df026a) (q (ReplayFast.packedGroup 6 0x358e339842b085a03fc330841902a64f7c66ec1f9270a04ac0948061087a4cac17f4b858ff61ff4339842b085a024407f8a01040a1544081857b026a1ffc69e85a106da05ac41e893b10462104487892f02b600b45fb802f19c2004c00180df0a3e0c243f88661084e1064131868b08e61cd43998af50e0232ec17a8c7d199e0b5428680591b6d15ee0ad87fb0ffa19cc215842d012203fc50082050aa2004c081866f0cc2109c20c817d03f62a245d0802f005a33845fb857b08b2345466780af1bde04e464f8237067e0bb4001877384fa0c8a2bdc7fd0ff61ffc69e85a106da34a409d862502d620e44ab88f70af5056e04887fd0ff61ffc69e842d0cde109c3b9817d151216841b6815a8ee71dcc5c2847310512e16568858918b52b466bd8d950ffa1fec33786691b0a22062b485471a491dce3fe87fb0ffe34f406f842b084e36243478bf704c616445c2415b81be1fec3fe8673085610b404880ff1402147c18482050aa2004c08187ff1a7a10640ad816f28422104487892f0ee61a2c346868f19fe33845fb868715a21c043948d8d11020bcc645c6b719b922063808d5f0ff61ff4339842b085a03fc500866118fa333c169850d1aee1b0c948477381be1fec3fe8673085610b404880ff1402147c184855100261fc46c48735105211cc57a40918aa2040c10787fd0ff61ffc69e80df004e02446a58773008a010c5fb8a890d1e0dac64c82030b4250dc0b74773812211d46888d4b004e154400981030ffa1fec3ff8d3d01be1fc4215841914020814440868f17ee011c1268a890ee63c5c1b685a102de5084714884115ea243c4978c8b0e611dce3fd87fd01221ffc69e80df11021a3c5fb804715120934500820508ea34446a580270aa2004c08187f10ce6198421584190eea1dcc0b79421108220f4487893b125e208c0758af50e621c0417a8c7d199e0b54169850d1e1e3bdc3618cdd8d0a4a5257ac0690ffa1fec33986690d8a4b3c2718b1b125701b468248818ff61ff45008205012211d46888d4b004e1544081820f0ffe34f406f87f115ea1c04399892b126224b445e883f110232645fb804715120db49fb4c9986d6092a57ac09108fe38642a880130ffa1fec21686610856106457a824d04720124179817103f639f45d081db26fa3aca57acf971c321ff43fd842b08322bd47844091804e154400987fd0ff61ffc69e80df0fe210ac20c8ce10a361a342ce846b119e243c49788291c320244500804d061209343998f0919171c0457ac2d519b9024641487fd0ff633842a88013085a19cc21580fd17e22bd4343809097e32fc4230409180262274229807f01224a641174af581be1ff43fd87ff1a7a1a3433786691ea215a457a8d2497e320a406f87fd0ff61ffc69e8ce10d1a1544009858900062f2473e4af58ffa1fec2198e8b1a0920a640087ff2775154610787fd0ff61ffc69e80df085a19cc2158551140203fc07e80091052338434693dd1ac61a1c745845290531ff43fd87ff1a7a037c23a847f008a358c9f58bf68aa31ff43fd87ff1a7a037c216866f0cd2108457a80090aa2076458d882908ea11fc2b98d631a4a3e6c72c8de102161a3c0358c9b17ee086461f48298ffa1fec2108669085a2bd4004855103b22c6c01380df0a3e035c3ff8d3d0fe23384026868d0b3a096446f846b119e000c487888d125e4e9a2a8c02701be147c18482050ffa1fec3ff8d3d00d203b44148825117a24b448888d1107e1544670868d0b3a11aa2a8c0270ffa1fec3ff8d3d01be1fc4216866f0cd2198420c847508fe15cc692859917e2358c7148f9b1ec21a3c2a88bf70cb2011c5448c8b06da32640b64d638ffa1fec33786690ae634945f8854b1a0649b47a64bf19cb239142a3926d1c992bd63fe87fb085a19bc213817f15122bd40078bf11ac600b45fb930919ce221471c53098856109c92a826297e31ff43fd80691bd6338421684270cde05fc54480d70ffe34f406f866926322c6c0838d250ae611cc9898bf09bd71fec3fe842d084e19bc0bf8a890ffe34f406f802f26ae36546818d6295eb1fec3fe842d084e19bc0bf8a89041e037c334842103b237ac58d8107020a349464d85730d0e4c24035806d187e341410c843d17ee4e6457a530988621ff43fd87ff1a7a037c21384191ab64d5c0168ce117ee10f4984829a9bd7368c6b180d91bd54d66264805901394d5e2d0851f06120814346802f01da11b49a7c829117a234298cc42d0cd2108408193f2a627040c3fe87fb084e108458d8107020a349464d843d068608640524ad180d2037c28f87fd0ff61ffc69e8a890b420db410187f102de2104487892f0e624b3c58d8ad100da30fc6828219087a326c0978d250eba3962967c42d0cd210840eb888d00054ace2158427252f495412e4ee38ffa1fec2168669084e108408181d906862c6c0828c9a9d1701fc0014e83820e17fc9f04d11804e1ff43fd87ff1a7a037c21686730cde19a4215864f0c96147c28b8a011a0a03f402280430122023c0348bf7151230fc58d836b07764f840838d109c6339441a1832d1935352e06f87fd0ff60c1c1848bf7008a2802681c7fd0ff619bc33484310aa6340a69dc7fd0ff61ffc69e866f0cd2109c21083430ae634e664d875d1a4934be420890f127e1dea693cfa91dc60cb47294d1f8d8a) (ReplayFast.packedGroup 6 0x220416282bf10821a1424386f519c21ad4346888d9ede3d442578dd291031fec3fe8d05187e01bc14d48418d161fec3fe88151a0a19cc215842d0202280410280910062029c06f88010fe2108420c86c50df619f49d382bf0dea4dd44978ce70d6a243c177882718fa32eca0684af1e523c0c1678f76902b19cc215842d0202024401887fd100219bc33484210832136c271805f0d6a140406885cf05de117c243867d19ce2052048c76d01210bfe33986690856108416284df05fd20e600b8002900f005400141e988a2115434184de812310c401887fd0ff61ffc69e80df0fe210b43348661084207a4670851b0d1a16742348d491196233449d892d121223d404892770006374c02d805f1d66075c7b78b1b11be06f40da86590b8234d42f785330ac6155469240918016005c048477785c20a2a1b0cd25020e2c6a0f4c4750ff61ff43ff8d3d01be07a4347930917ed07a601884750122005c3fe87fb085a19cc334842b084e10840f48bf704c60d8419f9277000604046e9805b1402075c58d943d12550d866c480310ffa1fec216866f084e39440bf8a8902ba39f41a9800302a2031411e41e981221a1c00b80310ffa1fec3ff8d3d01be10b4339842b047e08b40f48a8927ae280493b810083d310b43378427067e05fa048c0310ffa1fec3ff8d3d01be10ac213842104ca2fdc3478edf06c20054001927700ba374c15f8f33052230fa018c7fd0ff61ffc69e80df0856109c048803103d21db470c868d0d1e33845fb847504c91db640087ff08e650b20f4d26d03d11546654843883d300c47048e290ffa1fec33786691102384a0adc2bf09b61bea018c7fb0ffe10b433784270062056c23f81e902fa15440a5876c8af7003499f4551812200c40ad847f08e6079c21684270ff61ff4339842b01fe28043348419174202b40578c7d1a2a154412d82f505da4e6427f867d09b234144038577801a4f0a2a8c7fd0ff62e840188673085610b40ad847f01fe28040578d1508b2109c33781e91ac605f20f4c7fb0ffa19cc215842d0062056c23f80ff140211cc0488427151207a4568802d17ee126e92a825a83d31ff43fd87ff1a7a2a242d0836d012200c40ad847f08e6079c08180df0ce610ac21680ff1402147c18482050d161fc433084190a6607a409a858926da05ac6948153107221040fc8957121e23dc49785770e66186c3808d350bce14320f4c7fb0ffa19cc215842d0062056c23f80ff1402198420c81fb174202bc68a845918b5079e3fe87fb085a19bc334842708420d0c0bf8d3b0ae6326c54481e71cb1056e04887fd0ff61ffc69e80df0856109c0ad83610d1e4a5c5fb41e7821234920adc03101221ff43fd87ff1a7a037c21686610856109c20c815b0d1e2fdc13280451402079c0fd8ba1015a02bc63e8d15249e4eca0f3c0df012210ac2138265007e11d43fd87fd008a28040818d4b1a22009c3ff8d3d008e2a242d0836d28422bd43f8820502de2104487892f0e621c0412e842d0cc210640018353047a0544179806103f1056e08180910ffa1fec21584271dbe056c54481e71b12099492a93e517ed056e3fe87fb0ffe34f42d0815a83cf00c404887fd0ff6200421686730cd219842158421083211d4003817103f639f45d081db1d66000c5e4806100c6223415f84db0df63e520adc1e7004e056a0f3c0910ffa1fec3ff8d3d01be10b4339842b084e03fc1328c3882b71ff43fd87ff1a7a0db46a487f11a5e05ba018c0910ffa1fec3ff8d3d01be338428d868d0b3a00c423588cd125a20fc0ad8d4906c2040c0f38a8906da05ba0f3c7fb0ffa079c64d809101be1ffc69e8ce10d1a00c40ad83611a92362428d859d08d6232c49d89090fe210b4330841902e2047c08b81fb1cfa349458d8ba103d217fc32c41e78062037c3fe87fb0ffe34f4670868d02b636240488361000e040c6a48f9b1dbe146c2ce846b119a24b441f88cf121e22e43f8842d0ce61984215841906ce0cac0b78a8902e2000c0fd8e7d17922e840f380fd081e0c2450043619f363b7c3fe87fb084e1084718415b81be1ff43fd8ce10a361ffc69e859d0d1a11ac467890f127e024440087f1084e1084353867f02b60d0c69d94031935056e3ff88010d4e19f433f87fd0ff6117c23080df19c2146c69e859d0d1a11ac467890f125e24fc2c380910ffa1fec3ff8d3d01be1fc4339866115a2001c3bd84090e6a1ccc00193150eee1c04682849b0a1900c63fe87fb19c202443ff8d3d01be200421686730cde19a42158427004e03fc50082050612036401780311bd62a245fb817d04ca118422f86a70b12052c0a686790cfe19f45d08c9f0ad20d841ee8d2502b6370c6f085471b99056e06f87fd0ff61ffc69e868d0a36024433986690cc2108420c800d267e000c98a805900ae30fc28685ef0e021e9496883af0762331a048c7fd0ff61ffc69e80df085a19cc334866108561544009809101fe28040ad80030af63384414868d1c3203646e98bf1267e016458c8f848af7056c2bd8b85003e37f25c2c01b02b515ee5c287fb0af61ffc66e84591b0a1db60a4876c9b0b15ec6b1c35d02b133762bd8ccf8b22118a5c2c7fd0ff61544009857b0006056c339842b085a024407f8a010cc21064544802f005a33845fb8b85049e33fc6b18459199e08dc0a8939119b9))) (q (ReplayFast.packedGroup 6 0x3376170823c99471d343aa8c9497871e4c65186911785334e1d687fd0ff61e9a656ccad19ea1ff43fd8cdc99a31d1c7c74c63800a4cfa5dbc7fd0ff62eda630c42d0ce610ac07f800501f92f9e1d687a697cb4a641a14bcd90022f345f286930d1e33425f2c8010ffe34343488cd297c320043ff8bb118c61a3c6304bd19a263e7a0ecc7ff03b12f3640087ff17992ede2f587a4975f1ffc5e841d983b22f845db868d175d2f465f28be70d1a2f42694c8010ffa31843648c649a4b349416682d51e713496a0e8ef696331ff43fd8b189a3f02241644beb8ffe1fec06f8d330d1e2faa68ac8010ffa037c69687891969344e3a58f849a231d645f14d0b8e8e3ea2684c78717e933fe7c887491f7d337e36382d0963719a433085f310021ff47d18f77163630e44fd4cd98b96125208ad417085a19a4210811497cb20043ff8cd91a561a4c5f241d990021ffc0ec4cbd9a26318c3828d0c99472f5440087ff17ea1e245e18cbd0d26328a5fac8010ffe1ff467f4bd58ffe1fec06f8bd517ea1a4466f4c51800e0d0a627c74b24a52f86347869118a107666398bb50d26313a08ac11503b12f7e3c48787255d2f365ef8be10d1a2f325fac7ff0ff62f545fa4d0583e2035246dc8db120622243c9826e923b251448e4d0389ca125267fcd3717de1a4c66d4cf58f2a1e3c0184ce1801e08aa3c9c7930f1a00c266eccad1a161e246844caf99ea34c2656c7fd0ff632ac65787871959331e3c28cb8994f1ff41688ca70f0e3292654c4ad1d4531363fd803118e21e3c6264c9f8e8e3df25fdcbfd0e062fea64dc70318d931f63fd8c290ce6122433484df100230646138bfb0e0a30e263bc4b3052e2e12624cddb052e3e8a61fc24d045530e66ed84b31f452fde607878918652fc66f384b31f5d2f261c185b9170b4af4136433186622b3e384870701bd0cc6400844b0e063124567879506612c6e75d85cb1f71270e4e189e1016e269a58cc3a90f4d2bd605780b116912b467a28a898e8e3cfa4fdccf719e61b2460e49f185a220043fe8ce30e0630643648ce4938b4e1440087fd18c22e2468780ad13e201fc03e8ce30d9a309a49cc201020e0da40b7492b805e0c0403594208247048c1e78826860f1fe418386910e6923de33886650796076247ac31501f91c36386849124fa248246fc175025d23361e987d2911b001400381d2910314a430486768e671fe439948418a5e03f241ec6110fa1209e10481d8904b09c49a04815862a0b120a6c3bf0f8d046e0a6837302350d86341845285371a0c22b427b8cb250040f741a18342000a0f3c1e7138a0bf44fd41e786120bec63b41a380264d0a0bec201077601ac0e2414b8fea17f43af87c8823b0db42d0865927fa05aa08dc5a902f502460798255009900c621084270cd219bc21687fb0ffa00c404881a300ba046c0a5857303ce047469281d91636042c64d93c50685052e018811b034604ce02e883a823b00c408d81a300ba024472c8003001234ea08dc0910ffa1fec3ff8d3d085a19cc3378669085610840f3810114020814099813502362a241b685a104f624ec41e816b020615cc0ec8360823719cc33780910296121c34580310ff61ff4215842d03ce040450081a300ba1ffc69e80df0fe219a4213817f0236326c0018367022a047458d8d250b321d746f0877d00da24e4682893b09c624a468f414b806204cc3fd87fd0ce610ac21681e70202068c02e87ff1a7a037c400866f084e3384346817d151205fc08d8c9b0006004c08e8d250eba3e6c02e86af04b60b84230814b019905f63fe87fb0ffe34f42ce8133026a19cc215842d03ce0404500820506da09ec017893b107a05b2099c7fb0ffa19cc215842d03ce0404500820501221ffc69e87f10cde109c0be8a8906da168467f868b04f624ec49c883d0efa04cc670802f1af605bc0818d0282671fec3fe842d084e19bc0be8a8904f624ec41e86730856079c0808a01012233fc3ff8d3d0b420db4102880102662fdc354802d0d023b8c0b741338ff61ff4339842b085a079c0808a010122109c337817d151233fc01887ff1a7a1fc42d0836d0d1609ec49d89390efa068c02e869d02660a6c00141338ce610ac216810100ba19a433084270842106412d82e1019a03440fb8501074e136c099828285371ff43fd87ff1a7a087c9468d3884f71fec3fe8673085610b40f381011402024467f868b01be147c18482050062029c3f88669104624a40758cbb274e00b43628bf709c63414440928f04362bd20d1c1a303cf079c931803083cf0244002800f001a079a0d1c0910ffa1fec2158421102a068c0048007057e34ec61f8eef1bc20a4479f41a38cd219cc04881a309b6502c01841a3806220543fe87fb085a19a421584211a0a20941628c3f053609ec038800903462c6a412c0df0ff61ff46828517102a1ffc69e88010856108420c86c50df60afc34286f526ea1ad44128a01104e011412c824d19c20bbc346925718f9209e04887fd0ff61ffc69e80df10022fdc354868f1119209640a80270062029c3fe87fb0ffe34f406f87f1085a19a42108205061203ac4138825121e24b4497883f274e1a343478ce117ee011c9838a8919360db42d0816f020604140ec8b1a902b02443fe87fb0ffe34f406f8801085a19cc337842b0842040450088151a0a) (q (ReplayFast.packedGroup 6 0x4a24109545f85a60b3c6fe4bfb90021fec5fd4c5f849a08e2622c7fd18ca1fec633842108321e243c38c4518be0ebca2ec1a70005516e92f826e98f72b3c40087ff0ff631cc3818c7aa8b31a1437a47918e0631523c5c78b0f2200c20adc8010ffa19cc334842b0842056a613c243047e300611c8f1297f7309c5fd8c00984f2b3c40087fb184e1c1461454578d6a016426784a2979b07645678bcca8a71a1433d4d718472515ca298d70a8af3b2476f8ee91d9a0b3c0ec4d71a8ae36241218d70a8af09041228f08a8ab20043fd86b10e3d514e002804ca8a31ad4251544f8cfa4e623ecc3090a3e0efc302820112a224bc3e387c90e621cd43ba87d9081d03fe18780fd18c603faa26c00101fa03ec18c804ea897074c0eb83cb025d512630983c503ad511e30385f2a88b005c2295443879e0b12a20c3110e8150fe00884549c13381c7048676a87b007c7f9c0251fe550ee2f48540a86f0c3c0805431803e407aa17c81d11b950b683980532171509e9cf9332a847124ca0ec5450b721502a0dc33f064550662a2853ea82717a42a1540f83ee0352a06c3c9061610ba757c7af0f4e182c9d94dcd9b9a372c2174eab9d5e3aac21754058a8e440aa01c33b0749500618b8740a58f4b1c2e853fd8f7e17e445d53f78a4a117a9f9c24f04714c5e98b87e0a58b119c96253eb836601e29f2c55324c14f7e340825908fe1aaa9aed35d11b94f764048922a64b121499253cd8b124db4230852327994f6e00280fca7a70b2c13753cd88c2150c23d85dc814b029400080a0a78f150429f857d0bb94f1627c9340a7771ebc3d283c70fa94ece1e687d488ef13e423b845ea75721ac92f826ca74f19fc23984528ac315842a04f2988ca3ca22eec5d50bba19da9d2d1db059a431a9d1c0f101354e760e481a8a723206c03c53878a4a1d029c0c7290d29072e0d58209039619da987c485261d4df621b807726eb2074463536388c611849b0c4e508ca4d7e9408490a6bb20241355359801611d422a534386da22ea9a0c46f08bd4cee239845ea6570904109532985a609aa992c00b261d4c7e432840ea63311cc2305313a53e09aa984c67f0cf54c1e0b88007009d49ce9398490a5eb16e424952e1849a08a21d2c39906450e761ce83a5085d4b5630c83d3104d4b3e3f5871c926f24dc9cf87c4a58b12b421b52bd85264af2794cf2908bd4af61228212a57309b410b8a8587062a1294bc2eb04714a4611e823b059608fc948529589ca117a948c80504d54a3e461890b0da9495e135823f059608e2396c05525090a3e396828f0da5494e486895ea4a31a1c00b84569f470a5c25986d49e5313942484ef787560c8a741c4750095340e259849097bb003c99f4b058e4a16e46814a85864e0c8a4abc73112974fa448343318b720cc24a2c201264924ae28e892a8b271fd42c9411d8406047249dc7f517b924e63fa93a292671fdc582492d8b363a0a48fc20125a9245e2cd893891bf001c46f491380162a12408c00b102105363fa814c92231fdc9d2490f8ff2503a481c201280923ae3ff935c917b0ddc97a477d8fee1df23bdc7f70ef5070e10081c2838308040e041bf840206fa0e2c20103891f7e3f987de8fc31fcc3f047db8fe61f6a3eec7f30fb9039e10280e68ef31fdc3bc47c38fea1f0a076c20501d903a610280e88e5f1fe439747358ff21cd20b7c20302dd05ae101816a82d3080c0b4416d840605b23e2c7f50f891f263fa87c88f8f1fd43e347318ff21cc2456c8bd1159225645e889490b722f442d48cf921e23aa457c90f119d21964878864909f22bc4274835915e20d240ec8af10392136481884c9067240c419481b9206206a474c92d11d1238649688e0913324b444c4891925a224247cc93b11f123ce49d88f2919724ec46548ff929623fa453c94b114d23f64ab88fc9063247c418490b9266245a40cc933103124264a289128cb3244432c490792161962482c9090cb122e64838658916f241432c440f9172103a446c8b7081d07ae0ff81ea83db07fc0f640eb840a03aa0f7c1ff03dd0c1e28d83068247082444640938126048a41ec7fd107923363fe88cc91eb083447a4841841a2102771c01126b1227600b889c904b0f0c412414b8772052a048c009012132ee1028cba9d471fe49d34e39801e4e02718c20926c1387e103935e9c1f14a499d4deb801e4b126e1cacf25710406106810081f7083407d40ff841a03fa0eac20903a903f610680fc83a708240e941d1841207420ebc20903ad07ee10381fa83ef081c0fb474390021d0a3a0c8010e811cfe400873e8e7b200439e4db78ff249420bfc20b02fd05e6105817882f7082c0bd47d58ffa1f523c0c7ff0f0107d610381f483f3081c0fc47ef8ff61fba3e9c7fd0fa51f463fe87d08f9f1ff43e74d1380ae344a08dc20b023536361e7931e9b0b0194970487b927621ea6b1c7b10f5922ee2078659265222ea458c40f072222944584d4b9162103a6a4c40f117a22ea69ec1f1019d34ee28584629a73014c077809e9a0b07c49bb42f780b63412178c2f1082a0bda69ac6690ce613647078e1f1c1212b44f8489792ae225a699c7fd0ff61e923bbc05d0eed34be0308d2b874e0a2a58cc6c11631344e35b82af051110b621686610856109c20c82e119ba0a1c0018353043a07dc13280370199) (ReplayFast.packedGroup 6 0xe249368c8b0d16076440087ff0ffa1fec339866f0cd209c413e86fb0dee1a0c3b584db0ad2493c5e68c59277231a66358f6118b731a47a6854b1c89316640087ff19ae2f3c3478cd4989f49b433486610bda334c2f74c4d89ca4aba625c2ef046e1daa622d25505dd310e33486610a7617b261bd25517a1309e286845e97d739b41a992aa97d31e9c3d283ab0bdd2f86358867a978f4d74248480b978e202a5e8c1d910021fec215841905de0bb4358850b0e39202e4058cf517d52f3635b838903b220043fe86730cde19a413e82710df61bdc21f848727a2136a5d6c8010ffa2eb43478c36978f20043ff87fd179a33d43c38cbf19861a3c5e34bcd8ffa34545e6868f17d21e245e04bcd8ffe1ff46988789196d2ee640087fd0d0a4f525dac38910021ff4339866909b651640ad4a898d0620043fe842b08421beca22836100220afa459c6b70cf510b640087fb0856106417782ed0a0a1c721c4c6b5071210b2414d397086d20863a5926d1f1d07660ec842da4aa221478b41d983b21ad41c4c7fd0ff61d243a38baf0f4a17944428331a4aa3c1a0f3c66f0cd220820ecd45510021ff433986690cc2079c35b8c8b0cf619f4341838909b61bec14681d91bb63ddc7ad8ee91f2e3ecc2578829042621bc9c984370876119423385531b223954003845f118a14320ecc8010ffa079c35b867b0d0619cc334838909b61bec33e8c8b28aa1fec330842103b210b4030827700ba075c3d388b30a1a0cc465689f6885b109c215823904ca34ac11c867b0ce61984544842d0a192a269c6845e87131adc1578057050d07660ec81e719161adc33d867d0d06515433986610712143463d8dc3110a1d3478b438998b6017421586730cc210641c48101019a2a242c881f695130174695438987120174215842704ba000c003888515112ec63a48f84951319bc33485730856109c21084191dfa3c2478b92ed0aa6346a1c4c05d0ce619bc2438459127603420ecc1e70d6e19ec341867d19165154339842b0712017414386f1055e076427280d108be040449dc03900050766215842704ba1ffc3fe81d91ede3d447cd8dd3095e31643a68c5683b31ffc3fd81d917c222fe22c8768871310ac213825d0ce6198428683891dae37e476f84ed17c10e2645f8c7b0ffa24ec5f0838918c924ee49d82431e0613b46fe493b9ede13b470c48bf90021fec5dc8bb50e062ec20f3d4550ce619bc33486610856109ca3788bf15122f449368c2704b6513c243856903ce143464d8bcd18ba39347a841e7951251bc3fd87fd03ce1acc3d387a50cd2198493685ef034a056c02a80cd12764cfa613c7fb0ffa079c35987a50cd2198493685ef28de2a24631815a97a31fec3fe81e70d661e94a378a8902b619a4330842b084e08e433d867d04ca001499f926e83cf079c4fb4baf8e9249b47c84a8983ce1a1433d89ff8d6627de9368cfe917f079ca3794550ffa1fec7bb8f391f723d6c35987a70f4a0e0c2dc88bf28a63ba245fd455105222fc14689cb900a09b245fc8010ffa1bec25488bf1f6520a6a2a823f184e51920f3c1e728aa4da20f3c9cb1052079c92a8c9a83cf079c330878310021ff433489ff0e0631d43c389f718d927fe33994550cc2272c414850d08be1e0ca378c4528ce4e241aa8c4e93ef49b42f649cb83ce1e0c40087fd084210641d788b3139633d43c38cbf0e0a312a4e5c7fd1a2a1c146378c4690531e0ca3788010ffe1ff43fd86730cd2016c001893b01a249b49c4876906aa11644e584db02b61bec414821b17a251a40ec8cbd1e2d272e33487830cc217b4a37893b03ce51542158427001e001412d944f17a235c40ec8baf0e0a342249dc673085624ec0ad8009020124ee40087fd1899079e93681e68a2f19cc21580fd18c24cfa0f3c7830832108454483af27120c7c33486610bda00c406f946f0d8a20043ff87fb0cde310c053805b000631c4230946700d215ec9b7856b0d16145c045809503ce51c439a8ea30c9e27dc4e589ff1332042c1b3893aa8e324bc4938cc1273e32ec4fb814b1395145e034803101be1b1440087fd0ff61bec16880890c02145c0f38735125e33044718cbb097e31ac4fb546790021ff4339866f0cd2136c0ad94670df531c602d80030856109c1aa8c7108b251cc007800504b6513ca385473a8de20043fe86730cd2136c0ad86fb1052086ca38cbd517a131c602d80030ce610ac22f9463189e319e01c8100988700c4a3794550ff619cc33486610a1a31ec22f83551936313c6388c4318ce136c3ad82d109163df29ccd39f1171313e215842700aa000c9b7800f000a19f412d939895132a241924c4d8112022c37d4a89951251543c186690cc249b41aa85ed189e3132637c70518dd49ae9358888997b0b3c79f4c7b98f620043ff87fb197951be341867b0d6651b693694691f7e1d2c7c7546b8e8e3e7aa34c7470e923e42a2fc70318e94f2633986690856109c44e93c903d14ad603083ad051531be3c48c6e9a3720043ff8bd50e0a346c5f1869319a939367c285471f3531ae6348f8f0a923962634c5470aa6393262ec8010ff631ac634870318b9326e21584270842106495a945f25d5112e79f82d31c510cc64008acf0662326c225546784360024a278486a8cb513c7cb54638cc2106406880d300b6053c0fb54618522))))) (q (q (q (ReplayFast.packedGroup 6 0x3252684cf7d1e9220043fe866f0cd249b47b585690a8e347267fc8010ffe49e46654cc98d0233145d8868701aa20043fe86690cc21ca466484ad19fe49b46708f4d1eca17b42e28d2c99ff12b43438f6101aa1ecc0ec8ce18cf2035493688d899931ca406f867301aa19a4979868710021ffc3fd87f1199633ec5eb836b0d26332466a8d4d19ae33ac2cc85fd0ef21da449f845919c6189c273890c99af19bc33486fe99ab20043ff927899a720043ff8cfb0eb233aa665c8010ffe1ff467e8bdb0d1e3402608cc731821331692a88851e2531963ad8866976f00c440087fd28be319206ad26d01aa2edc6684cc392161b4a5dbc74b01a910b606f86c7006103564fb86790cc210644428bb725fa07dc58c9255085a399c0108dfd0a02017c06a4bb78cf22eda654cd0b1f5d327e5b48b59027e28aa5b9c78716e531f60328288987b003c0068342923b019414548d5875e0c92225c67309521984286849111aa247463e8729265e30f42254c7d8ce619a40ad84d90856106417986610a1a31f469482d3193d31f6339866902b61364254842b08320bcc330850d08422fec1608c7d178e327e3b68f3298fb34941698ce71e6527c60ad86730cd210ac21082c509be31f469489f11bb60b4c6de49f189660a5c4f88f38989310ac210815b058a13b479c8c49136e02c45fc4c8ba4da3e2a640c74d184130f640087ff187a34325e5c15b10021ffc3fe842b084233246668ccb18e61d6c3478c1117963202639c8010ffa33243648ccc97971bdc5e54be98d9a09aa46cc7fd0ff619a43308be8812f025c4fb92d711b12fce1548ce091b349b494e88d9179a49b497c92550e5220043ff842b08320bbc6398c8b059e2fca645cf070e923c5a636c8851e1d236692a88d9012e27dc2dc87fd0ff61ea4636926d0756221474c85c71e0d31b64428f0298ab12a444f81d8989f056c2158427084210647d78ef105263d12621d38318863b3414b8db298870a4c14c8dbc987f19a4210805300b6075a61ec8010ffa4a0a61bc009187d236646c8c27a4da49625f9d2a31e5d236604b88d913ee1ffc3fd87690b2210ac213842108324be47369255004a4baa46cc68d179a025c232815b10021ff4339866911b22ed426c89f724aa19ec35c88ef0e9a2f563a78d1c91df10ac133841905de20047b08f171f6612b41678c5491b31fec3ff87690aea49b43468bcd08ca19bc334854517aa15a400a84530952124c46988d9122a23bc367874d0a723e3a5ead26d0cde19a42b64bcd82b62f0e93692a51f1107667c184ad1ec9025e04b80df0f0a07625dac15b0ce619a422a844f0022137a3c9cca91d4d076604b878310021ff4334866124da17b43c58d2c812f056c34681d9176a342c34686c90d8e1e0c0ad87ff0ff610ac21084190f261e146628c3d05a20ebc1628097267d2ed63ff87fb17721b243c987850cf6331413c8c3c83b3327c3468465176a07645dcc15b1a1507663ff87fd0f061a2c0ad87fb0ce619a45dc8d0109b207643c58d3118861da25dcc4a9095a2a241c4845295131d1c7b046f784320b021c4c42b084e4f2a0ecd43f2791056e40087fd0ce619a40ec8389179a1194636815b1ede30dc35b8a891f062ee437a86f7055e09c426d8c2717852ee60ad838915123e0c6368f6f179a1ffc3fe87fb0cde19a43418f491efa49b47b585690a8e2ee45ea868d1a421e1c6914bd590021ff406f87871a392ee60ad83890d063d247be926d1ed6151c334866f0ad22a2433085ed18da3dbc5e688010ffe34643468d16951330dc35b8389189e34ca0adc15b186d086e4428efc82b72f3410d8c8b18da10ac213815b05c62ee241cc7fd0ff6334a0adccc309ca2f3423281d90596056c3418bd5151212a426a867b0d6620e45688bc709222374404826f0f263bcc1488de69073056c0ec8cc30ce60e24330850d019220e25f3d2ad09212f560ad8bd18d0622ca0adc15b191619cc66183890cc214340ec82e118da086c5e6842b084e2ee612e8bb508ca2f543c28b1913ed0aee3fe87fb0f0a2f9c4fb421b98da2ec20adc1d9198619cc1c486610a1a032400181d905762f4466186730712198428680cb0436056ca0b89ff86a6054215dc1d9179a330c33983890cc214340648c6d0856109c001821b02b6001413282bb17e62ee466184e5179a076416587fd0ff627fc6cc86b319a71e943d385b907064aba4ffc467003a39ca15dcd89003a39f210dccc309ca31b40048e39043627fc5f98f3305763d425f9ccc309ca2f3423281d905962f545da8bdf17733c8c2338d76976b11943ff87fd17ea1a443468bf293ff27fc5dc8bb499872f3465fc46508bd31b65e6846510021ffc33e86a6979b2f343b68c6c997b0cb410a4c7185224d925e6cbcd18e22ec65d88f9a85770e247b781d905960a3415d826b1ba62224257927d092132b621b9271110531d667c8ecc98e31ffc400867d0d5207646388bd1046e4e2a638c38910021ff433986690d6e31b433e8c710ded31b65e68c6d1f3531c637a8c6f855e136a636cbcd176349b45d84bcd871207643ff87fb0d1630dc35b8c8b189e34cc5e68c6d0ed6493c4058bae984f322c1c481d90ce61984215842704ba099417182e108ea309a636cc37179a1adc1c48c4f1a66322c34581d90ffe1fec7df876b249e202a5e6cc370d6e) (ReplayFast.packedGroup 6 0x2f7c79b44698cf220043fd81e70e3e0b2c38e84e502b63ebc7a28de7052e2f1a15dc22301aa056c339866909be1a1c1b58ccb05a219e415d42ff8d0251aa111c68706d61a0406a815b0ce619a426f81e70ffa087417f8f951f36374c7cf87b30446308c17182971e650bfe110821d0d0e1a0406a815b0ce619a426f81e70cde0bfc11182e3049a121c3a3846886d710ac213842108322084259836b267911a60ad8bf11f5e14545e5868d0ea10dae25688208447088c9b3842b043a19e440087fb03ce1c7c20c846905d90bfe343867910021fec0f3871d09ca056c7d48f61095a12444699271258a36541268f170a16008c71441e78cf2079c395821d05fe0dac234c061074e0a221b5c6ff06d611a40f3872b044619bc34e86730d0e121c022821d05fe167406a815b1636123424d8dc6891b056c06a86ff06d611a40f3872b043a088c337869d0ce61a1c243804505fe167458d86690cc217cc12682211002123445f84e917721e2c7b08729095a33ca45fc15b0ffa3e547cd8f511d661ecc25685cb19ed20860ad8f57095e375a246c15b1f7e2fc47d7848d1f3d1bfe58c82ff86d61fec3ff88bf0e56079c337836b0d3a19cc3438487049a10ac20c82ef008a088423182ff28c60c8217fc0d50cf249b446c936b0dfe056c1b581e70cde1a74339872b0d0e121c02280d504462084110824d08320c8c9aa82ff0cf249b446c842b05de326ca348c2b176d20860f3872b0dfe088c06a806700051bfe39581e70cde0dac34e86730d0e121c02380450442088c10e84690cd21084052935103aa1bfc097472b86d6079c34e92b28b3b015c04f449b82b603547b986870d0208847a48f7d1ede12e4246c7290a29111e33986610856106428682f317f5110e0028d3886d7035461381e7047e03540ad86730cd2123433f868109b22f34221836b084210ac0ad82c10ffe1ff47d98ee91eb63ce4256829318462ea4610436b891a1a042218bcd03ce08fc22384ad08be139424d8eef06d6084c248927d10dd126e2568681084210ac0ad82c10ce60354334867f09b223bc33980d50cc21434334815b0cfe13641688681084210ac16081e70ffe1fec20c8c4300a62ebc38286c918964ada223c4470919110e5e6848d0d0219fc06a81e7047e19e433986610856109c22f850d014e017424d828705c2030c12d8027198a110c2ce8b1910423efa2cec67301aa19a40ad867f09b212b4340868b0ffa2ebc39587510b3a2214764459d9752308c66689e90532167465d934f08d5126e246868103ce10ac213849b02b61084215937a975f19cc06a866902b619fc26c868110021ff421384210a2a33f45f28cd297531d6c3ac8a7a91df1ffc3fe8c81184512362468bb08ea31ffc3fe8d010d92308228ac8010ffe1ff467e8cfb0eb6321a246c1e7091a088433980d50cd24bcc343815b10021ff4662925509d23ea47b0872911de12b406f8f3f19fa1e1458c8fbe89d3056c274872918d913a640087ff0ffa2ea464b87511a6d123695981e686d7056c7d482931e7d079e5e6836b03ce33143948c95176212b4223c67f08873d843a38bae83cf111c0f387ff0ffa1fec2218469117e3392234c0d502b619cc334843f09b1110e40087ff0d5e33145e6844306d7111c0f38bcd01aa20043ff87fd0ff619cc3308d371a1e2fbc286836b014e1da422c86af19b62fd42ce8f6f0ef624f49ec8469091a33f2234c515095a11a2246c0d502b619cc33484df09b210fc034867f17ea13a2223c1e7179a2f0c66280d502b620043ff86730cd2111c26c8c950d121abc24688010ffe1fec33786690ed249b422c85691a1a338c68384ad0eb23d82246c465091930ae3c28fbe891b1b24363867301aa19a40ad84d905a21c145e3878513ee19e43fe87fb0f4a16e424688d324e22c6421b8f22888f0354613844701be079c5e68bc30cf21ff43fd8c2b1dde1e147df87a50f4e16e41c18b191e7e0a4c935826c98572f343d98baf99c22eba5d4c8010ffe328a223c67f179a3314221c7291761079e5e68cc509ca079c6158443199210fc22f44439856079c33f8c9509ca2f345e18c5d08be10fc223844308ea2ea493b8cd51f36374c2598cd299ab056c4008003262a49dc02e8be3188612cc60f4ba982b620045eb86cd262a2ea262ecc2b03ce19fc6628c9509da13945e188010ffe37e470c8e2908be110c23a8cdf1abd30ae0f3867f198a32542768acf09ca2f345e188010ffa10ac20c8031176e1c0c5f7845f087e111c23a8cfd096613a40018be300ae014c1794be39b6609146ad44e99c32139e93b8dd283cf056c5e186890ce60354334815b09b232545e68bc3198a20043ff868b0d5e11fc0f38cc90ce60354334815b09b213b427384e9159e13942158427084210645f193111dde12b466a4be38ce60354334815b09b2200466b8c2b17ae2f8c25693f09857056c40086730cde19a4330842b084233c46758c5d095a1b347048d7b1856090416082e11df933c640087ff0fe217f49f884ad19f6334c1b585991a9a33c25ead3271209079e27288010ffe1ff401887031a6e33f423184ad09163d8469681e717a9337e1228d1117d933263818cde992b03546134c4d859631325e1c15b178619cc06a866925e61a043438cc510021ffc6648f7d1ede1ca467f8d090d9a1d343aa8c35044e)) (q (ReplayFast.packedGroup 6 0x46408f8821077e18140e2885912a21f143ad93ad181120869d68abe901718140e2478b8042202c3c58820904b070c65d880f10ad2086339866902b62f3416884df10420214339866902b62f3416884d9250a137a410c6730cd2056c5e682d109b2137c008806901be00c436487fb157e0efc30281c310ae203c65d8e8b1381202e339866902b62f3416884d90862137c03480df00621b243fd80830132023c59e8a55138204ec9ab8c2f182e116421e8c29019e30b405787591c511e2e339866902b62f3416884d909be00449d781810cd200c42e78c270ff619843a6926d0bde1e2c2e38b1314fe0db42d085928f1719cc334815b179a0b4426c876d01be173c0518f911f0a4b5c3948f8a85a310b4168448d90021ff42468c1d18661b1c618448d851a20043fe925b09191e1627288d709211dd6051854527de37842a58da28d3b056c7c484ad1e99173e936874b19a1139e0ad8f95184e12b425984e71ea115de35c85ce88d3028c96b42bb80b634f2139c8010ff650a2111c6c1256908860ad86730cd2025426f41e79972060c58840d58cd210840eb857703a9028e64a82230146003c11040a38cf220043fd81e70e3e028c173822118c2088c00680d5057609cc19142bb8cd2108413883a703aa0292139c4270446088400682728443088c9e180a281ab028c33980d50cd2056c26c844d2786088a051c67910021fec0f3871f05961c7427280d50ce619a40518839044212a497984688443028c33c87fb1002079c38e84e50e3e0b2c41c8221057611a65e3849111b6313a15dc221014619e43fd880103ce1c74272871f059620e411180d50856109c210841908d23bc462781d904d60044396888911063efc15d8ec324fa4a2424a93650b8e39749658f9088d31fec33c880103ce1c74272871f0596028c14782210446056c3fe866f0cd2109c21084690cfe1a747ab8fa91d6e15ec69385731ca60d0c2a98c9117be324a34ec7fb0cf220040f3871d09ca1c7c16580a3051e1084215815b0582088c06a87fd084e12b421687931da63d845ef857b052639141a1832d180d11a63fd86791002079c38e84e50e3e0b2c051828f02b6088411186890e5a1d1c75f428f8b960e349574221814619e43fd880103ce1c74272871f059620e411180d502b61a1c340800f05760a3c0ec846904424abc2e5933f1d6d08860ad86811f2a0e0c4058221064511a606a86790ff620040f3871d09ca1c7c16580a3107207642568a8883b3056c0ec8fae851f19e43fd880103ce1c74272871f059620e4380815b0ffe1fc45e3849105a20a3446988dd122a202413783b107b611a47d78d511f3e3efc147848d0c3e1f844b08d490eea126e3a88cfa88d30e0c67a8468857703543348661267e17ca051c2230146003c24d40a384460aec3968f230ce60354334815b09b2028c79b867910021fec0f3871f0e3a19bc24d8005282e50cc6bb87850f161b2453b89e7005e00b4639869d17ad1e2e3fd86791002079c38e871f286619cc06a866902b613643fe866f14f227a4017802d18e62f6c34ec69d090d1e166bb84210856056c16089b7149a00bc0168c748e573c8c21384210856106471e815b1e6e20043fe866f0cd23cbc2b5854918361bfe67784e98d9233aa24dc223267e0aee15d8ad088d31ff41688cf70f12329a051c15b1e6e088c06a88010ffa19a4330842b0842106425484ad085a3c8c343801105823cfc0518f450f661cb42f983af1d3e172c69686cb17ed0bfe2b68450814719e43fe87fb0f4a1e9c15d8055033e028a111c6790ff620040f3871d09ca1c7c165822310721ff43d383ab05771fec3fe86790f4a079c06a86690cc210ac2138421083222142f78b1925d650240fc8e0300422faa111c15b19520aec334866101aa088c2f9815b0ce6137c17f89f70f16123217fc2ff0d021a1c334866101aa088c2f9815b0ce6137c33c88010ff6079c38f821d104a27dc40588be85ff0aec334866101aa088c2f9842103ae056c33984df0cf220043fd81e70e3e10ac213841905920bfc246849b1de23b0c6f3846905320b9c55b81f9030a2cb224dc15b084210ac16482d10ffa172c3c38e9518460a646d6448d90021ff44fd42ff82b6108421582c9057619a433080d5044617cc0eb867309be19e440087fb03ce1c7c6eb8eb71f5e172c60e8aff188601ac17380fd13c90aee0ad82ba8447056c11182bb97e21d1c7d484b31bc1088e0ad84210856088c16480d50ce619a426f87fb0cf220040f3871d09ca1ffc3fe842708320aec3a38faf1de2379c14c84911846308463288d2857703540ad86730cd2137c16884210856088c16487fd05763efc17f8f951dbe374c14c878518450bfe0ad842108560b2406a86730cd2137c3fd86791002079c38e84e50ffe19fc7d48eef1ec2378414c8491183e3084469928924e2084c21b84651a7d0aee0ad84210856088c16480d50ce619a426f81e710021ffc21384190d160bfc15d8faf1de2379c234829905c6307c610825d26e10bfe345815b084210ac16487fd084e332c611825d05c6310a15dc0d502b619cc33484df0f0a0b42111c0d502b619cc33484df0d0e1a041b582d104460aec7cd8fbf0f0a332a15dc2ff044603540ad86730cd2137c343836b05a219e440087fb03ce1c7c165871d09ca332c15d84690f66) (q (ReplayFast.packedGroup 6 0x14ee0ad86730cd2137c5e68c271d3e3aec4068dad052e1e4493f422182b619cc33484df179a173c61388010ffa19841108ec30be62fc429d805d1c5a076c54c8b7d16fe2e0c0c386c916c609dc596453b8b9e379c0ad8c2717e219a433085f31d8619cc26f8bcd0856108420c82c51e8a0ebc246829704e6062460644e788d251b2139ca8d166a061c594422580a6221492a80211bf9035606f8031179a028c0ad86730cd219842158421083208940018c3f01aa38c40ce80830102015c0ea85ef0a664b5c28682f304e6118c29d93ef19162fec27484e71a6913a65678bff0f21035661f80df0062309c5e680a30ffa1fec334842b084210643d4819b03aa075c06a80830102123496b82f304e6171c274848b19161e464008acf0f2113a633986610a1a2f3427481db09ce2cba274c6730cc214340ad8e131c4a4b2c69a44e78ffa076c4e286c9171509ce215841905e619cc330850d179a309c6f98e9f1d7613b41698d2917f508963348421044a075c1398081000509ce33482250842075c2e78ec301be2f343fe827309ce000c02980831c5a076c59d86cb1705139e1398669044a10840eb85cf1d86037c5e686c70d92000c02980831c5a076c59642738cd2089421081d70b9e3b0c06f8bcd10021ff40018053010638b40ed8b9b16fe1b3459b422581be000c110cbcd0b9e309c0ad86730cd210ac210806100aa016c7a282c509be03f45f88de71c5a045614b8b2d136e038e05780ad178d037e09a87fd0ff6198420c81fb03ee016c06f8225032e06643d480030b9e1ff433484210442045413981d901c629e44138e5d02ba00146cc42738cd2108400a8011104d089606f81350cc210640fb81fb00b6056c112876d04e6000c93b8bc50712005c41c85150ffa308c5d684e684e7089409a8661083207dc0fd805b100e089406f81350cc210640fd85cf0cde109c0bd8e5d04e605746cc800b117d09ce051876d0b9e3e7c04b8bcd10021ff42158427150629bc347872908ea29147dc826305d609ca112c4e9026a198420c81f703f6016c00186730cd2056c26c80df026a198420c81f703f6016c5e685cf0ffa19bc213822503b23d94071817b1cba29e4083815d0876366446180050012242c6f38ef305321b52071cbcd0b9e1ff400692a701c6379c779829918450896339866902b6136406f81350cc210640fb81fb00b6309c3fe8225001a4a9c071836b184620e6621878b8d820eb414442258cde109c09a817b0ce619a40ad84d901be198420c81f7014620043ff87fd08561e2c53c8821001e002408089e910723224112821f18461aa4665806b1ba520e63fe866f0cd2041472c85730eba33ba3c5c66f084e04d40bd8bcd184e056c40087fd08561084256836b1c8a003c0028d7b02ba2a0c3658a5316320b02274c0df026a198420c81f703f6016c5e68c2702b61ff4339866f0cd2109c27484d9160612b41b5857b000605ec7228005143e05746bd44e981be04d4330841903ee07ec02d88010ffa2c5c5e6815b000614545e28b030d962af206fc0df077e13a206fc0df09d1038e0ad842b0842003407144e9826a198420c81f70ffa1feca3684e9032e06643d444e9a8da04d4330841903f607dc02d80030a2a109c21084e90a8a1d64a1d883918d63d8400b878a90732f34613815b0856108400692a7002a0dac1648de11dde0a6455b44e9979a309c0ad8801085610842748839001a00541b582c916021b2455b4839984e13a4410c42708420d0c77b451582b619cc334882089d3003c00b928d06d62bf206fc1350cc210640fb81fb00b619bc21584270842037c980883b02f5037e30281350cc210640fb818103f6016c5e685cf184e056c40086730cd210ac21080df09be13a43ac87c512a221640e081c3020e042c2598a7714b61b2452688db059113a609a8661083207dc0fd80a700b6037c274815b0ce619a426f8c270cde145441c9367002e0dac2b98c85259229ca46cc75b190920e628a81350cc210640fb81fb014e016c06f84e902b619cc33484df11b220e446dc2250005236605188010ffe19cc33786690006005c10f80090d52121c6e98573012e316241ccbcd184e028c40087ff0ce619bc25988bf002e087c00488390d5239442438097182122fe09a8661083207dc9b381fa9073309c5e684b3064e028c40087ff0ce619bc00b821f00121aa4243845f09ca1244469882b24e204440ae843b1af5145609a8661083207dc0fd80a700b6037c274815b0ce619a426f8bcd0856109c21082c90a2a1e2e1a185cf1dee3efa28ac801084e10843ad83430a2a30143668c868a2b1b1c3648c0289d3056c339866909be18140d981810b9e309c215842102064a9c0e082c910ae216440789510f8a1d643ad84e9253204a4003801502020dac4e38515180601ac65d44e982b619cc33484df179a309c051880127de0dac2748c1a81bf181409a8661083207dc0c085cf00d2070c42c89510f8a1d643ad857b026a198420c81f703f6016c5e688010cde19a4213842101be000c008800f0ae60d0c64286c71919037e339866902b6037a018c1350cc21064018878b03f6056c3398669179a0b44410c4df01bf49dc26c40318ce619a40ad8bcd05a2136426f801100d2037c01886c90b9e028c3fd866f0856109c2108419260205ec23a8103176a) (ReplayFast.packedGroup 6 0xa2c14383c3062a0b2224dc4c728a105fe2da838102fd123636c87110e8111a60038005104d112e9f6816a888b16d43c0442f947e2ef40838aaa885b17942a0442b80ae0a1c1f38288884f184c2a044218d664bda018c0312819106601893cc839700c40e5439d80624f1a1c4c0310bb90dae018839c866300c444042e3806222f2168c031269108860188676814710bc018c03128da1afc051867a8437079c5ca41d99922297c0838ad882b70614579411593d610e204bc501094d00c6a368115012e49b4018409782b619cc33484df00221362018c115184e19a433080310022003400780970bde076410d866f0cd215ac6348f8f1d7e171c674421b8cde19a42b587ff0ffa109c2108c5b068633bc46c8cec83b319a433080970bde0454018800f00222f3461380a302b610ac21087930d3a171c24692f90581025e08a8031001a003c41040318146056c215842100624be41624031822a025c5e680a303b200c414b92f902b6310c00b80130e5500c605192f9179a200460f82d10062309c23492fd1d0e0e2473641d9822a025c5e682d1184e200458c8dbd043607642348dda843710642158427084237340ad88010ffa19bc3348c43002e004c99e8da30ad6152437f4097979a309c051815b10021ff4215842708421064259836b1b9a1db444f8bc5002e08843ba8dd317c6025c10d86cd0d962fba10dcba3088a2e9a08ad2fd022907661c48c1e822b00c45e68c2700062c642348e8703b2045428a844b1bdd07660188b1908d23a1c5e68c270856106425984ad1b5239cc029876d09d237bc1798e7d09da1ca44e241158062000c58c84691d0e39b461386730cc210ac20c811500a637bc28682f309da0b4c6294115979a0b440018b19066200c47368bcd184e056c33986690cc210ac210841900aa016c26f8da9058a07ec28b8def09660452018cbcd02b620043ff87fd08561084018821b03b20b8c69b8b190d9630ec16282c1001e000c01882e30ffe1ff42168b9f03b22c64215842102b62f3410d88011a6e1b2c61d82c501464b5c20c805300fa126c17989fd1c4a02b463c442d83b21ff43ff803105c62c64215842102b62f3410d88011a6e1b2c61d82c50582003c9c2800285c707646138bcd043612b425480310146056c40087ff0856108436386cd186a2c6416292d705c6227c7ad926509350b8e09a81d90ffe00c4400821b179a1b1c58c842b0842056c3668c35058a028c96b8c27095a19bc21392e509ce0b8c6bd85771b210b8e10181d90ffe00c4400821b179a1b1c58c842b0842056c3668c35058a0b040078c27096212cc255842d0b9e1fc40ae816305c62e6431583e3121a19644af885b0fc2240c001849b187e2c52171c13503b21ffc018880104362f343638b19085610840ad86cd186a0b1461384ad0cc210640fb82e30af63912354c62b07c64d2a0ecc21b095200c409a8bcd0b9e309c051815b0ffe1ff433786690cc2109c0ec8bf118aa00449728d9908ae139c0ae8e5d0af6158c76185f31f22171c65744e790021ffc3fe8a810d8e2a1a10dd46d0436139c051853325ae322a273c21b09ce4a7210dc6730cd2056c10d84d909be51b42bbd27709371c0401880a30ce6198421584190a1a31ec97c82f2889713b422542e38cc2106493b81fa8437309c5e682d1006220043ff8cfb0ffa3404364821b28da2c6405192d705c633141c4c7030e0a2f1a171c8010ffe33ec168842b08323ce439487051e66315c67382ee843700c42e780a302b61ffc33986690856109c210821b05c613643b6849b058215dc7cf8c4f012e305423a826507122eaa2bbc031043619cc334815b05c613642bb845f09d319cc33084e88aef109c339866902b60b8c26c876d085611d413280310436126c35484590aee10ac20c927705e6221463d8c008d5319cc330846309d349dc234850c893719cc334815b09b2111e00893c285c700c45e685cf0146056c40087ff0ffa10ac2108cfb1a021d4436482c116323bcc17186a90d4e1db411f846519f23d92171c5cf084210ac0ad8bcd006220043ff8cfb0ea20b0458c8ef30ffa340436480a3088e227c7b28f9f012e1ca467c8fb904860b8c78e4447884210ac0ad8bcd006220043ff8cfb0ea20b042e780a3084e09945ec92f907133e7c6cc82451de5086e5e6815b10021ffc33986690856108426f82c9093500c609a815b0ce619bc334842b084e00c410d876d002a2f14008800b002e08840bd84df02020e242238c4316322f342e78de705323bca223c801149a26dc60f93d717490e26018821b001600446138bcd096600746ad421b979a309c92a8389095a086a1c4d25524da19a433785690ce6056c26c87fd0712009478b43898e9a1d3c67742258c560f8c45d42218eda0e22018c0310005037e57f8b7d0306329206ac5e9035500c601880df01aa0894110833100b6145c58c80a309d24b5c215842102b60b145e686730cc2106428682f30f22367c7128447052e380a3c8c15b0ce619a426f8bcd184e31244f844e9885610840ad82c50ce619a426f8bcd184e198420c84b31b3e11a428682f313e213a461c43318cd21ff43fd8661066249bc3d4453b981a2adc0c18b2c86632c6423488850856028c20c867b0f463114215842102b60b145e686730cd2137c2468383184e14ec2e3926d0661)))) (q (q (ReplayFast.packedGroup 6 0x14cc1038a2d0aae190c327856b03da0ff4074456b840e082c0548a2c821700041048207015600340848e33035206ac1058a0f1002390c33886630cd6392c2b58a690bfe151c0df885912a2290408585ec94831e0c3ce8a6f043f0efc3e2410b82120824055800d1c9600041038e33035617ac3a58e5a8213042440080ab001e00341058209141e19c4335821f021615cc534421f884a107c105834314b104260558005001a003c4008207041604246bc815d005a39c40a987fd1af205747388671084a0824335842904b62abc08385890ad62f3a084c0010156003c002821f0212082c103802d015600146b38153005a16446b34109815600340848107100219c4103866b026e15cc5ba4109800202ac007800d000a087c0168801040e082454b8a61148219c410382090cd6082c0a98ac5063e2b540848af70b1215aa562c2070416054c1048a970cc6083433581a915c635ac0c48af90152357406785890a0217ba530c1371acd29061048207152e082c0a88add0272359a10fc21f084a081c104842904162ec454b8aaf04b6290411b815115ba04e40148d66948308241038a97041a033456280ad1aba05743fe8dec843f10941068207041210a41058d6d02ba00b47318151043e2a5c557825b046e03345208ac4843f082c1038d6d02ba398c0a8802d084a08342148105043e2eec5a8825b046e03346208a41815a37da10fc20b040e0544212820908521ff418f825b03522efc58f81831d2502ae1068207148226941048a97043e2ed45ad8a61176e2c7c11b8b41000203340558d9c9483298409b8da7041208345208bbd13152906105820714c204dc6d38151068a20046e08001084a083420f8429082e29045db80a9005236746ab80cd001201440038db1046e36845dc8db510e608d25dec7fd043d2ee693892890872042410a4bb7841a082c11f802d00a2355a530c20b0412283c10f8bb504160d545304bb5840e082c1a281511b4e081c1058141027a28b25d8c107020a045210fc20d041636d410f8051003e355a520c001041a081c5da44498ce219ac22448778ae6276210fcdb5084a107c5208da110ee0d14190821f06851e7e3cf87ee90ef08fc000820d040e082c5d88971145a21dc5dac2cb015a03346ce487790023704212841f0852105c00f8d57001236c411a887710e64e4c9448439021608525d8c23f100237043388425040e107c3358429082e082c0838105022a36c4004821f1aae320c0ae85691b4e16240a94a41884a10a4009800704b5200600580111aae105c2148425083e005c6d88801047e09044198db49003002c0088d57002a3684520815d0022002c6ab801f1001290600580111aae005c21284290416290412d87fd003a369a419c35504750e661cc87a68187149c061411186ee0dbc11d402b90664e4c088802b08712ebe00792cc83470cfc0d14bad80b607c468281a9175718344134ba988fe117a5d3c049009e14bc47a42c786420f0419242c3858610741634ba5895e4df25d1c42308360dbc11682290d0a0b125cfc04f00921694297822097330c2428f8732967b0db42d0816d283e03aa597c0ad07be07ba594c371061a08dc1314b1b86da1de22c2c63f03f50fa6594832525c60fa40fc858516352ca61f7883903f22c6e3198542857316ac2d18460856f196c333850c85670ae415980a285630ac415b80a28e1b12b4386483d879a20f258cc05f0a02128a58bc4630ece1c8a58ac74527ee4cda589c45f08c616942434b0393ee1d0c298804c960320d44634aff8a4a1cf256cc23b07da0dbc0184ad1890e1182567c3f70c7e07e255fc6850df1030e18780c301f92aae15482ab09c516b62d885ad1139295636183ed07ca24724ffc0170d0e019436189ff045e08ac14483c114a92a2638e8a878e4a2a0e18893369503005c3439415094a51142d5862f0c0e148c1104a7f8d8613846c28a7988be118c198c62d066129de257843694bf12bc52dd273087529563618821050e0f9c18680a2948b185c4134a3f8c26209a4ffc22f06ee08aa4fec00904ae08b24fdc2a9001e2fcc1bb822e909f213c46e49f78a5a1d0a4e3c009049a271a4f8c5b10f0127ae175823c93cf183c11049c784560f2411649c58b22055a270c06509451376270866709b9270600492e091df1dac3b885a70f01236e31d87ee91b317942a143318b4a0cc245fc3750f0122f635e850c910b182426d40a1855e344c050859d078a067c00681d4898b1314238822091030a1c1f28371078520e61f7814f0c7207ea410c6c318f90f0e18983c3014520367318d670fe3083410587f0900336d43fe8da68fff3a5c0da8e368fe300243f847fd840e082c4ff47fb840e08241d381a88fe309340244793841a081c3ba4791802608241058e3e8eeb0b84066476d802a04aa3a8c209041604aa395c5250e2e0c443a14711800e1a0c2b193ef08aa14fc2a084830c5a0cc237fc52d0e79134e008867908ea227c22a846108be134c29085a30c6a088234ec7e50ed119de3d083248ce712b4248466f87d218cc0d281f68cd30c5468f466180be1afc25245dd86ea10843c043038d920c0a2e7c3c9260915de1bf930c8a2f18149cf92d326461f1c0e1838d053d14560a4817a86cf0d9c3ad877886070c0c39844e981a6034431c814f07de016c0fb44e78d86) (q (ReplayFast.packedGroup 6 0x1e0c3e98b9516be2e3c09f85788b7b081c10581550cd6107c3c187d316d632e46598c9d028b05142bcce810f663a22072c7830cc6105c3f7866b083e1f4c10381fd041616f42e485c3080218940ad87f501ca06143dc8c9f16d2165448288f90af103963fa82070416055410681fd04122a544c48adb15d604e41af83dd0b2a15e474088fb25861eec4218d4b116e03940b64401840e08243db4385980e19ac20f87830fa6081c104838508021ede0c481870f1e2a9a200c7830cc6105c3f7820d041230a420087b70f7206144c4851f0a262bbc3898ae68f6f18942d0836d0cd6107c3c187d302b61fd42e185bd041a07f4104867508522f54486868b127e4cdc3bc87b71176309c0c2898906122bba613c20d040e268c1848b6c880319ac20f87830fa6056c3128663082e1fbc3808c27080130a6103820916de0614578415b840e08240ad4c27841a08243dc818507be2624561851f0e2a2bba3dcc20d040e268c28f851316da1c4c5b24625840e08241058a0d030a28aa200c3fd07f610042e185bd040e07f41048675085216845ea890d0d1624fc49793370ef21ecc3988b6d030a2bba1c2c7830cc6105c60387ef0e0219ac20f87d3041a081c0fe86750852082c312933718420e145b589d31972299c65b8cb50fea0efc1b685a10612147c3dc8813108635240f081dd182b32ec0da816a870b083410381fd070a0e2c60b818317262e544d68c151721308610681fd0412082c5768b11161e265450c8b0d070a0e2c60ac7f506da1684184851f1a921ee64a089310ef21ecc39846258f06198c20b8c070fde19ac20f87d3040e08243458c15070a0e2c3dc862515832c3c0c18b928c4b305c10681fd04121fdc1b685a10ef624d449e894111464fa46a48c2117aa309c0c186290c4a077c4ca8b0716160d1c17d871b0ece2b02613c701041a081c4d68b9905f62e4438a8b4898431c0410682071842060c4d68b990a262e443898b8698431c041068209132a2e642898b0d0e262c1a3dcc66b083e1e0c3e982070412307c58887b50f723e9a60fc1830c0a2e5260bc2070412082c51a818314312f563fb836d0b422f543bd4c158e02083410381fd0412082c5b589d319722bb45338cb70fea18141b685a10ef624f449f93e9173232d43898cab0c52144c4864c118cea10a43509336980f081c1048c070f813026075880f1119301e335841f0f061f4c6018c01198d301609c835f263e07ba601c20704121e543c4821a9803081c104878702b7056c5b84bff8cc619d402e80650a192fee008809c97ef3a946d584b31d692fd61aa832497e30c2c1644beb872e0c8a5f2c39506452f8e148821295a32ef45684bdf840208140ff898100862a5a5edc2e104712f6635e872097af18441e98119104d16662cc87590ef12f3e0cc8bcd8c1a075a5e5c14f0c7207da270c6c309c1026604c8a4486f70dec3c04bc5862a04025e1c4c709492efe35e82e705152ef6230852308c52ee6950826c976b1acc3d74b7586760c8a5adc00b08a12bde484886895bb14943a14ad588ea1182562c54502612abe00488c494e30c8c537c36f064929b635d84a690db0e8c1a8832490630a449458217106221b2535c49b0c5e1292534c20d0412107c33a866b08521364532c0a514ae0b02530c2ef0199296614c821294af0834104800f0139292e3f2871c94831d246ef49df8cd619d433186711c1201a400284871aba119c05049dd8cea19ac984867b0cfa138a4edc20d040e033a4ecc7471bc9262e106820712e3140406748779c22179c6f848619c561d1c71348019d821d1c75e464f8f663af22b5c5870a7d11266b382411cc5042e7c087471ef504261068207019902ae33886630cea19ac70485491c210286338820d041219ac105880101560034050898b12e2042408388768213083410380a1041625c4104898b01560014006880100023584084856b0892042c4ec8e2f0bfe166c0a8844b0c9e083410389a50ece277c315801b03dd1e76a1a88b48c9f217c43092d3286a0714201816a88970fe41fd844b038915ae1068207134a08244c581ab13ba0614719410b8142083410389a5041604dc4b84109841a081c4d2820b12e2054c4ed813b1c5d0286055800d000a04246b08029015600344008109000a358410382090416283c516810b030a29b42b585ff014115ae103820b14d211240a9801d1c5d0286055800d02122004721810b0302082c1038a2d0412283c0c2818314ca15ac536800f14b202843ce8a4114de254442c8902814302ac007800d02122004721820b0412283c1038a2d021606145368181030629942b58a590002295c20f84170cc619ac2f883af0a6602843e98a6f1206215442b88f3101e155c327827114960c0405480e894af082c1038a2d041a033452b80ad1bd10286106866b099e028252cc425083e19ac10585470686392c52c85e50ebe1f44537456b841629b41038a2d0412283c331866b0be61e0c3d0879d14e229bc31583e3120621440dfc9550fbd042e1058209141e02ac0068109100200041038e33035606fc2ff810a837f082c1038a2d14d211240a98a6b028638ba085c20704120004055800d021238cc0d5810b0bd2003c212841f0cd6082c0df83430fa229643af8a6e837f04241058209141e06fc42b880f10aa23cc428885d0216) (ReplayFast.packedGroup 6 0x147c18487f903ce18840fe841f0cd610a45ea88bb0d1e2ab43ea815b0f5a4d6c1dc86c10dee2b4a1c7c20d041206144c4851f06121fe43108625040e07f420f866b04161d8c3b08adb02aa2bac09c835f1d0216543ea8e8927fa056a13dc20d041206144c4851f0ff2188431281fd0e021c6c57380af11f60e3c61487630ec22b6c57581390b2a09ea1c7c5a1071d23ee104841f0cd622d62fc87d515e50e3e10682091312147c3fc81fd116e239c27a41e7841a082409f81851312189410383fd07c607840ee83df07ba1f045618adb091a1d8c5778c290a3e00a459e413f840e082409f8b6b11f632d40f383e307be1f042468c4683cf082409f8aed040e2dac33a842911f632d43a087dd03ce0efc30287010416299c1c78cb70b420db445a820d13a603940fe89370f8218ac3f0895f12c224346a4851305f632ac38b8c46926f19d42148741041a274c1038b6b03fa12343898c4719560bec3148513117524d649b877c91f7082c09f8a67071e32dc45a820915da08344e9820716d607f420f866b023a24d2354c6a90a3e0c2445d840f037206f466094111976076c0b546a986121aa208ec3090b420db41df811d0d5307940f181df081e3304a088c14823b0efc302851f061216841b688bb0cb207840ee8813197606d408e438f916a04fc1058a6704122bb410689d3040e2dac072867103fa107c335838f06d20d7c5e08c9d18221d8c65a87c10a3e1f542bb81e7194218142cf86a8916b04fc1038b6b0412107c33587f512690e3e09f8b11161e0e3c1058a6704122bb410689d3040e2dac0728671084a07f420f866b0852103c99988b5198223e49cf887b194223ec5e0802d0faa1e040f3868b0d3e18140a6824b196a083c28f86c901da303c03482c891f704fc5888b0f071e23ea588c20716d608241f183dd0f821d8c64e4b0f841204fc576820716d6107c33583bf126b1f540f348fb8416299c1048aed041a274c33881fd081e23e42bb8ca091f35044660859f0f790e3e10689d3060a0c245e08c11196904fe072820d040e07f41048c17027e060c1d989ad071e190c32885950b3e16845c78b7717261edc3b087c1107e228c6a4830506122c943e18b90914719c410383690aee2c9241fc9610fbd1ede103820907aa0f6c5af879d8ec61f021c7c207027e060c10689ad0766305c072842503fa082420f838f164a00b418283690f3a1f044518b910ff2147c2cc83d516be1d8c5c9868f0f6e50840768103020a208c5ab887b1932083c1a147b786d20c1401682070412107c214806900d606d4139816f059220fc107887d193116661b48305005a103c2cc8cc10f6d228e1068207135a07f433a84290e821c4c2468b8701a62d242898af507ae3514604479d982e0da41068207030626b4182802d076607f433a84290fe60f6c2cc8d49081e06d44b08cc101da191428f87e117221c043a0438f840e04fc0c1820d135a305c07281fd0412107c335879d071e0fec1af836d16be2e4c6088b910a3e1d8c3e08765171e188c3ef895f121a1f5460f438f827e060c10380e504120e3c1ea83db16be1f043ee8b95040e1d8c5c9874d0b251f7620f866b0fa9189e36087ac891b19d421487150e810e3e09f81830f3a083410389ad01ca07f4104841f0cea19ac214838f06020bec184827316922e4424687410f861c0438b871516ee2e1c3e087af0a3a189c3e987e1183e494a1c7c13f03061e741068207135a0ecc60b867103fa22d4207943519821ef45bb838f0aee2e4a1c7c13f0306081c60b820d135a07f43ce83b3116a50d42078cc10f7a2ddc3e18b911a9622946a48953083e19ac3ea813f0766060c07282070412107c2148c1f172a05343e2875b0d922d5c13982190582099c1c747c38cea10a435193368f7b00bc28e87bb82de1ede0da80ec8f3b081c3fc87f7172230445c945bd8d7e19ea09fc209083e19ac09f87d51621166601683050f3a05ba09fc20704122a841ec820d132a305c33a87b1076a04fc587836d0b4216643d485bd0d161edc18082fb06122aec5668b0d0e2a50023dbc5a106da1fd40fe8d4912821d343be45bd86da16842cc87f5041208344ca81fd0cea10a499b8b0d061235244a0877b12a608242148675266e2c343d880e5040e19ac3468af90b7a1f0c3e387590c022c2406f843d26061eb22dec953128203942de874d0f8916f62d087bd163516663fa8209041a2654072820703fa19d42cc868b0ef624d44a089551a920c0417d830915762b3458694010e2a1c043ee87c08b3303947d687f5041208344ca8671040e07f433a866b08524cdc7ce8b0d0e520c2434686c71a922be406f896112821f742cc87c1161210f42b48385864a1d9c2a1413f8f62305c3388425027e1ea43c080e51f5a08241068995040e0e1458686c70d92037c55d85791b2e00bc0168af90d4a2ac22bcc20d0cea19ac10585790d4a121495880488af3083420f842904160144025825927c50e16104820d132a082c608869f15620d1e028802d1b2d051635c87ac827f0ed43fa820704122a841ec820d132a305c07281fd0cea10a410587630ec22b840aa813906be3a3c3f28741161a0c246a588a3068d03961038209083e19ac10587830fa6301c1c287630ec2055407285bd182e04fc0c181e716160514570413f840e082c0aa866b083e))) (q (ReplayFast.packedGroup 6 0x624103818706ca2a44335841f0faa2a9c1da85f9043e08344c081e71546147c18487f90416280c072866303fa19d421484170fde1c5c3d688b9120e1afc360939f101e1f1c36386c9153209cc26f82c100d20864076802d15150d960aa8207027e06240c382090cd6107c3ea8aa7076a17e410f820d1302079c551851f06121fe41058a0303fa0d9437b8717120a22ec99383d506ce2a4c3b18aa48e2f0824103820b140616542d08a9f0ec22a9237bc13f02aa06241038209030e19ac20f87d5154e03943d487551f79087e09f81550312082410381870cc6107c33584170c36187c2e085bf153e1f0437b8209027e05540c38189040e107c335821f076a09ee3ea8aa6843f055409f8189030e081c104861f0f82187454d871b151e0f5c380820b1406186c54f8761154a0db4106898103ce2a8c28f830903fa4b443468459152d079e09f8155030e062410382090cea10a43a081e70c3e18743e087131535079e09f81550312061c10f81e7040e082433a84290e824cdc3ee8aa7076a17e43fa868b041a26041058a0301ca07f44868659120a254443f884311961f1413d8a97005e11b42188717154a304402881451b2d1c5e103820b0412280c338866b06da1d640b793a9153909ee10f8207041219d421493370fba2a9c345820d1302082c5018425083e09ec3e18aa515160db43ad802d060a3264548816f041e040c1a1421f840e082c1048a030b3e168454b827b1549079e0aa8207027e06240c382090cea10a43a087dd154e0ed43fa8701041a26041058a0301ca07f432285130a3a2a6c54b838f0e2e09ec3e08a8f154a0f6c17d836d262d055609f80e5041a081c0fe8209083e19d433584290c4a055454a89a303ce087c614836d0e9a191428f851316da2d943a0838f0e2e1f5438087c1167e056c1f082fb077e4c5a3a6c13f0c4a087c61485a106da079c103820902aa2a542fd820d134603940fe867508521d343e0861f121a19644af881310861de43a087010fc20ff43de87bb16c200b43e18b1c8ef304fc312821f185216840fe82070412055454a85fb03ce1d343e0861f121a24fc4af836d01ca1dec3bc87010fb51de6103820d02aa268c09f862504122a5410f8c290b42079c2fd81fd0e9a1f0430f8b6d121a039420f866b0faa081c10487c102b61ea43ec87291f6d1d3609f8625043e30a42d0836d03ce081c1048155152a17ec0fe841f0cd61efc486893f0ef21f543a6815a8f77210c40987ba8f7f04fc10f8c29040e08240aa80e5083e19ac214861b0b8216fc30e8b6916ca0e3c5b687bf10161c6438d85790fa63eb47c08f9d02b61b2448e868f04e619ec58e821d058122d6103845909fe2d843468f6c8af3107c33585789017198c20f866b082e1bde3f786f70fe7161c7b447bf82aa081c09f861d16ca0e3c613861b16d2189410f8c290b420db410689a304122a54345877b127e23e422c8b608def1afc2bcc7d50f590e3e33a84290e261d0210fc1e7040e055409f8209071e15e410f861b0c3e2da43b087c083cf081c0aa841f0cd61fd40f34579840e0554104813f0c4a19c4212859b0b2a167c5b38b6916c21d843e085790f0209ec613820716da0e3c10689a30d161a9458e802d01da330449787330e0611645b24579840e08344d18209152a19d4335806900da23245b1427b8cea10a413d438f840e08344d186750852147c28e8b6d16c209ee34f9336843f04fc103820902aa2a542fd820d134618940fe86750852243445c865912a221fc96988131086087c5b6933718221a7c58e8b61060a0da43de421f827e081c1048155152a17ec10689a30c4a03943388425083e19d433587270612087c3ea878102b61a2c0a686c70d922d8c139827b16ce0e3c5a7836528721ef403488c916c10e3e1038209152a0efc10689a3084a107c1c78069101603b4081802d0686086458e438f883e19d433584290592138c3408219087a1aaa13dc207041a268c1048a95083e10a4083875f12062d3c03482c9041e086458e802d06d2092a10fc20704122a5420f866b043e079e3ea8b7082ab107c33587d5071e0834104813f030a262413d8aef0a3e0c2410381550f821fcc0f386210c4a03940fe815b0f5217e47d68fb70d921b1c3948ab515ca3e742bc8c2906da168445d890d0f7e24fc3be4579841a08244c485791b2e00bc0168ae30d4a2ab21c7c20d041204fc0c2898904f62bbc28f8309040e05543e087f303ce188431280e50ce210940fe841f0cd61c043f0895d12be4fa4399868b068e1f4c0ad85f9121a16843c08c28868f1ae43d7427b840e08240aa87c10fe6079c106813f030a2624310862501ca19d4214820b0e824cdc380868b0fba1f840ad87a912b6257c4b085f91f5a4c9c13d8c2918221a7c1a38aac84f70834104898903fa0db42d0877d121a1efc2898d4915ce0bec38b8ac282ab0834104813f030a262407282070cea10a40aa8aef0e8212343898ac301a602b43f28e2a82ab082409f81850c4a0394103820b04f60e3c37b8c290ec61d8456d815502721f9474746f7841a08240c289891586147c3fc86210c4a07f42d088fb116e217409b8b2e871f04fc0c2820903ce198c20f866b082e0e3a13dc1e7027e06143318209083e19ac20b827b071f1fbc1c78c29116a04fc31285a106da083410481851312) (q (ReplayFast.packedGroup 6 0x17c0aa40e189520834104841f0cd610a420b84a509421afc35d87d31d82236c5328e9d1d6a0834104841f085236ac162806d052e038455d8787157903762548eb5041a082424484ad17ee3a8400880dd0139036e1038209035a039475a813f1d3a032410680db051a0a4c14b8e931b56003c04d80dd80a6055206dc0e5040e08240d6813f1d3a032410686750cd6036c06e8ea509be038c3688df081bb03941038209035a04fc214841f01ba0b1406d8085019202a44c58df081bb036c1038209035a039475a813f1d3a032433a866b02ce138c0b280dd03ce05541368883122a082c0e08a4883cf082c524800b088235ac0178c0a82cb3a741058a4f02aa05941358883122a079c00584411ad600bc60941e78416293c0e0c1c1005235aa0e0c05f041a082c4ed804b0a0a1b4c2428eb90e523ac20b3c20d040e01644b88155815237c206ec0c90c420f642448207041206b40728eb5027e3a7406e8df103da217c47f81551006059602f820d040e087a0aac5f90f1e174a06ec0e5040e08240d6813f1d3a032475a80ad04d6220c48a86d50f1e037435f8ec081bb081c10481ad1ac63b0206dc0e5040e08240d6813f1d3a032475a8d4703fa107c214820b03ce36ac1628ab7149a307460685fb0c420f641d981551d4a05943c186610ba637c448088ff01b6037442d8d491172059c0e04165883e19ac3e98ec10f1e308a0aacd4703fa038c0f6885f10c62174969880f03820e3c2898155116e09ac0b2888301d6245418486d2871f12445e388d305f6245436980290a3e03aa0f3ce9d041a082420f8429014a0b0452b805300b237c40718ea4828b083420f866b0f061e3c3e989e8827f08243358207035a039420f87d51d7a189c3a38ec0819319ac20f87d5027e0e3c1d981e70192081c10481ad01ca3ad410681451d721eb435f86c11d4a3a7424684990d8e166c6f886cf0da3014c4ed84e5043e2f1a367c207083e19d4335842909be0b14596459b89da0b4c5e344998cc60834103841f0cea10a45ca89b1167617ec1628069104a029c276850d171512361d9820d040e10a420b86c904d20a5c5ca89b1169a17ec41280a705e505160a281e6871f107c33587d503ce051409f820716d617ec10689a3071e079c0648209035a039475a86750cd63ae42bc86bf0d821e647528e9d16e20efc36386c916c649fc26f84ed00d220921c7c1e70fba1ea21b2c3650f1e1e245cb436596e62daa0f3c207041206b40728ec11d6a193c1038209035a0394760866b083e1f4c5ca879716e10556165820d040e13940aa40c981ca081c10481ad041a107c33a866b085203243e98ec103ce1d041b28b9516e226c43ca8ba1091a1c4c368815516990d9610380c901ca08240d68ec10c9e3ad20f3cb6d17221e3c5cd40c9827e081c10481ad01ca3ad41b280c90fae079c165848d17121c6c75c86cf0f621c3c3d6892112461afc360927d10123a9474e8be90921079e0648365040e079c5a2838f1695079e0648365040e107c335849903ce166c368c2070e261f745c5449981920d9409f80e5040e08240d68663041a107c33a84290e822db45c486cf0f621eb435f86c10a1a126474e46cf9d6a3ae4103820d0cea10a43a089af0fae0824385891b122a1b3c36884a900da0a340528daa81930d940728207041206b4331820d083e19d421483470f5e1ea43a086bf0d821ec45b68b891d3a14340648b4b093303341348053058a2cda064cea51d6a083410480c9093212a42568bf717f63a8224cc4912576234a1b2c0e5040e08240d686750cd610a420b84e509321c5c1a387af0e823ae435f86c117222e743848ea51696122c179836516fd1c5e272820d040e1c5c24680d31be21f744d880b11699055606981548e2f19ac20f82070b371f545cd449989ca03941038209035a19d433584290f62079c3a08eb917221eb435f8ea5091613b45bf8df106cb137c13dc05313b5079e3d88144827f03941038209035a083433a8429152a2a844c0813f15461d043ee8aa70f1e3b043d4848d0e26079a09fc20704122a8454a81ad01ca3ad433a866b027e3ae43ee8aa70f1e1b1c3648ec115322a343d686bf0d823a9426f8e9d010a09ec27284ed13b637c213dc663041a081c104867515362f1c286821f8596033209fc209040e04fc3ee8aa683cf2a3c0698a9b02ab02c46f8413f840e08245508a95035a03943d8878f028a3b02072c671084a083410381fd0412107c335820b01ca04fc0aa8189030e280c4c081e715461fe4184851f043e0d94380827b0f820d1c1ed87d30fc22a9c4ae89550bf24fa445b87330b421a2c3c08aa484f70d94380821f041204fc0aa8189041a081c0c3898103ce2a8c28f87f903fa107c335871709322e64497827b1219126609f81550312061c38b8365043e082410682071302079c551851f06121fe41058a0301ca19c421281fd083e19ac214868b0fca1f4c7d68aa70bf20ed43648905121a09cc9938781154a0db43478367081e2a2c54883d504322a4c1aa825c84f717e413d4365843e082409f81550312083410381871302079c551851f0ff2082c50180e5083e19d433587d5154e17e41b287c10f520f6c7d68fb70d8e1c0c3948a9915363e7437b859b0b3e168454e8a97154a10f434d84d9093219ea37bc1fd26950d96104813f02aa) (ReplayFast.packedGroup 6 0x6dc1038b6b01c619c40fe817d27c2215442c802d286a2f040b5857703ba07043fb840e83cb08344e981c5181e01ac180820b14ce081c5b580e30c0a0e440e085a106da0794081891f03ba112a0f2c39103821d64658875b18fe082c533836d03ca08344e981c5181e01ac18081b701c603243628671084a107c33583430ae6083c21e82a1194223e44494391841a274c0e28c0f060207ac65a87f5036e082c53380e30ce210940fe8781162223ac34f8bc119420da447c840e83cb08344e981c5181e0c040f58cb500d6082c5338671084a082465280a503ca07043c088eb0d3e2edc5e041e5841a274c28c81c5181e01ac18081b70416299c1038b6b01c619c4212841f0cd61d6c3ac85a106da31fc65881e502060d0c2b9820f08624c6a0f2c6050fea247c0f28944838b06dc10689d30416299c1038b6b01c603243388425083e0d1c0f387f50c0a0e3c204830506122f0465a88eb0dd60704652875b0b4214640368c7f04320d0c08181c5128a21540ef943502d50e3e064834703ce07ac65a83858db21b9433d41eb8c0a1fd40db820d13a6082c533820716d6038c06486c50ce210940fe8209023a147c0e0878116221a2c751892f12624fa46608d4903d60d7c5e081670aee1d8c65087c10b3e18ac4834347836e08344e9820b14ce032420f866b0dd21b7437987d1196a32940368603068e215c0e28103020e32c433586710ada0e143d74347841a274c28f830901921b143318675101e23849f48cbb097a1cc405384ed09121c042868caa836f038c0648403080a0eec0dd83b7036e0efc6078c7f19721ba465a8347041a274c28f820b14ce0324362867101da508466085a1125e070439a868b06f50d1e60780c90dba31fc10689d30416299c2128429004e00b40178bc11942086499c8264852b0c2428f8852843f147c4a58ea28437081c1048b0d03062e420f5c02d06d203b40dd8d488383038c0e08cb683cf038c10382090435070e214841705120a1402e82f48383081c1048ac082cf038c1038209193a2d640c28ada82cb032435987ad028b1acc37640e3840e08240d680c901c63af43598425083e10a420b87490f5e0e14755413fa5ee1e02072c6b125ed038e1038209035a2002070c3090e610376184851f12ad036e2d093428193081c10481ad041a107c33580e51d6a04fc74e80db01ba0a4c74981e70cea19ac10480e3041a037414680a5040e06b40728eb5027e3a741498e93001e026c02c92f300a6198c070816704120374071820d040e06b40728eb5027e3a7414a806901b6032410589ef139e263c4ba862107b217ec0e1885110ba04dc0f540e1840e08240d680e501c60374146820d1d6a04fc74e82931d26003c04d80531be219d433580a500b24bcc75284ed25ae3ae206ec0e300d2036c09f80c9040e08240d680e51d6a351c10681fd083e10a410580dd058203842548a5700b23a9425584b1095a3a843438145132a25e44e9816507660f640e081c313de2144969862910ba22e40f5889f02c635aa0a2c0e1095204fc20f842901ba0b040728207041206b475a80e314ae016475284ad1d421a1c06d8663041a19ac20b848b028a1e0c3e981ed0fde3af43d9867b0e3227ca0a2c0e5040e08240d680e3027e107c21480dd058203842548a5700b23a942458eb5096201a406d80c9041a3b040e0898f028a273a0e0c13f083e10a406e82c101ca081c10481ad01c23ad407184a914ae016475284ad1d421a1c02986630cea059e96b850c828b0f640b340e181b603941038209035a083407089cd13ca05144c681c11d81038609f841f0852037416080db01ca081c10481ad041a19ac07081e78fa63b040b281e703db07b43c7878713ad07b64ea87951401079e0728207041206b4760866b083e1f4c06d80e5040e08240d68eb50ce20834335820b1d7a1ecc4cb897f0f220e14719856d020e27d20b2c0e5040e08240d68ec10cd6107c3e980db1d6a083432789f881c3038435f857881c3038406e80e3010a04fc1038209035a039474e8ea509262374404826b02ca3ae435c857882cb0b2c10682070b3603346f840e181ba038c09f841f08520b0403480db040e08240d680e51d3a0324070820d041226243c18eb504da220c48a8165077e1b520b2c20d041226242fd820b12de1884338866b0386214447e85d10a661e4471981070ada2742070c0c90c421e0c071806901b603940b280e10bf60ecc0e185d311fa2142070c3d90c421e0c0f680e1041a082420f866b03cd059606d81c103da05920f3c5f903cd07b61068209083e19ac1da81e78faa265a0b2c0c90c4203241ec878301ca059442f88a7072105960728207041206b409f8e9d019205940f641c181920f643c180e300d203942fd8167876622ac0e140dd81c601a406d80e5040e08240d6813f1d3a032410680a5136a26f44c184a907b2188406e85fb0766070c3c1885110ba23f40f685d302cb166c75c81558fca0d1a071c0db01ca081c10481ad027e3a7475a820d083e19d433584291b560b1414b80e309be2fdc4db40e3840e08240d680e501b604fc214841f058a3ad474e8dab052e08344da89bd01ba1e0c4c183b30bf6032431083d9091203862e98901115a0e4206ec20d083e19ac3e98ec10f1e26fa06dc0e5040e08240d6813f0192036c06e8ea501c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x190457681e7076a1fd41ec820b14320324338842503fa10a420b87df12c235241b4835f06da2ac457081c1046e1e0407282f481bf082410380e303ce036c30080df01ce2a8410689950cc6105c0748b0702d602b4566871b02ca1fba0b5c0e7041203a458381e701b6081c3208aed076a1fd40c18aa107b2082c50c820d132a07f46028ae10ec607041b6888d081e203c43280eb03de00bc09d8af908b22c2a074c20901ce079c06d85fd1612081c071860101be190457683b50fea060c55083d904162864106899503fa02bc6028ae10ec607041b6888d101e23a407580e9005e01a457c8e0f091213c209fc1e7040e08240738aa1041a265457680e30cc6105c3c1838d0f121ed409f87c1160e1fbc0578e271e7a0b9c06940db8412039c57681e7076a1fd40c1820715420f641058a19041a265407181fd03721e243e0813f160e02bc3148c0501b62b843b181c0827f1e0c3318417040e082407181e701ce2bb43c487c10fde1c040648671084a05ac38c813f184106e610480e715da0ed43fa820715420f641058a1901c6032436281fd0f8e251c4a989551a920d7c1b68ae103821d8c3e0862b0fbd060e10480e715da081c55083d904162864106899501c60324362867103fa195432585190a3e144c06f821b160e1bac37381e726b605ac3e389531a920da41af836d15622b840e086a1117d05ae0718663040e082420b87830f1204763e087130fdd039e07180c90d8a0834103811d182e060c4d681b9038a05ac1fd838b0f6e07042d081e503ce307c0a6894d129e50d440782a102de05b40da802101cd0a86071811d0306081c10689ad182e06e40e2816b07f60324362838b03ca307c0f3814d12a223e45bb894f27d20f5c5a483d516be009c0168b2516521a2c3518ea304350796071811d182e060c0dc81c502d61edc0e085a1040e08241ed87c107ae2d241ea8b5f070e08344d683b301921b1433181fd0cea079410d851f054209cc37986ef16fa01b43018365125e3304471890d01d212f427580a709122e1c38d850c86cb083410389ad0a3e198c21484170e6a03843478701164a0d1e3f7823725f20bba150c51f00d60a7c44993231982249c0768735004e00b43458b2916490796103820d135a198c10484170dce1b8438a86e916fa02943f7806d25f236ea0e2c20d040e038c08e8183135a032410487f90fea086c5ca86e70dd22df4052806d1a8506f638a87ad0fdd06e6106820701c604740c189ad0612086c064820906020e14139416b840e038c08e81830766305c0fe8209083e19ac0b586430b2a16842cf8b8f03822ddc3b088a30f82352441f87830fa2300a0b5c20701c604740c18c1701921b14104816b06be0db45af81c10ec61f040db81e7183e300c0a6894712aa1f7c3118765171d06de064841f0cd605f65da87d082d7083410380e3023a060c4d683b3182e0324362867103fa082433a888d1a924ccc207889111c24fa44a992d3282223e45bb81b70b3205ac0be88bb183e180c0dc85ff01be05bc5c686e7004e10f410d84870d160a520bec0e3023a060c1038b2516ee08344d683b301921b1433a84290c8206f4398821b0d461d0c0be81e70f8e0d94389871515ea2e1a0bec20d040e038c08e8183135a0ecc60b80c90d8a082437486e704e62df403582a102fa2ec425f41bd8c82029c10380e3023a060c10689ad01921b1433182090cea105c38084ef170e143424486b508b22e3c31187c10fde1eb40a28b7d00da12f20b5c1fd023a0ecc99981b71a92254c44693e9101e083410380e3030626b406486c50cc6082420b816b01d21904035806d04e6037c37986eb03ce086c3e380e10f060d9438087ee836f083410380e3023a060c4d683b301921b1410485190a3e037c10d86e70dd6079c139806b0a2d05ae44688bb101e06f4074411d8416299c0f281c10b421fdc0e281b7041a274c1038b6b01c603240fe841f0cd605ac65a811d0612147c3548cb903c207741ef83dd0fa22cf462381670d66009c016802f1782328499c8b2882d7081c5b580e30192198c10486750852105c0b583e307be1f0462387150e8607ae21087ee82d7082c53381e5038216843fb81c502d606dc10689d301921b140fe82090cea10a40f5868b0e860d1c6a4838f12a6303c0358ddf014a1b9c0f386050f910d1e1058a6703ca07042d087f702d606dc10689d3040e2dac07180c90d8a07f4104830105f6303c62383470dd61c540f38ca50f8218143e485190c564e620f5c7f70d8a24e43be8cb912821ba46a48301181d07960e2816b036e08344e9820b14ce038c06486c50ce210940fe8b111a9e1e043458295196a23ac34f8bc100a200b46c941c58416299c1b681c106be059c1b48bc1081203243388425083e19ac47585dd196a1f440f581e682d7082c53380c90ce2107c33581e519721f440b5835f06da059c2ee81c082d7032420f866b03ca32e43e886b30416299c338816b0206041c65885730d0619ea0b5c20d13a607146078301036e082c53380e303fa05ac32886490b4205f40e088591622103a0b5c0c9083e19ac0f28cb90fa21acc10689d3038a303c03583010416299c0718671040e082433a892b194205ac32586030bfe508406f8cb1004e00b421e8bc12672121a0b5c20d13a6082c53381c5181e24ac650806b0602) (ReplayFast.packedGroup 6 0x5340c28209023a2ab4106898901ce18941b687f70192081c28c85130a3a2b945738ae30dd61a8c55a81b906021f041f181e302d1047606480e301b606140f2820d0412262431080e70c4a0db42d087f70cc6081c0fe8417038a14642898ae515ce1b9c0ad816d0f061e1c08e416d830a0824106898903fa189431081e5038a146457286e702b61bac9ad802d060a1b140b487c703ba2534a1a816c83cb08242fc85f702b61b9c57241c5805a0c140dfc0df02fb196440980ea82d3083410489890d8a07f4325851915ca1bac373935b02b635244a987c6829b039c07180db0c4a0db42d080c90ce2083410382090cd6268c54a85fb02d22c74016814d0f8205f40f185190a3e2d8c5b686eb0dce09cc3d483bb00d6379449693e109aa4ea45b3414d840e05a458e820d1346039c06d80e30192198c20b814d0a32147c3dc8b6316da1fbc36b86e70f5905363128207041a268c016830504122a542fd836d0b421fdc36281fd083e19ac3dd8953126219642e1861d029a2d940ad87d102d62db421081b882d71a3c7514169840e08344d180e30192082433a842902d2309c18082fb04e62cfc3758b630a3205f40b587150e8505a606d820704122a542fd820d1346039c071862506da16843fb80c90d8a07f40b487c10c3e06fc5b081c503c605f428c851f0a262d8c5b68b650dd61b9c395827302b62cfc1dd87c707c2509a0bec0e301b6081c10487c103c6187c54a85fb01ce18942d087f701921b140fe841f0cd624344a8814d02fa056a0f1c41f0cd61e0c3e88c00838b081c10689a303fa1a2c35181c4837f00bc28e87bb0cb105a606d820704122a542fd820d1346039c071862506da16843fb80c90d8a07f40b481bf0d1605ac0e2c21f16d905ae331841702d506fe1038209152a08344d181fd0cea10a40df8b6d0e8606e438087b90e2a2d9445b8b3f11ce02c427a41bf8d8a198c21281fd0852105c28f80dd0cb21c043dd87ef004e1acc09d4169840e038c06d80e70192198c2128429082e17042df861d0c362d945b4816903722db445a87ef0fe61d9c35987ad28a6051412e866102ca08f20dcc67508521c4c3a14169840e19143628663082e1a2c0b4873516da05ae39b81ea82d31a2c312836d0b4224a4993877a81cf036c07180c90d8a19c4212820d040e07f4104820b01ce06142fd8187134628ac5b7816b0aee1e044758b610d1605a45b68c270b3e1fe4751892f11f224341af861f0f3a059a0b5c0db01c6039c0c28207030e2c7407180db01ce061c1058207030a28ac10689a3005a0c145b780c90d8a19c421282090f0205a40b580ed00d201ac036827316c61b7c4ee416b840e08344d184250ce21e040b4868b041628ac016830506d219ac4118cc1286a232c49789170e6a2d9c5b6869f16c2167c23693c102dd05a628f851d16da1a7c5b040e781b6038c06486c50ce21094106820902d61e0407381b90c4a26240b481bf0a3e1474577869f15c506fe106820913122ab40168305037e03aa0b4c20d04122624556802d060a0da41038a95084a19c43c0868b0d8a07f420f81db03c2071457787f91d460a54497893128224efc0b4824b0206083c194834315a50716106820b0d3e01446b381c18b2211820dfc20d04122624556802d060a0da41038a950c42109433887810d1607f4335820b104633044099435119624bc39a8aef0d3e01445718d410b3e11b432c816f086217d4081857315d106e6212867101b61e0434580e3019208341038209083e082c0c4898114062a2c1b48305005a06e4551869f0e6e014454b8d8f1b26167c28e81bf10fe092c124820f038203ac411943502de040c1968343152107061188207041210a420b80a705aa0bd454741bf8412083410389810a3a082c501859f030506e6103820b0412038c06d8189140608344c0802d060a0da406486c50a3e3a8c497893119824efc07580230491039e07180db02d6109433887810d16032436280e70aee06e41068207041218944c48a9515de2b8c184851f1d4600bc4978cc1015203aa0dcc4250ce2036c3c0868b01c60324362820d040e082410581891302280c5518a970a3e3a8c2cf802f036f24bc0c1c8af08d505ae10382091852062455240e78ce2109410480e711d62bc2073c0db01c619c42128207041206244758aa481b7032407380db01c60824576820d132a0c2410d8301070a2aea06fc1db03c64ffc0b640db8192082407380db01be029c1038aa1041a26540568acd015e2c1c0db81658cc619d421484170e361fbc179850d028a1acc5ff84a481bf036c20f866b01be1e0c3e840df841608240738a1901b608344ca80df005a2ac40178af9004e0324212842901d21acc99c813ba8a60992074c41f0cd61f4206fc209041a039c4ca818301d6207c4aa8cc115da081c55083d90416286407180df03822cf409c813b03be2b8458587df0ece1f0206fc0db0412039c576820715420f6406481fd01be03a420783b1157604fe36e86ef0cf503a610480e715da038c06487f91aa6086c35986e10cf5037e105820901ce28641af8ae10ec606da06dc1830412039c57680e3040e2a841ec820d132a036c320813f01be1f04074816501d606fc40f41658416082450c820d00522652074c20901ce081c550820d132a02b456680a701c6037c3e080db027e)) (q (ReplayFast.packedGroup 6 0x88217fc02521390bf623f84608543235c97a8542852b0e9c19142738ae219942b74261899a088212fc331094d072e02a81ca844b00444ef421f88de131210dc06509cd07be54084a281d3148407440dd85fa03720f5c3711745079e2638a6a81db1a0c07641e58d6a2f0a0f1c2610846097a0f0c6b9149507761b98514838b01743c941c3852e09aa0dfc05d0ee90476361811c81930fac06441bd87de2f2a04cc3cf013106e602e8bbe8313017c4c5416f8d0a2eba0b6c3f70b0905ae03087fa82d316c42bb4167870211120b2c0610f15056e361891c8127184c049414d8c3223320a2c467087104fe1be817a8277149c07e411d80ca1292076c4c7113d03ae190832507820d0a074c6670cda148c17f40e786ae0c82071c60b0fa1038618582ec81bf0bf439940dd8e0e1cca06dc30d07da08dc17640c98f4218c43f7402f8cc6081c104841701921b1407180db005e061c0c480eb0f82037c06e86410c8a187454d80e7154e0ed43e3894f27d203843f786b30f590386104820d040e2604380871301c22a8a073c2070412038c06d802f0312061c06480df01ba1704322864101ce082c501836d041a26043fb86c503fa03a435981450cf62a643778273014a01bc6e284bd104223946dd83870239037e20f866b0f061f4420040dd840e082407180eb0f82039c06d802f030e082c0c48a030b4208344c087f701921b1433181fd082e03b41fc83d7151e053406e8aa70f8e254448685190a3e2a6455186d70379037606480e70fee038c06d802f030e0624103820b0412280c2d080ed07f203ac3e083d515260f5c547814d027e22541c383fd041a2604362866303fa10a420b80df120e4fa409d8a9902b609cc37486ef154603740b58701068e2a2a0adc06f053d04ee06f86c5040e082437386db0de604ec551414d840e082420f866b0bf217dc5538a99028a1f4209dc209041a081c4c08429082e05ac3988a8b0e0208dc0e182ee81db081c10480e301d61f0407380db005e061c10581891406168410689810fee03243628663082e03b4498813b04e60ec4180813f0c9617e42fb8aa715321b9c55187310e0205143f7413f92a61b1410381fd041219643e380df154d04ee104820d040e26040fe813b0cb2146428f8a990dd62a8a09dc207041204ea076c0e701c6036c0178187040e082c104818914060db410689810fee03240fe811d04e603b409dc5f90bee2a9c3798a9881db038c104820701b600bc0c481fd01ce1fdc0c3820d1302082c501836d023a09cc06480ed027e2a9a08ec3b106023522076c0e701c6036c0178187040e082c104818914060db42d0820d13021fdc06486c503fa0ed43e38d4912a20c24180890d154609cc28c86eb153103ae07380e301b600bc0c38207041608240c48a0306da168410689810fee032436281fd0f2a187c1ed80eb154e17e41da87c712a2254c4868d490a32147c1808a9915461bac13940eb805e0f6c06d861f0f2a039c0718187040e082c104818914060db410689810fee03240fe80eb0bee2a6437386f3154609cc18483b1265903ae06480e301b600bc0c3818901be0f6c30f879501ce081c1058209140616843fb86f681bf082410682071302146428f8a990dce2a8a017c0e701c6036c312836d0b421fdc064820d03fa08240a68621030a26240768aef0612147c0178ab501be06fc2fc85f702b61bcc57240df8412036c071814d030a00bc55a820d131203b4577862101ce18942d087f701921b1421281fd0852009c0168aad01be056c36e86f315ca17dc10f868b0275037e06d80e3029a06141048625041a26240168aad004e00bc55a80ed15de147c184862101ce0db42d087f701921b1421281fd085217e410f865902ce1a2c6a4826507720864569402f841a082406d80e3029a06144c486250192037c2fc85f70bea056c5728ae90db603ac016802f155903ae06480e301b6037c2fc815b029a061410485f715ca1b6c20f866b0fa217d4574820d131203b457780e70c4a1b1407580a7015a02bc5618ae702ca1eba017c20915ca08344c4802f023a4ce457140eb841a08244c4851f06120db42d086710cd603ac4118cc1286a24bc0b78ea302061a342b9843d15c504761068209131219c433a8027005e4bc457140df841a082406d80e3029a06144c480ed15de147c184862101ce18941b685a10fee0324362842503fa107c3358429038a037410f8659155a1c043458813023a056c3e886b301be009c09d40df81be03aa0b3c0e701c6036c31285a1041a08240a68185131203b4577851f0fee18840fe865910260324362821f0d160db40e28aad061207841ef83dd01d62b0c0b380271651047607385a103fa036c31087f7121a25441b680e301921b1433182070412105c1de87c7044a1e0c3f787c081db083410480db01c605340c289890c42039c312836d0b421fdc06486c50cc6081c0fe841703ca047455681690cb2241c4868813108623844a881b9156a0c040768ae50dce05b40ad935b0f061e1c45d87c107be1fbc38a8ac2837307941068209131218941b685a10d8a109420f84290dd2056c4888ad304320d0c081816f004e00bc13286a315c503b61068209131219c433a830100de03b425f8027005e10c457186a3090d05b60f286c504121bac373935b0f8e056a0b4c0db01c6) (q (ReplayFast.packedGroup 6 0x46c087c53f0a8a043a0cfc3231dee3d040cf8787034e06943fc80028f0f080c10081fd040a07fc2a185410ece046c2d1896314061e1c41c86390c2203d4110419f86462fac0cf85410c261fee4138469267d1fe61018201040a07fc5018035130117261b985c88f0f080c1008a19143e1e1c51047f7800e5172388c1fd095e12cc78f87111e691fd671d883b1ae50ece1b783b2877f0dbc25583bf25b10f8e33c805707c62f923f9c34b06720c82350c6a104d51f7e0038171174d1f76094812f0c26075a379c383064517262d4940685cb0b9437945c58b8a1f742e385c924311f7691185cb242517168c691890b8a461a3edc7db22f645d42e291728fb747042e585c923791f6600b934482b3162c1ab81588faf0d543b847d3a7d222a23e5c7cb23b647742a590fe8f971f2ca0291008f97154c2a491e88f930c5404682c88f8706a41f783248f8314c43a147bf8c321f423dec61303a91eee30b81d68f73045c0ea47b7863a03f2188c3ed0622028a3dac507259d0e1e35c83868f63181c2d1862d04411e9625784928f3b115422985a313cd1e6e16682d323cd1e663a5909089e31d2487143d18a0213c204ac09502422912153c3d100ca0a9a112c68b04490d06009834089571b0425540dd8a2203720f3c6b503cd1e5e0058e82894b018c25244f180c613c2253c061094d1e4e16790e28f1701641a346f385ba028a175c6f3252e0bac18d8b1485c313fc23141c5838a0b8237bc6810ded0b8602e82e084bf017c280825e8ef31404231472f8e9244ea252c6bf094913c635f84f086b322941c9410f8402080c08742e986b20ba411e451b8a3611ac9e7872e8d5b1ab418d87408d2b1c1c34a44a78d6e0ab41cd828886db171c24a42eb8a1634ec4f582eb094e117c2d2836d090d1dde29784868eeb0b3486a474d86320972127c24f04551d16257829117091cfe00d90108e7712bc82e43db87b6084a39cc2930467084c119826a8cb30b3c32c4625918e237431247318b0e16448ae425f88be097c231470f8fe21c3a12fc1890a02097c58c472b8e92412238dc2a9045d1c5e360828a8e1f271c62f824d186e08ec116830b07da0444051470b8a162ea2312c4ad0c491bde9f9824f045a2b6411546f38a160bac58b89ea84c31afc13043478d760d1a376c4ad26c51bae9048747240d1b968ae874722b51b862a486dd8b8e49d236dc5c7095a49d236cc5911a751b5e30c86fa8da71d2485446d18b221dba367c0f701451aa626e8cea8d4701b456b46a192861b4a268c4af210d0fee26883fa8d3f0cb42a984408d1b121c22f4659852609aa220c4af0881195692b8be28ca3483c33e920a8c9f437c33e90da8c972bdc9c04649895a18a2322c2911771142628484fb0441190e2c6850908c5190623284368c5721bc314d39324fa189679484368327124c4278192894b17ac25243858cf21f941c287a50a0e13e43e582208c471d248c246218e92433230fc299097216160da85850875186e207843a87c31d2484b426187c217842ec8260894f34ec28582eb13d64a5c274804508bd0f8625383e1094911f62bf847d08c118161f682ec8c0714040c48a7e8c0315fc23045ff8b8e49ea2fdc73f0dfe0c7418d804c8bf312cc934942f092517de3a491908beb19e42e945dd83c2101439d874489d713ac33f86832491174e1c092e302da1eba2dfc5bf0d0a19f48e645c3a2ce19f48b1410d8402080c08645c1a3de19f48f645bfa39e1a0492445a1a22219f4887459fa46619f491b444188824a2a2ccd1cf0d0646e22cac29704d916169ba80788afb19f48464579a33619f48ce4577a47619f491f457189720a6403c456f8e92451434391288a3f090c5f143d18cf205941d682230bd62fc41e887ac8a3b20ac94545198e92418228bc1d1078a0f3c1444515863204ea153c6850cf217ac0b283ad094a0a9c4434513809221040274505862e4cda273c4e7239913f69df893089e317ac25344ef852621bc4449257042513ae913867d2449139e34392248683095c1a0822889af0c9c10a44cd8cf22a22170c67905c233745ed88810eed131611f804889871d248d643db87b61b4a25fc86f042d10062998400897b1d248a844b18e9245e2255c3a9051112663a490f6891b1d248a244858e923ffa23dc749205111b63a4912888971d248d944458e9246e209fc13f00991106580843a887b027c024440f9986230a204c30f0145101633c87e5150e07821f9c3f303ed100e8648749218d100685b874921650ff685c87492175027e0bb817b0b66013204dc09b013e185c0ea43fb89ae08821fcc62f288d0fde12182411fb9098602c8261044213dc25143f58cf20e7c19283ed05150f8e1ca83c905110f8627e826087bf0824106809a87bb085c36a83db921621aa1ecc343075229ba1eac35726f10efe1f68030877b1f9475743bb8cf213e439c871d0f361bea1dbc58d0a190ece1f280a284c3130c13043b1878a07521c8c57d057214fa1c7c65b0cba15ca1c5c6670cda15ca1c3c7e50f490e1633c871d0dc21e921c0c63303e90df61b9817a86cb14fc1b2854286db13e439c8b1686d3082c104812886cb181c2b942bd87ea1fba15ac2bd056a028a1afc5c709250d1e27f84a714f2128a198c69b0edd0ca61aa8320861311ec2c08460860b0ea419143018c0e) (ReplayFast.packedGroup 6 0xffc30c86e903ae28dc0c0868f0e6a1f4c1c943c7840607fc08f8a3d03fa01d41008a03040a25940a3818d14560f1c1448627079e0dd41b7851b0f4e177e30c87d48a37080c10081ff140605340f6ca3b034e07b21e3c20503fe080c4b2830f0402280c36086bd04ea05345128a3b0f123eac36686c9145e28dc2958740831b0a2c14186790d6e0c541e787c901460dbc4fe4147840608040ff8a03082a0fb41f283f1144e0a2c38b8a2b147a1adc35e814d14761e247da87090e0a28c49c38a36823f01d40a383c7023e104420a8a5507da0f941f8818d107507b63c48fba831b194c10081ff004e018402b805d031a01042ae813b01fa1c8c333852b03ae2f7c5458aa315322a3c55486910e0a3dd46ec84b30a35063608186530c9a101c100820503fe260408b81191c62075c4d089a9135a185c30c81ed134e26c43d48f7f0ebe378c2578559271e1f1208fc075028e0f1c100820503fe177c0c68981022e047c13b83228b8b1b1c3c78faa823f051c10283c703fe08040c68981022e017402b8061000e0dcc3b985c50452095408f45c5840a07fc0a383c7133a08044c08117134205c41b985c50d9e1b5c38880211c360a646cd47119b4a0a6473f46d78d6e0a141e282d103ae0c6c30b86d68b8b07fc102899b065f0844367418d831a015c02e855d008601040fe8147078e0dcc10081ff06460cf408b833f01462f7c5458aa3062a0c3c3488a8d050a19e435b86ab1db6373c14c8f92831b015c02e855d008601040308065028e0f1c0b88007020610342058407040207fc01382770752063418f8bdf15162a8c546832f152106360ff811702320f141148e3103ae185c2288541031a1b3c388875b04222c8c59085c516491d6e5aa8b570b8a2d4a388cb31165a2cd42e2c4330b891b3e73080211be906365a88b2b163e06345bb466f862a0c3c143462785160a2418783cf0145177e03a883b028d0cbe1088691065e092c43e88a087d3045c19143c782e20fbc09981f303f618cc03083a70646045c0d7414786e607f408d814707de07740a4865d0b6a07ec0fb83c700ba0e9c697832300620a221e3c6c10d7a1fbc3b441478236051c1e383e9008611822aec5310f6d109e09d845c87d3080410281ff1302000c309806100ae074a1e3c20503fe002c0048005007600d43fc899b01262f5c309899d136211a4091810f078a129c4d0882109ba08444d386cd1dc1051e08d820503fe051c0058035062626a21c4c20503fe185c30689a7135a0d8621985351e950c4e29f81a0831f046c0e9860d0a79051e08d820503fe231429f800300ca018402b814708ca010c5ef89a903a2074c1e583c507a618344d089a30c4e26c44d6875f0f1e3eea0a3c201040a07fc0a3866703a6260454e852b08a206820a3c40b040207fc013818f034210c49878b5b03d2059c0a386170c2a1edc5ef8aa5154e2a8c3ac8932834306847a58e490aa63e320d0c1a11c82152c7ae41a18a8e152472b418f840208140ff89a9153a03f420e81d0831b08443ed417580ae0aa41414147840208140ff89810006185c03081d281f30f3c051831301f1049618a822a823f0b44191410d862a0c6411440f9862a012203ac0751e561d2479d40e3879e02040e84075868a04340718e9b00ea0ce419e80f9023e051c0928bcd0a81051e101820103fa08140ff8a0312c60fbc1f480f30145047e101820103fe047c0b8853f0a8239a42ba85b9028e211c0c640f9840608040ff92651bfe0fa407c8427140503e60818203040a07fc0138117031d01d6071810d000e0c8c03a8541026204bc1e28bcd02e249941c48e6880eb043407181a106460f94003820103fa08140ff8f3b00ea150c3b28361078e03e4a2487dd130205d40b880a31cd203cc1c4c0211bfd03e60818203040a07fc01380f90232063e4b2807b0fe903e6003820103fa08140ff8129130205d4367407586460e0c74d820103fe16e40c78845102e01d46ff866f0bbe157410181fd040a07fc1e28119075e259407c83888bbf001c2ef466f9d3607fc10083230706063c422881700ea37fc00394490bbf04a4213c171004239a203ac0070402081493280031b72017c03a87111e4906861918007037a0fa42a1853f24ca19bca2481710251038e086800701c60c8c5f58ef70fee150c2a085611e761d943e881a106c308040ff81a702322a44553875b1549069e10181ff261628a2071c10d040607fc19e831f1e76067c2f480e31e82069c1b08125022e14fc5198a3b0eca1d6451c4361840608040ff8a03152a2a9c08f87890a7e1d9c55441a7800e4fea0cfc31f0a86150409281ad035e016c41c410f8796209a086c10f064e38ec101820103fe0d14086882d106e067c0d3853f0a8215d408d85d7028e109c734814f1405069e71d810f064e04340cf8c631b7220bc40c820103fa08140d385e70bbe175c2f48f25107a01cc03a828d095212bc2598f1f1e6a002c2ad86fb06c214b4110442787961fea0d3c19f1c76043c193810d105a20dc18f820303fe0d142a18575028e39a4631814f035a0f2c51f419f9c76043c193810d105e2124101820103fe3a6c0c685b90a8615040de811b14060f2c3de410f840207fc1918383033e3a6c0c588451056043c1d8860d084d043e71d819f034e06f408741a79c76080c10081ff1406)))) (q (q (ReplayFast.packedGroup 6 0x13cc6db848b143628643a081a5037105960a682010406081408f80cb12c6024c0a38075107206346318003001200e40cc81650a4e11720ccc201040608144b1839b0cd2117429380c3043622f4143418d8c7a118a0b2c0fd11ea0c3c141414d8402080c102811f0196258c0a3814d028e06f41008203040a047c065896301260fbc03a8123159e07e42ae829f144218f450d8315061e000c5098703140e1c8c0048fa11bb20a6477241238402080c102896301820a7446240cb828e0fbc03a81fd0196048c0cc8003000e05940e880bf078a06320ccc1470246032c0a6c0ef01ee0a7a091c003028e032c0fe807507de065c0c680bf061e001c00280fd0cce043c19140cb8126051c08f8075040608140658275033225e409188c524ca002c0a64123828e047c1018205033206f4001800b000e048c30982a48333066430682798246000a13ac075023e051c1f780cb040608140498003001600140b28199029a25e20b2c1f90cb6048a0a6c203040a25a40b28197029a25bc410897f09ba1e3c4b986cd1f55032e0a383ef023e07f4065800503d9032e049814707de047c03a81fd019607b2111c48b1efd07b6024837101f1032e1018205079e2f3c4bc8009000e11a45f882c903a2026430c8223062e065c4b9897f12f617144b74093828e0fbc08f807503fa1adc0f68d1305160a2418582ad01460dd41b7837104ea09e404980cb000e0122065cbcf040608144bc897d12da02644138973023a196c30981fb12ee032c3ae897509163de2049c11f040608140a383ef00ea07b468986b705160a24156830b03fa028c1b8827504f22f3c0a7883b0092002c04982a58a7a06844bb4279817e23d4333865f104e1f7c0fd42758616080c100820512c602fc420827483db01d435b8147023e080c10081fd040a07b415682af054a0ecc16a827912c50b560cb8517025f5124003812e84f3051c03a81ed054a09e40de829f01820a9e001829d8072117213cc3a700e909d641c842683db01d435b86c5028e0fbc08f840d0816101c101820103fa009c143827504f202fc0f68a07053e129c1d980a314160dd41b88a1d140a084414e888f10f6092c349893b141d0a7e1f781f90cbe4f6c00141ed817e0fbc0f642798d8a047c03a864d081a102c2038203040207f4102802712c625a40cb83c505a20ecc1ba837112da25f44b38211053a223c448887b129e092c488868f12fe25ec30c86e708d216740eb427584060804102830f05b6258c0f6c19703f220ec32d83b0828f047c03a8203040a07fc4b2814703da1adc33782750d8a080c08f820103fe280c1e2820512ca01d40fe82d107660dd41b88a291472288c13c8a2504e20aac513829f054e1a2c349868f048628b451b884113ee1ba494b81a71e290a9e10181ff147228a436286530c9a102c1538a3b034e24449d0877c854f080c10081ff140618640eb82230fa10a7e10181ff147228a436286570c9a10342058027053e092c43c887b273e24a4488890f14761ba451b429f840607fc51c868f146e1ba40d38eea84f3080c10081ff14060f1410289650c9a10342058407004e084414e888f112221ec4a7824b12221a4c51d8a2d0c3200e49aa81d684eb1b14101811f040207fc50183c5040a2594206840b080e07f4013806901de03dc04682d1076628941b88a2902de0a7c511888f042221ec6fa8023048d07b6101811f040207fc5018147078a177c101811f040207fc5018147078a01d451d827503da28bc30b83a703ad07b608f814703fe080c51d82750402280c1e2820512ca07f40f68a25062a1f2416883b313fa0dd40d386871f4a377425c8f5c83db047c0a381ff040628ec0f6820114060f14102896500ea07f414686cd050e0c3c16883b306ea069c7d24275840608040ff8a03078a08144b281fd010e03dc047808d05a20ecc5178a2506e228a411486cd1446084477041ed823e07fc1018a3b0402280c1e2820512ca01d40fe86790d861af413c827f144a289c0f68a2f0d9a3dc47d0827501de03dc70d82d107660b541ba8371034e08e478a42759baa12bc7a9800b08ae4d54a2441ed8a56023c30b84de828f01d408f8147040a07fc10189650402280c0fe8a2b031a07b41ac82a7029a28ec1b386bd04ea1fbc512865f0c62510451a8a370f1e1b247d54367823e07fc10183590402280c153814d147628ac03a8147040a25940fe862706ea0dbc0d3878d1f750a9e1ac8075023e051c10281ff040625941008a0303fa1b041448627051a0f3c04687c906ea0dbc1b889fd14461f642ef820303fe28e436087830402280c329864d0816101c1028a3b034e1eb449a8ddd1eba2f343498ba5054e3de21acc1ed040a047c0ff820312ca07f403a82011406051c0c6830f1456194c326840b080e1b1435b8d130512189c1ba836f06e228e451183590f060e4c51d81a7126a1a2c349868f145a28dc01c871516050d660ff8203145228e41008a030ca619341ac8a3b12222534993836686b30f3c3df41ed840a047c0ff820312ca07f403a82011406051c5158a3d078e1adc68982890c4e0f3c1ba836f06e228e45148a2306b21efc0ff820306ea0dbc0f64359840608040ff8a03079e1b14515864d080e0ffc3c1839314761ea44888bcd128e06041ac4393840608040ff8a03079e1b1432b840d080e) (q (ReplayFast.packedGroup 6 0x184c5ad853d26ce4d540d080ff03a9023e0238beb007a010401a828d0452010c040804700ea07fc4138a450cce184c5ad81e9034a066c02d80ff044606e421981d4807b020408d8373040a07fc01e899f0232023a04cc19d0005023e1f681ff040a26ac0fe8827148a2eac18880a30c2618644d389ad135e0c2c4d4853d13621b1c08f403d8102046c0238075040a07fc0718099134a00f40474099904e184c522846516b60262071c3cf078a267413489a2813307fc10289ab104e2eac30989a90a7a0e22047c1ff040a046c4d581810c9a101c3239355134609a4001899d00c606741e78099135a209c4d386130c3226a429e89b10a6a1e3c6e48f670ba212cc47e89470f8d0206631804781c64f440718047010220ec10281ff03a20f3c0d2899c8103011c071808100ea099c101820503fe2594512808d01e60f3c0e892a7057d011e0718081040608140ff828d008e0f2c047896501de20ec0e8408f8796045c3dc81d10c2e110a023c0e327a2038c13c808f01c603d40e781a5008d03d6309808f01c608140ff811b031e06944d489ab0006002c01e83891349023e071808100ea080c10281ff12ca28a407980f5145609a451383ed0186023c09786130c2e28cc0918a2e825f038c13c412383fe080c1e98a3b0d9a052c4a3894f11fa238413c84a903fe080c1e98a3b1462195c3268647039e18342508a3509161e3c72385cd0a9212ea047c1ff040628c4102896503fa023c5e681d7014628bc2508a350c320dd424581a71ef103d61e2809281c7020403a820303fa08140ff805301c603d44b280f30176289c1348a2b078a0ecc04940f581c60a34040805f00a6000403a81ff06e6048c07980f50176010402182d1025e06e410d81d103a60f2c309822908a207540f4843304472d841348b4084370204091837301e60b441f441e99b7e0a4476741d596ce09a45a341b9968609a45b1414785260a5c6d741238102038c029804702330f1409140478ca619342058407040a07fc0e881d70206045c08c86170c3226844d489a713621b343af814b129a4bec47983350ab20844219899b008e2692071c08100a601d4101820503fe038c4b2899d079e051a071c08100be014c000807504ce080c0fe81ff01e602f40dc83cf1b1a038ca2182bf1c62075c0f586850c320b4405183f10f5207545188a2f146a28ec515878f044507560208117045906e604080bd040607fc51281658086117a097c61703a6136c08c81e882470f2c191408180ea07fc097808102ca00d40208043024605c408b8119045206e403d81d516562cc410d8451165a10cc70280211cdd086e295808f083a03f20eac6cf0522366c0108da4837304bc0b281a5806a000a091c12f02ca00d409181d103a6107433380fc82cb04bc10281ff02ca069408d81d103a626ac1e983cb0c2618344d889a11352063c4d6875f0a6a3e320d2c165040a07fc040899d025e0dcc03a8267000e05c408b81190372036c4cf826913460f1416881d70436185c4d34165840a07fc0b289a701064f420b2c005040a07fc040899d025e0dcc03a81a513460f14168831f1342075408d83b113560594309860d133e26a429e89ad043614d44cd822904223b620eac1ff040a06944d1807504ce0c7c097837305a202040028171023207544cf81b9043708140ff89a90952011c12889a508a210cc70282cd1df106e60ff8205134206e44ce41d583fe08144d0899d01b606e60dc899a834b0204002820503fe2674097807504ce09a44cf80db133601342d981a502e2045c4d081b984520cba0d2c1ff040a099c4ce8269133e0fb41b9811b02f6059420e819986a60bb20b2c1ff040a26ac254899d03fa0c440ea89af0c26183430c86cb135214f44d6811f8df614d47c3408180ea04bc1e7811f028e02049e8414d9e160b3470d414784ce19342058407040a07fc0e88bcd03ae040c08b8119135a18644d089a913621d7c0a689a307ca0ebc3c18146829b1d7c326840b080e1e3c0a3c3330f8904be101820503fe2594097811f879e023408f866703ad04be10281ff0406259403a82670cae103420583ff0c8e07f40138a25025e28ac1348a2701b60fb418782f305da288c38082310692028c1e983cb147628a4108824710f62704748895b12520e343f08303147a1c5451b412f83fe080c1028965078a0c7c0498087024701ec001411f811a23d2065c269144d024e09781d0811f023c3dd4075840608140ff8075023e024c000806500c2015c02e80cb024625940a385270276030c47a841d03a2075c3ee82b70d7a0c7c142414783fe080c0008a3108be07fc101820512ca157451b804510822e9c20e8a25179a075c51a86170c3228bc37d848b0d963dc2091c0cb00ea024c02e805700c20194000811f040608141f78acf03f2196c32f86330c7a512c0eb9449083a0f4c07e897f0f52012c4bc897512de1e3c7078f7f091625ca065c0750126017402b806100ca047c1018201040a07fc501896307de2b3c0fc855d1442196c32f86330c7a286c07e944d1432284c381830f0e463dd42458a1108ea136a049c11f00ea195c20683ff0c8e080c1008205028e024c0658963029a059405380ef017e030407980f5155e23140918a090436284c0058039006e1d9c26e8a0f140a2884508870905ae226c44b88cf124a) (ReplayFast.packedGroup 6 0x2602022c03d040207fc5478043014e195c1ff86470e121f8c4ae88e909e9010e01b803d00ea195c2068201040a07fc0138043008a26045ef80410aba2a2c551869100fa2a6c09d80c3062a2a3c546807f10f624a46db873505a60a5c6cd407f881a102c124824b059a0a446cd407d8d2208140ff82011302099c32b865300fa2aa41f881b701ba36dc5478701061e0bca03ec6910cae10341ff86470e061ccc49289550fc5011601b814907de07ec41c818c808700dc022804307de052431e81fa808700dc01e8201040a07fc4c08bdf00822a2c02180478d161a4c55285b5117d010e100803d03fe00dc102898100822a2c07b804317be0114002807504ce009c03f82310c0a2a3c16682cf1c2a38840408737029a08040ff820513021034205804710f6092c149807c81031aac35786790ec61c7a023ce21040207fc32b83ff0c8e256c49480df008d01fe10081ff1516195c329840d081609240c1887e808f2a8c389807e808b00dc01e8201040a07fc0228165008d01fe3f18aa880fb4f9c5464047930220e44c940458aea118a01bc203007a08040ff8a03008e0fbc02281f300ea00dc0b681fb0cbe18f499f82010406284c510820512c6157407e88f514360c641878a070e061c8c6ec8291052e3b947d0807b8d0a08aa022c075007a011c100820303fe280c41c8037040a258c0018045140e0c5403e813b10821172022c203040200f40ff8a0300ea011c01b8003040a258c03d80450a5e281403f855d01fa286c1878a0904d2283470f863f0c7a0c7c51087231426282c086870304223b9203fc2010406081401e896300f601140ff8a0300ea011c01b800307de099c07b8c6300fe01640fc8a110c6618f450c8a130916382c04081991411020616582cd04723bfa03dc203040200f40ff8a0300ea011c41c80370006099c02780db141209a45068e1f0c7a117201bc201040608144b182670cae194c0138009000a00dc01c855d140a283c50d86910102281c0a3807b01fe0a446e7867d0d5502062ae8a1b0d220b0c36281b7060d011e1008203007a08144b181ff1406030405c8047029e0a9a023c03d0402080c0ff8a03040a258c06080bf141202e407983ef00ea07f40238a0704d2283404080a3072e000c0de829c81030804101803d06de282c0238a0706e22814108820512c607fc50180b90692026400140478402080c102803d12c603bc03a8267008e106c0414047807a080410181ff140608144b180f307de07f42e780a2807b011c01e83ef03fa024c1b783cb0146023c07980cb032a000c01e83ef01260f2c0fe836f0146023c18e80f301ea0c54040804700ea080c004800708d2291432d861903f61bec1a980e2819707e432d81d6811f0464040803d0796080c1028075063e0fbc0fe836f0146032c07c808e82330f2c1b7800918a1045e0ca81f881270204023803d269a024c19140e380f6291c5268a5301c62942065c30d0091024e0cb80928133002476280251cc1023e4b5896904d225ba041c423057e00240f54081808e00f40418081032e0c8a041c11711ee0772040c03d07de052402381f70cb6074c08b934d03ad01ee0a38ee105223752023c03d008e05241f7807b24ca07ea03dc03d008e05241f7865d06fa071c93281f2808f0014931804700f64f42023c005007a0fbc03a8267040607f410281ed009225a41b880db12d609a44b7819705a22b3c0fc8003063618cc31e808300b225ec391897912ea25cc383848b1ee900f6040820503fe080c01e8965008e01d4133808f001207ac0658a25062a0b44091820303fe00f4047800900ea099c0f5820512ca032c512831503fa0f3c05183f1147a0b445158815008e093404c8a350f2a0d6c5da8f19004a3a32065c08f001207fc101803d008e01d4133811f26aa28ac08c80ca823f0a34047800900ea099c0f5820503fe080c01e896503fa08a41e580f5144e09a4974408f808e023c1e58bea823304bc06d408f80ea011c01e81ff0406099c08c811f144a023c9aa8075008e00f40ff820304ce046408f8a25011e08144b281fd145609a451380f506e2048e0918a2d108204be04c937682471194027411f879e0afa047c1ff040608144b28037144600e45168007001600040fe8027028e07a408f81cd078a0f2c51581b1145209a41088a271c6a03fc0618a370a62023c51987b108b9023e10281ff040625942198549145e3b642f3808e823f080c0ff820512ca00e4516800708d2291408f4119840a07fc101803d12ca01d420e8315061e28945138269145604640058007007211a40f48a45145a047e3098a2f086628ca08cd355008d00f601e8047000e4d541f4803c81ff10342058691060e13f412540f587da1022047c52b09b500f604092d5007a010c02080350102011c03a826701ea03fc047810d045208b4342944281ff046c3098827083a000c02d8426811f03d4047803d008600d4040804700ea099c07f8b5b17d6291207fc11b03fe03fc41383cf1662026429e81a081ff046c30b860d039a14f407f8315057d03fe0ff8b3316562cb459a8361166103d6047803d01020dcc023807503fa07fc1e588f7148a05ec1a7831f06a6028c5d68315061e0c7459d8b2d164e2cdc37d80e38d8e0532047c03d008600d4040811b008e01d40ff808f0796043c5228bab0cce))) (q (ReplayFast.packedGroup 6 0x105c0ab82c501c2014c0a48a6081c3051c0978125017e038410e816481c3105c0708147025e049407c8165a5ae388c0118f1081f302fc20f842902ae0b14007820b041a012433886750cf21a1c340822701f22b4499b83210ece1c7a0abc0bf028e053e08c812f8cc6107c3358417025d051e09280bf083e10a40b28147029e02fc14686710cc6083410382090cea003c02a9263013a072c0d48e0102ae38320b2c125017e0a343388663041a081c104841f0cea10a40118f011dea3c440a682c5001e015404e8165039505a62b6845682cb06a40abc4a91791053e162814d8d62514a0a4c20d040e142c0674147841a081c214841705de388c0a2c05b019903e605f800f0ce2198c1068675041619ec07c86870d02087402980490a1a1a32092c0bf0cc6107c3358429082e0514092805300b60b14a2986b3025f0ebc2f9802e824b049438086630cea04ba0a2c1250852105c38082ef0cc608341038675019a04be2868dfb004a333c6f641258cc61c0433a80a70a1a333c06d41198d66514a07cc0bf083e10a4a29867b058a1a1c53440bf841a082420f842905820afc05d80330d06004405f4033817610a420f82bf058208341048119006602fe04e805525de0432019c429083e0afc01980bf001a0b0433886630cd610842f6858706c902fe214841f05820afc21080c08143085c437886b24fa497c05f8494806710a420f82bf001a001407c8069051a19c433a84870142049401984671ada35f46b0812f065a364a097c001041a081c10b886f10d649f492f826d04d60e0c165802f019a16e411280b5092900ce212842904ca361c7278edd0ce21094104841f0cd6082c2b9834300663e6208cc0f9017610a420f82bf00d20b043388425041a082433a866b041619f43c08119013a00140068265090e15cc1a180a1025e3b747cc8d871c9e00ce196855314ba00cc217412f884a107c1a182090416119c6b68d931ac2051c1968c8f0d2610ba092cf3108ce35d208cc429083e0b0407c82bf051a109410682070412105c105800100a6047c0978f3d1c0204640958e3d0686052208cc67d1e620834105854502320494437804b272605146ba412f851a10a420f82bf01f20b0433e800100a6047c33882090cd6082c0978e17029a04ac2a28569024a048a0a6cf990ce210941068207083e19ac2b983431c9e0526196855316aa02a44e4412f851a10a420f82bf01f20b0433e800100a6047c3388425041a082433a820b025e15140958343027605242438049047e084c435814ba4be1bcc1364149884a107c1a186710f020834214820b009609940a3801b1b25051e2a98d61048a119c5dd875d17a504ee71385531bd104be000828d01f210a420f82c10cfa0afc02a8053023e049408686ef0cc619d4335845f0a1a048c2f78386824b19c410686750416119424384c50aa1048e2c38460823f37dc011811f0ffa3b1a08fc0211cc503e605d8429083e0afc160828d01f2014c07fc0ff1c0d0466338866b042e03d42b940ff80463bec01087fd1ce103e67a38f21041a081c104809d000a003407f867b0d661ac4060810d1eb216e40d4838304da222493e849509ca13b407c410d8cc619ac2f980c081ff390c6bc8ed10ce21094104841f0cd610a4105867d1ebe15cc1a182651e9e0cb4122842e81f3033c70340e38cc6081c104866b035606a41d685ec81b7008c0108e648197036c065894901c5036e21886750cd6032c55580db01c6019420f84290de24f4416440db81c6036c24b80f90196038c218867516261b0c4ee40f981c6032c03293b481eb0c9c1b440e3819610c406fc6750cd631bc26c40db819600bc13b93b5019610c433a866b1556107c21482c90de22522065c429083e021415f82c50dbe514a062c01b004635ba061c20d0416012a060c02f0ce2198c103841f0cea105c0604085810a4ed2060c1cb075d02ee20f842901760b0205fc26d0b720e0c01740bb8de21b7c33d409f8aca159c11040998b5a05a4239837b0fb1024e1f583ae811f11d423982628107183c2b640818d0e005c12a812500a101fe2579274808b01140bd407d86aa011a03ac7cf0faa17543088540808f08ec186823c808b16a42d7853e8087169c1bd40418d024ef201ec5a30c22088201dc05500b217ca01bc3ef02ae07d201ac0370086010401a803d0076000c06280c709d2118a01ec03d006e010c020803504020814022800b000e011a022c04107de00dc1b981490086081401e820100ea00d493280a70cae194c32683ff0c8e000c026809f018a031c02d805f008a040c4c284e9131e07dc16789930cb6197c319863f132a26643f1895912ba4c7447484f30916263470784db132210c429a8554806b00d405c8002808f046c0ee85af06262642022c3ef014e10341ff86470402081406280c700b602e44c281f7131e18fc4cc870905b222644ae87e28083010c01e8201040a07fc4c087f9008202ec0014041840200f40ff8037040a26040208a8b17be011c022895b007a08040ff8a8f006e08144c0804115162f7c03a86570ca6103420583ff0c8e009c03e893d0ef62a9423588d1277e092416787e30ec62aa203ed3d908d501160ff8201007a00dc02187f917be08144c080411516194c205932700fa2a6c0228aa90ec62a94349877a80fb08040ff820527f2) (q (ReplayFast.packedGroup 6 0x38472f80290066109420f8343024e398c19386630cd60a3414882991cd63a0405480651cea041c10a886f24fa336474783a9005e16e42f7848f0ac612bc738410781c2398c106820b047e01246b382451cf619f445940a981c212ac054403380520384212841f00660d0c0e98750820b0384103820902d606a473580db8706191205dc23b1cc900ce07080bb006600b4070820d0412036c72f81b51322154c1028e7081b703840b580bf0056086a05dc02d01c20834104820b0f2238bc05d898f12ea041c4f640bb81c200b43c88e2f00d2083410382090cea19ac06d80bb036a26ec72f807113c6081426d849703fd036e016820d041226443c880bb81c238bc2a585531cee39c429f8459113900ce3c88e2e805b038406c8d67005a001c3a8802d0052151407080d91ace001c193820d04161e5c7388049009608fc2328115006502b63c88e6281531d1c747403381c207b2016c0e101b2359c0148425083e0d0c3f880da8057081c1048200805303843388207041219ac2148417005239c409680bb1bda00b40158da709723a04019820f0d0a02a411782ab06d215cc082806d01b22a7440680ad05da2b2a082c0e10ce219ac717857303e902a607086710cd6004c0048e2f0ae6359c06c81f4806703847318033017607ca019c0e10056369c016812d005219c4104866b1c5e15cc19686a303e900ae014802d006612a4070812d1ce2083410481e900b20294717819703720a347318d67065a4d94015886e806712a40708e71041a082473a84af095a369c74080a502de0abc019402d81c202ec6f6812d005219c410386750cd600b41088e2f0ae607d408284d909b605bc731832d01522d52108c0bb01c207ce0f98dec805b038405d8ded005a07ce1b481d3800e080a016c12d01c200a473886710cd6082c717857303ea041421d80cb118e21c40e98da700b20f7c0cb80051cc6359c1968cbd005a29720e9c0e11c5e04b4338866b005215cc0fa80bb1bda081c06c80db0152074c40640bb825a038401486710cea19ac05d806903e638bc2b98211020a062426d41058412082c6428afd020a29ca10dc7491ced084607080291ce204b405d81f31c5e19c4335857303ea082420f8417095e12e4036806f1cea3a0456b8ab9065a398c15587491cee091c21692da83e70384738820d040e0da400080cf09ca07cc25781891ce907ce070843b1186235c0c484911ce904b607080291ce2082410585450aa604b471740bb81c2369c0f480531c5e065c731832d031202ea0ecc09d034f032c1ef4197801e021205dc0e1005207a471786710cd615cc738855303ea014c10682090416297405d80f9017e0214052800f000a12a47318d67005a29ea05dc0e11cea00a473881e91c5e154c338866b0ae60834104841f04163a3c3e881d90f663a0405d80c1017e16e40d340bb81c205bc7318053041a081c0df82af1cca0f7c00281971acd00a6070820d041207cc71782051bda00a46d3801100a6086c04e83df1cc612a426a80bb051a0cb474080f91d1e1ecc1ee41fb840e0824108402980d2088c0708069048207cc717820d0412082c72f81b5130e282c01481fa848f179c0c1424181c208146f687491cee07cc717841f0852105c1968e630646088c3438017045e23141d780bf058a17942638660844703846d387491cee0c8c1c181f31c5e107c214816b1cd608747318687002e08bc05f82c50bce018c0f2421d98e20a449d5421b802208241068ee30d0e08bc6f580be8423016c0d440f980ba03e2102c0e1041608343cb82038036359a100c5e703ff018c0d541fb8f2e359a0fac20d0412082c4e48991020a25da0f9c01506d107b640680da83d300341b441dd841a082420f84290d063b8c16441d78ce219ac97f41cd81c2007c0e641d589fe0bd20e9c32d16a9072e0e581d187522fd20e5c0f90d8219ac2148417075212ac96c82f525ae1f943d383050dde4eca03dc2ab00f503e607c92f9040e07440e589db041a06fc33884250852082c3cb81d30012001c12e805108b20d9207cc18925f2074c1d480f883a707440e5820d040e06fc21284290416012412e821d095507460c486c10cea19ac98492f908421364340820d0412107c21484ab05920274182800d07b1072e1068207039606fc07081d1003a39920e8c01f0395073e1d48324839b00946b341cb81c2359c1068207037e00946b741bd9e0a1d2c78d41b9841a0824002809c8307081c1048182836f0a4493f40af841a081c10480af138606dc5fc806b158d06de05680b116f106c62dc8493092a139405741a7814a12a493a4085841a08241ef8085013906961068209014a027402c803283431a04127419d8cc619ac03093f50be5066e05f80a48333082410585630ed9065e21282090852082c118824104b610ba0cac0630351049696b812e81f300043318207041219ac01781a90bdd0386103820b024902de4ec8dde815f083410380e1015e03e4038899d016e26ca07cc20d040e08244c280b7130102be103820900de02bc0368a8c81c3038403680f881c3083410489b900e2263a05fc0e1017e0d5411d82190651063e39486a0831b198c10382090cd604bc2f6818380b606aa0b2cded02af00746ae4147875617a4017412586ae054207cc20704122b240568a9a81c30834103841f0852) (ReplayFast.packedGroup 6 0x946fd801d1aba06e46ce87f11bee389c34f883b1bd100ee0148663041a081c104866b00760304057807b030204ec09685f3005e03140528057005a09c4066811d803a00846ae40c58052083410380211b3a06fc0128db4814300746ba407b807604bc0c180af025e030401d8663082e01ec6d58e9d0a66015c016811d09c2062427f88770fde0284062412f815e030401d8029025a05ac6d58057005a00746b5412d841a08240cd8dba815f04ec057812f018204b41068207037e198c33585f325ba00a401281bc825b00a409684af02dd05260ce8e2b0e963842096c02902de198c33585f30052081c105812d033a37c42e58b7d026e29d2096c12d005102be09d803b0cc619d4214841702d602fc0c681490fde053c70082f30a1a02ba0a7c16b041a081c214841700b6033405082ee8293053c02d8148829f00ec0b5814e831b05ac0c6814e827700ec09d818382d600ac7a1874b1e5901ee331841f0cd6105c06d85f100f504ee0c4813a82af001ca054141804237c209dc03b00520504331866b023a13842f880290042198c20b84ff0fde02840ab40c19ec61d1c7af40b7803a35e201dc03b04ce02dc1068207027604bc7a3819d0182381a093c12712d104f6106820704122cb4546806d133904ee014803b021706240ca403b84ce02dc10682070076042c097819d027638340c6805b26ce033c06682cb04de222444193932512060c09e8d7c8307083410580091daa2f8c11f805108ca10e422c9418827b0074014413b84ce04bc05f84af028a060c248813d11ba04ec40493d28307083410384e5034e060c06985b905964ab43d241a7852200a46fb801d1aba1fc40abc0251bf5051601482070416293409b8b2c827b083410489e1183201ac57d413b84ce04bc106820709ca06dc93f8297028a198c33a850d1bee053470e41278412082c503806d1499042e01480210312218207fd2e71bf500ee05b819d00763674133820d040e06240978dc50183016c0c180cf019a16e4626403b84ce00a4331820d041219ac05280c1007602fc016818902ad02de01486630cd60e0c0178127007604f40fd80b70042367205bc383005e036c09e802b03f616e405b80ff021612bc0ce8df70f2204ec93a419d804200a20cac0211c0d02de1c1802f0b72036c09380010cc619ac01d819d027a00ac0fd814f017e0c941918671041a19d42148417041602dc6e08e071e8e0a440ca8493092a06c425984e50c0a08dc1798f5508be01240728486832b0c9c0c2c86711a502de331866b00760c9c05b802b0b7200a4148821710de49f43d2816f804238320a7c141005104f61c1802f024e00040ce86630cd600a42f9805f027a05060108e00827b00a4400838d025b0084715412787060c941aa8029040e08241c181a9024e009408241278cc619ac0178207041206a42f984e102b62fd4083c429082e06240ea41059dea3a5c1c68f1a81b700bc3318207041219ac2f881950bd902ee1038209035502b60148207041604f40a08a2e810b151493a407b823a0eba039c29104d500ce106820903b100b600281a7037100a60708e8901c210941068209083e00a40168da7006601ec02b8deb013a0f7c1a180cb00e639c203dc02901c200b46d38033064e0834104820b010a016473a80bf014a12a403d812b0a8a1d2473b81991ce21e447318a7b24ea08fc2dc8049005e112418f80ba80f703840168da7005200cc04280531bda109420f8343041e041a019c425083e30f2016c0e100f639d4019802d1bda01a40148327040e082420f86750cd610a43a387491d1e39dc07c87910332051c73582bf1cc639c426d8e5f052212bc054853a80f703840168ded00520c9c03d8e630e8e1d247478e7701f2179473580db005d02a61c18bb880f71e44019c0e1005a37b40c480e11c5e00a403483270ce2083410486750cd639d40198e710ae6136c2a984af0882278c57e8e5f00d605ac05f8c1a8067038473a80331cbe38bc2128029083e0d0c0168ded064e01ec2dc85c70b9600bc73b8e8f0706150407c85451cd64a2c417925f04da0a5c08c8e8080f7038473a80331cbe38bc2128029083e0d0c0168ded00d20c9c33a866b00f63a0426f84b324a2124c2a2851d11a501ee03d8219015202b203dc0170d0e08ac03d80be815b083410380ad037e053a056c425041a10a4105879704c502a60708017008206840e68e6480671094014841f0686005c070802d26ce37b2016c033005a00a419380e1015239c408280ac820f038400d81ec820b0384106820b0036359c0038049009602ce11f8465022902a601680e100e7066410d40338a8a00b4104820b0256001c0708202805b0384019802d015201cc10d40a981c238bc10682070412397c0da80b3130101ce20f8029084a0d0c019802d00d2038410686750cd600ac0a38e751d1e1f442768e85029a3a0426f84b30f6627a2019c6710cd600cc03982050ae502862c387d680e71e44014832701c2398c039816b020a39ac0318291014239d2039c0e11cc600a420f8033005a01a41938671041a081c33584291cbe02a410b886f10d6206c92f807300ee08147388569095e39d40838e6b057e1eac4ce8e8f030a17944de410781c202a40168e6300520c9c10b886f103601dc0198425083e0d0c1028e71095e39d409393f48153))))) (q (q (q (ReplayFast.packedGroup 6 0x3e9c7d88f991b261ca41228a4315662fbc5f6816102c6164a019c02b084a10a42c3808f08c100b601586870cea19ac2de811909bd00ae3358033040e08240168063035600ac338820b007615a40958007009100ee019802d276200cc01d8207041200b403181ab092e00a4212820d083e033c02480090686009401083291bf5012601d8033092e08340168063040e033c037402d8066062401684650092030c037404980660624037802d08ca00a4106820b00a20024003823f08be008401d8033092e062403684a91bd237dc038886f272610ec2a28541015500b60368029009200cc01d802d099e062406584a90412082c060807b0012001c0108437023e36746f488c3036a206442480790522380441083832536062c2dc8143026e361450b8459141d0306019818900dd01ee0148033005a00ec267818900da12a4214820b0a2608fc03d8021086e00946f488c71bf621c43f88071023d01ee1058429006600ec01684cf0312144c11f806d095200a40128021086e37ec46387f110e237dc07a8214809300cc0148189028100b60198189007601b433a866b09c60164016806e80830024020403380da01ec024866b0cea00ec26d84a9005200cc2a9843b003a01bc4618d7d0f0a09ea019c033009200a400e8d60816f00746be40af805208341038025003a01bc0df8d6e80f70124014801d1b2500ce024866b0cea00ec26d806d001a00cc029806f823a00a2024c675041a19ac01d84db000a082c036802d0096015c02a84d9021a0124232805300de046411f806d007612a4014811f086e231c01088711bd201c665e8e2680df19d4106866b0076136c002820b00da012c024823f08ca12a4104879106d204ac193854503ae045476a84350b0e0a84461406d805201ec6e0819d1c0e014c01d807100de01b41ef407b8cd619d401d806909b601c6085802880df037c05f406d800a02da01dc02900f606540c4807b007600a410682090416067470380f9017e02940578dc1026e0304037806d00e225a2037c20d0412082c0608a0700de258a057c07b041a082405280af1b8101ee0ce807a8167105c20f842508523aac3a48ebc80f700ec03d84a5016606246f840b3818a02cc01d807b0052083410381fd041210a420b820b01fe000402f8d4501c20494096812b024e37a417681b51322285454e8afd1596057c0ae81df096a12dc17d817c825b19c43358568824f00a41038209041604ac6f481b5142a2a7409c835515bd0496104820b0a8a02ac0958de881c31afc070820d0416179446c849f08b2012c0b240ff80f600ec35f84a3005203142148417031213fc071c2f3004a03fa06ac7d706aa19da062c03b00f601940e540b380f602cc0ce81891b3902ce03d803b00b206e4059819d085201640cb820d0412029420f82c1007600cc0c482251c2e19f42de40b3805203e408e407b80760834104807b016603146d580a5017e015c0e540c58076035406280b3084a0834104841f0852105c05f80a501c629046e640e3807619c433585732875031601d814701890356103820901a902ce01d8207041202cc09280d580c203540714125805201ec01d80b301f20502059c029017e02bc059813701810316062803a816702cc03d803b095e3a940a380c58ce2081c104866b041615a4095800126e502ce03d803b0ce219ac05984af1d4a15cc7bd943b0e923da2059c03b005202cc07c80bf018204dc057c0af02790306104820b01822842059c029007601ec0108207041237c405980c500c20eb40d440c5805202fc7008025003a37ec6ae87f1018237dc09b829102790306106820b149a01ac4b940b38052081c104820b153204dc50840af841a081c10480af153201ac4d340af841a081c104807100de2602056c7810ed101ee0c0803b0052198c212820d0412107c3358429082e082c012801d00f603e405f80a5015e02b41c1802f0bde03046da8d570fe236c419183270686001c3a880490096151405940c1870600bc2dc84af24ea15142b540af841a082405f80a500520074012820b1e4e37146be8f010fe23b54148813d026e049a056c20d041200ec03d80f9017e0294014801d004a060433a8429015a36d477a8d6f095e051414882971d8e3c3400486b30d0a010437c81250e8502b61068209007601ec07c80bf014a00a400e8671040e19ac05780cd019e0b2c27280ad095e04b46ab92af0b72171c6e58541107615ca056c2cb005200741068207041602b45f38d750922234c938843708ca014411b8b5d026e298a057c20d041200ec03d80f9017e0294014801d0cea10a400080af03421fc46ab8d75095e051417582970e86362c3598abe815f0834104803b00f603e405f80a5005200740578d571aea35b42578291028902be000803b00f603e40c0820d04160124025823f04a6119417584290002083410480bf014a109420f8417015e377c6d88dd1018221a4437890927261a5c3a784388183377c65e821501ea3682057c4af086e230446188c71212497c46b8871015e3b2c7738edd09221a5413740af8002109420f8429082e082c5f182151e7a0c9c19687dd1c7901ee0148021003a0094106820b1bf6357470687f11bee01ec0008049009608fc2328e27015e3674257869f086e37a4463836910e2135a057c00100ae069203dc0290042) (q (ReplayFast.packedGroup 6 0x21c4136826b0daa084c10b83d705f20ed43e28363284d082610482910526411a112c29105324302062c0c50095088e292872484431f9447740c5814216a407e80fb0632031210fc31d0f81086e3d686310f4d0866332866d09b506c62fe81b08423120c44e85af0095083646e880911a64a2414992b881930d5c016858b01921dc2023c32906aa011a049c7e50125082e0e78107820e0c120c8c061074e34bc0c88288836f0d5c01681b70cf5082681f82972169081e02f80de82931eac1c68148840b0164a124203811e035412a822883df197c35d81ee821711cc085420182e207ca0ffc0cf07e603420fec2d326524f7499741fb902e49c403c843b03662b120fcc1f921ee45142a4915a83f307e48788553227d07e62a5854721d907d624f84a300c617c20f9c001009507be2818a88812b0f2c04a41d983b2506a0f6c047064107a627b934083cf0cf41d241e589720a64947843a83bf160c2af80a083bb005434381d9867e030e061832083af148c29780ce83ab4054093c7492035042e33f846108be049c33f810a82a305c40a841d38b4a14fa0afc50702bd0736272818883970cfc07341bf8b220b820dec053274506e60dc92290e9648820dcc7470e92488a066c30b0582515c15f409780be025a055c05303e2033404780ab2739033602982df01e203320dbc4630ee218ec1f587190f3d05fe2c883570ede05fc4e241b18f8a4e3c2ab40e380b2038a0d5c62f0a420282085c6350215069e33f800b05fa4c9444f8ba90b46183c31a81270141048e239812281870f94117822d06e2030a0d2c4af26bd011602285af06fa4d4a0d0c8ed11ae4a5424a415b88221074176403187520c8c0188324813f4c6499d84730c6a027a05bc4ff016d00c61b7815b10422954018419f898e44fa04fc01508a61154290809e833b12e414c83dc833712b439d40858a7e16e4042419989720a644144197848608520cac58900dd06461918a71006106360309379020e0a520c5c7e50d721c7a06ec5110e0e037496084f4831311d422f4183861e03f20bec4ff093e4b5c26584c10dc6118c22f87b50b4a02820bbc3e5018505be0069262828b05148329171052e45da0b5c52901410276002805308860f3c04e4111a1721e6c8eb4047847a011c088832507820f9c0474169853212cc39483da82cb115c14d84cc82c70a5c7d1878f04d90586122864b257902ce26480b282bf13e40504037806e07e20a9c749235d053e90b85c723150526444884d0321051e8ce8293230905160a282990522460a0a2d06b0526419a0a1d07f0e9241f20a0c37902ed04f62f49379033e3bda09dc8c710e2230c92f81398522195209bc62f08c504be1488216823f4db492e8589015e0c24317811f177a175c050412d8c6618e42a1403f86ba1644230823b000600fc0968ad10d4a1dba096c5b10edd04ae0b88152824f14842408452824b18d422985210215047e29f83f90a850106002804104b24f9c026c47f0099047635f825e822b148c29681e0821b1764050402980520b92085c0290f39027e014809e807b00a401e410980520c42083c029077d041601483fa81ff00a437b40f98052142207ac0290709038e014826081c300a43c540df80520d1a06dc0290569035601482b0819700a415940c580522e7a061c0290785030601484d2817f00a44ff40bb8052087a05bc02914fd02ce01481ee806300a401840af80521062056c029073902ae014836a814700a417140a180520882047c029014501ee757832280e3161c037c5430b0e00a4231862f177a14fc1c8830080db00a426386830536113c000847308e211bc0f3834703ca088430586f50dfa0c5c4fb40498a02126a016c357064900ae23a858908c100a6014802b041a082c0244029805a016c03685b9005101b605d802c805300b40158029041a081c105801d0f2e02bc0378d750312016c06780cd1afa139416592af070607ea024c79700dd00ee3418be08067002ca05402d805619c4212841f009200b40cc85870a8600cc1a183230f461e8498480ac806700ac2c3854301aa00bc343801725f202fc019822a805f161c46c402d816600a4015820d041600b43cb801d1b0100b6024802b0cea00b435f9309005e4b5c3f2868309fe1332017c02b009200b435f9309041a1e0c2128429041616f4343879704ca1d2401d402d8092198c33585ef005a00ac20f866b25ae0e1c34187d4805b00ac014820d041600b43cb80b6805b00bc1d48383005600a4106820b0b8e00b4272879700da4abc1658025003a4b9c6b7406d814200a2016c02f075200ac3388425041a081c3358429082e082c03689db01a609ec00082ef06aa08ec3cb933b04ca1a1c3c8802d02d101b601480210852105c0714049883e105c024806d01b60ebc33d827f050204240a4406da5ba0124331841f0cd6105c2f9806d06aa252446a406d80da02bc0368663005619ac2f98209041a3b8c0cc8029004a105c20f83af005210941048429041636d49768d6f0ffe04140ae8a0c80db00ac106820b0f2d0126015841f082e012401783af041a082c3cb80ae809300ac34386790cc6109420f866b082e17cc2f881dd03320d0c1918329075e4fd40328287089a041c251403b885219d401586830cfe4cdc20f866b0faa19c421287810d0e00a4104820b1dda) (ReplayFast.packedGroup 6 0x17c4303860d09fe117c232806500b2000435d810d007e1c9c38e87670fda0c9416383ae807f03ec01f920520ee02ec0a2403f822a00fc1488145232648fc1c687ab043a220c885928902620c9c10b40fba38a41bc8d780fb052e02720a2c4b9013904568459089210e41a43d980bb257e1eaa086c0df00c6019408680e505c213fc35d809388be169433d80930ece045438e4093864a0c84049837b0ed504561a581090229043606f82e109fe019435d8207058e1d9c392804702b503ee8e284b920dd02ee14c829320ed02c635d942a813b103c21b407da2460084859406da0661d1c818406b81b201ac05b84ff0d7601f424f82e10c5a07d4303809d00da06fc89f409d837e13fc35d807d093e02dc25182e10c5a07d4303806300b21384035915d227e455c8999059223202740c49251052e0e348aa8ff70162448a03ec2e100fa01ac27f81bf227e02ec22f407d80d613fc36284cb021a118c2c0807c80d70b8403580fb0afe03be2c680ee81f701ac06c80b709fe1aec24f82e10c5a07d4303806d037103be26584c1014101ae03580d98b0e0b82035c4ff040e01ac22f82e10176008486340bb813a02ec31b81ee80d705f405b84ff0d76081c27084a3093e016403185b900d64624863922323ee41f40ed838d052e212a035c4ff0d76127c05b84a305c218b40fa860b0c0e1834333813500c6081c1c0805909c2000404e818902ca494407d8761058601ac8198fdb20063f2480a903103b60a5c13d406b80d6436485690d1217e03bc859838d016309144e5406b858601ac0ed919920d2465c0a280d90f6626fa035c19f0162269c5bd8a9917062e0403587592111067e5988b39167626743ac80d9211102c636586cd171626c45cd80b115062d320bec2070042434a086c19f22ad0386344867a816f1aec27f80e105c202dc04e80e508be169423b810d0bb2127c30a8386821b0284271862d093d02de27f845f05c2169435d85bd016e07a421f86831512127c3f5810c816f13fc22f85bd016e04642ee40cd8e92408205bc5bd09fe117c17085a501be02dc35d868902fa178424e85d9014214b41dd8721019a0f241d241c5995a070a0b5d0bf02731d2486140ef8412410411290b080fb117c231858f02d5000600080de807f04e491e803f23d601f4077915d027248f401f91eb05224914949888325124cac819847f038104e601f91eb0522008c28f90d910d6081c92f9293248903be01f802523d500fe077803f22b90126a308882807f008486c8049007e488a077c29106a64a4204ec4ff267501f600f802320661c2c86c4049840e1404024924508be4cec920846508ea48f40b09032807f20cc11f81392116014c0779231086200fc32182e922ba0d549dc807d047a27ac88682bd0ed60dfc047809d10de32f4923413981de48c4257862910de22241579241038a04e490441c5838a22ca157c86f09de2964904823f17b503be280825f0c06117c35a920908ca4904077908b097210dc9c984ee81df1de49329033003a1cc204ec629003a12a42579033211603bc04e42ad895a1b520a5c43b2736230c193814a8107115404184528343171c0d0853885571a6c4f842a5872a0f2414242a18e8e4222051c679072a028a14fc2932626085a0cdd0550336415a021c32506421e840214195832a0a7c02390750d1607b40129060853f065434581ed0e920a7c0389058853f1d24012804700e241ca14ed30708be20ec10080bd0a2907b61ab8166832b0654038874903d900d601a8d5481a70b7c06941178e9241ca05cc32506420e0c193821528b621aa027c1710402013c18c80b904ba104c1bb811702510a6e232824082cf27140b386d084730c943b387a880eb01d41e683a4812b00041d58ef7094a17ac04a81ae83db421433e9086832b06540f6864e832b08e415081950b82007414d4239832a17040e28651054a167c2df84eb24ca0a7425782a70c5208fc4448239059601ca0cac2a50b3e13ac00f82a124ca0a7425781950ca218a41554195854a167c275801f0542499414e84af004a170c0ca857700ba20ec2d086e1053d0aae444886f051616fa153c4af0c562f8a002c005276d0a9633c81ed04be193a0f6c0210046170c0f685c0854340d433e9036853f06442bc429d8afa423a14dc5c303db0d4c0f641918cf201841fa819085170a4495c427f81ce0d5c13f40a3850a028c1914289852e1a82140c679277509fe3f292df0087010c3b5427b8f662cea13ac74922fd09c613a802504e109d613a909b003e3f4213ac023004209d213cc0250046428213bc4710c0109d600d8fee84e3008400e8fd284d31bfc57f845e822b19e43b3872481eb117c23185a5022a03d420242658e92476a131d1db0e924772130c2410a16177212dc5990d0a489a129d2130e92485a0fec4ed03f909460ed8b46811b0c540469442849f1ab435340378b22333c09581710c7a00da117d045052242ca0d1c30b061e026a061c0c3064505de0098681067e506c0d1832102ee08ba074c0e9268105f635f817c8423002c108424b87421f0a04fc67f013d0926004870e80db1ad4036404980be0122123c39516e905de1b881768483142c22f41ab8c1206aa11bc29310de2224109821704da09ac1b182f906560f5c458422d895a0a4c93a92610b76230c463925f1216))) (q (ReplayFast.packedGroup 6 0x3abc3f290e284130704852420783da427a09fc4310d1204e496b81c50e92437c08090e281af01dc011802f01ae04fc201802503321d243768591215106663a490de8153039c054802c81af007c7ec82fd0b2209e203bc023084200943a481ed215100de0178037033201dc01190cb21a6411400f8fdb08ea069c868824314b221bc22f927d09ca340a03bc199006e008c00f802500ee3f04103903c80ef04fc012801f0412083414c84b306be234c40b928900ee084c06b823f10220fda106cfdf040e429a104c01f005e09e47ec820788ea070209fc1a7046204fc1384199827600da0bec023218d00de01b8023080500a60148284806f00dc0be8185804641120bec0230e5502560be9080806f02540178037040e06140cc4201877206c20ccc18103ce008c869801f1fb620ec03386c10752073c1918eaf06de0c9c1f8808f0332009423290a304020c649834185805e1d242e381810046007c1048323064e437c2ff8299030908261c183a90e8a019c41d8fd4840f060410384af005e08c4210802321a2007c7ed883b00ce0ea41918327032e009443790a32726190400342078e920604011801f004a3f8485481f5818e20ea01bc095030200bc011801f04f200dc7ec4095805e008c04a9095208a432c34f90d6812b008c0178095208640ec2a486db032a4bbc823409583ea171c257809507c107d6017862082fb1d2484140958a9249d2017c02f02f9018e0318095000505f608e817c83df1ca45fe417d82fa07bc01190b283df05f4011840083c740548178659205905f601886bf04be081c0f781f5000205f411882f1000a078c1048023003e037c7eb42098002008c27880590046038c167801f00060ae47ee800d04863f3c2a48bb2840f07d4071823106120474002827083eb04740be81f5003e008c3a48fe083eb07bc08e800102fa008c0fa874921c641240e990da83eb11fc3a48023004a070485441ef823a05f40118138838b1d2486d417d8d7e19ec01781ef02fa07120f2c1e503b105f608e81f50cfa19fc118817d01c601649e8830904e105f613380e102fa008c86b90d3218e41140f2c7570eaa07920f7c1c5005e04740f781f5804600c485f41ef823a008c86881bf045e01649e881df803e3f6a0eed08503b30a440bec17d042d074e14881be838b000408e802f00464352022c02b26b211d4005855b008a012c48993210e9906d61e683428297015c10540d9852212bc0a540ad81b202b20c7d3c503be02b20b2c29927350196023806480df17542b0406580de019413a406f80ca01c48be406580ca06d40374101852606fa037c18f00cb01bc03281a70e920592037c065027e048c0804065838a01bc3a58064836f0d5c2c881c1066206da0e2c06f00e246643a39196837f090c4029292820f098496b406f820e06d403741678b2207040b3869d069a0aaa0dac1ed0e9206d2083c06f020e12c20a3d261272608da083c421028e1b041d481cf06463abc08387670fce1f9402e8149977a4e520a3c7490c46051c0a48357036b009488e406f80de063e03881ed0203009488c407d8b160402037c07d231245d48cb8ead1d521e0c0378421232606240c79180833f16440e0869b0d39063e0e7810700ba008c8564189895a08dc9c9927d24c210dc33984930a9a153c287861d258d054e324823680fb01bc0578421031201f40a94189804a446a092c00b15aa11d4092845e82fb4a7c9494165803e401209dc68325dd001e003813b1075057e257862882b7015c9e84151852612b40a84159950a09ba0a9c025015e445a0a8c20d2846052a0a4c321064a02a619380a880df17dc037414583ba506a09fc4730381013623a813e8083002412c8ba900824f7c02680bd0ab904ee100813b260d04fe1009307000e04ee18c804f86e20972003c83b000e30940a8858f009d04c600981d88203150c29f80c906ae056496f810082570174105406fa31e01bc2c3918e818f16446678037018e04aa096c0a102be11e422f407d895a01f2025c13f009504560a991b280f312cc14b821310de272c40d927d00f2061c2494101825a511a07fc5ab03a503be39482cf051103960da814881c3038484382912389038614b80bb20dd037e00893b681b311bc5ad85212681033e239867f049d02de444881b24cd02c60ff8101286e1054a074093859e063a042d36700b60bdc067830f18cd01f62c3808525b900060df800080d71d243a5921080cb1d248cf403f8e92439a000c001016e081c3a5874921ce00848b64001837e13fc01f8d8501b2081c00090bf004244ca000c4ff007e29b435d849f08be14a417080631b0a0004058945301262a22000c4ff007e117c17085a50d76127c035800101de10c4070400189fe06fc0008207175209c2000c1bf09fe00fc536845f05c2169435d849f0a521194254806300b201ac06c8431016e081c000848700ca0934124823b0d0a1d9c2664065886e230c92f806500fa037c09d917481bf008486c822f0f5501f609d912280cb41140109058800313fc01f8a6d08be119435d849f0952016403580d90002081c07280ff00fa10dc9c9813b09de421a01fc03f029a00fc05b80df00c60364170862d0be2199c27f80650d7619ec34084cd01271d9c049410d89720712049c2c7012500fe05b80df00c601ac06c82e10c5a) (q (ReplayFast.packedGroup 6 0x1232057c0af018e034c066800d006e05bc0f6851881a700340f6872e818f0034063801f019a003401b80d324ca07b482640d382fe3f92066c4af018208bc9c9811e818f07b487540af803e003401b802f019a031c03280af02de3f1c0fa9056818f016c1ea883b1fe902be0c081e70fe621b404780af018e409c13f8ff4818f190c079883b018e453c0fb850b01a502be0c080af1076031c89881d3229503360f690ee815f40940e99012806b40a43a49022801b02bc0c680af00ea003200cc291095e4e6a006c00d003202bc01b805b100d006600680350031021e0128ff6806b02bc3968037015e016c73c867f1dee4b5c04a8327003e009c0128fc2804f07640128ffc803300dc057805b001a39e400c801f2029006600f800d006e02bc02d8e79024d0036013800d2862007c066400d8032009c0578037005e00d400f805b03021e0c80a90231b0635fc77b810903ce0ce47e49031038e00340c4824b01b640b201ac01f006902160f88084806b048c0578037010e016c0c0878326f20424210816f006a35647e581531f99036e06d81bd011d021e210816f1dee40647e28327095a0a6480d85472735006600c8027286200bc057801f202a408c2108ef7205a0c9c1498649097d006601380f9003e00dc057805b000600640438ff2824700bc23d40f9804e03e40918037015e016c0018019033615240c087830842021c00f80251ff635a46b281470459066e02d8003010e007c0128fe48247009c01b80af00b6000c00c805b0006021c00f80251fe103e6013802f0475021e1d5805b03e20c2468293730bb6021c07c82ba823f14dc21d410985220eac2578122804f02bc01b805b1076009c05780370212066c01b80af023e49940129058833700dc057811f033649940129054833700dc057811f005e06842a4802518c62ea421084e50336296a0d0c037015e08f408fcc630129042603480950212047c0b2c025227d047e03480950756016c257811f0522048e11780c10b72206c9f581ae823f00948994109821201a404a8ef7064e0094897870b03b2450a084c069012a3bdc19384af021215249cd802505220a64210913682130094875870b03b243d2013c0af006e00bc013409587563bdc02d81f1175a0f2c9b9402780b620ec77b832700b6009c0849265012902ae9bc8ef706de0d3c0554109864e1c2c210810923fe076491741098212047c0ec9214823f0a442a4939b03b212e491a4109a3ea48042a484b902c9009e0139105043a413c38581d9220d02be01b812b015e048c08440b7852202dc0394109805e00dc0d080af0212069c33f92d7023e06ee00f902e823f007c93b90151f924cec21082cf0522139481684b3178d04260d3811e81832224437828a81770d2c08440af80e200dc09580bb015e0684a1880370342096406041a5849e4b5a060c421003e40b406081e2817702bc0d0803701761c2c5d482fd24ca13942c3812b23ee487c83e8291059e2f1c2598421243902ee01b812b015e0bf42c38ba909ca00dc932802f00ca068405d842101c206ec46e862509a2124205dc78320ee108425781a5240a18a431280bb10de246452f881d042e0ab43ab859724d208020ddc871101208ca06cc0d9283a08ba057c02f034202bc08fc01f004a047a0d8cd3b0b0e1b648a4411f840e408a057c037025606840178037048a08dc385802f00ca068401b9265015e48bc012811e815f10843c182cf015e0a4494980251112220c111881b272624540f284b9021a15c436a843b24ce165c0dd81b0815f420401280af20ad09168ff80af004a44c211bd213015e0912111d22d015e45320d0c223034208dc1264259a5ae142c120824f8d320782126c025036e027c2464237805e019401b82370b8e08bc00f8025036e092624292650a3108ee00f847a846f00940db84bc8343088c11d802f00ca171c11b81b70342108412486b9261250f2124d43d2676139424a801f004a23747fd8ffd101219620d0c533034e11fc17e8575034200940fc40a9852602a211dc237005e06dc11d8245804a069c89e4237844606dc0178065046e091412485490db61084012801f1ff5092621082490db6007c7f542498a66009421881f8848b00bc03282370b8e08bc122854908fe0bf42ba81a0848b00dc11ed265004a413211bc02f046e08ee00f80251fe908de01b802f046e152421092650476009482b423b9062187c1969236846f0094877422f8f4a234c46e928910120a2a112cff124ca414a111c037036e04ac012872e80930124039421da7a23f9a109c83b2055055635c87e5160a055201bc02f006e01941d5807500460094109802f006e01941d58749005a42a2109c02d214508361218215111608d20eec18d24063bdc19381dd00aa4f4400f902a84131ae41d583bd1ded01d6a0985e91dee4de41d5813d04720dbc1a187cd00e900de0388036823f047c8a74207823e3fd20ccc6b90fca088c0c540ad8ac602b20a5c7e50d72055409fc7a70c161f5209cc683113d035e121923880ef1ae4984403780ee00bc011803701ae00940f690a281af035c0a590be81af432c21090d3003e3f6c0d390c70c9221bc4448738818320243124077806e008c03b80d7029608c409f8199004a081c09c80c103da09c2060c293018211d410482430202272c1c183230e92) (ReplayFast.packedGroup 6 0x63c0038145005e1d248df8137002a027c21880b30d06139c2cc9263236641c408384b301de4742059c18f000e05143a48159024a03d202cc0590165028e167877481331a1c33d81c1199e164404c846f014502ce35f80b2831f01c40ac81530313009437241538e961d24012916c81431d2c0a9400d8c8609dc00680a080d701ac375417f8e921d2c00f903882cf011c8d341538e92492a09bc13702a601c48594153880204de0388153026d05561d5807a82a7011c01184c282a3009c893414782b2452209cc0551dee07241e6937302da0e62096c2a1211501363a5804c824f1d2c7f1412389720b4c070410f804e43f2022c5cb008904260f881a881eb402c00e912881e303c404d40e981ea0302072c027238d033e01391d2809b1d2481c404585220392013c0710e02009c02281090e02009c08780458752073c191813906de0d0a013c027009a01140ac802302cd0116026812102fe033c0748123008a05642229265004a43a489290510a922ea425784e514b5048e012815922410136090817f019e03a40918159008e0132091c0a7024e011c8d1815324ca048c257807f14b616e42e384e500ca118c02d83ab035e4b5411c40e981d205640aa40e982b2011c0a39006819f1c040bf80cf025a002c23a8ad501d20edc22f412d819e011c075c15904e1033e0ac8277019e11d4005845f009602f473c40cf8e02048409d8047019e04b43808159008e048409d80cf098601140a840cf801a4c64067877f0eca03aa0bfc7010242018c017811d02fe011c85791a1234e45bc178815305a605642de911f0bea076c1398b4682ff1c04090811d0d7e07a498480df005e011c85791a105e20b4c09d91a920da468438091ab0e7a0b0c394829717f9009e02391a702b2009a09bc047026d059e012909882b306dc0f64155803e00947f64153a1f615248d14151a01200748924147803e007488f413982561b04208841d054a074417a41378046469a096d1c30086469a093c0472349048e857926520d904860878108815f02bc192410f8e921d2c8ea4109a3961d1c8e440c98b1603242a1410183824d8466740ff84ba204207cd1ad0d0a47ba062c5a90cca031207ad27d1a0503ce021800723850386394828881b70e2c2a040d9801e1c6a069c4e5197d033625782910b0902ee12a92a881731ad412f40b78f4a12bc94040af86420b1c1a18413075d02b6272828e8147028c3b440ab8e521c32051c63b0e32143204ac15b209501060048041000502260cf8166810b099c070407d883a068a03ac411014501ce3168136800f083c00340378d7a00da026d11f004242ba022c68b03da010c012800708d9010e003868b03da009a01bc8c50a16090402e82e717b20344143852d007202245e24027804a448a006c4fb2681001e012807d000e010c006803700ea03340268027008a01cc04282411a76142c07f8583031e41543bb805303fd02168a1927720bd01ce932905f015e4152022c027006e003403a808508620544022805324ca01cc1208d3b0a1603fc3bb858303fd01ce00f8ffc808b036c82f4027848600dc0068075010a00bc032823101b2147c1488079018221ac4e5801f24fa497c1c1807306460b2c1938155004e450c8b280ad008901360269160810b04ac89c804d8b0e34ea021c007012a003401b802f008601949b3804d22b2090469d850b25ae007c2d280f51fee176c2f1812c809b3bdc1d5805b03e234149b985db02420f2c0878469015606ea021c037000e0254006802f030203348ac86b91a76142c96b80f50c5a17bc3f281e10c161c941cc80bb008500ae0eb8084800f00bc003806500ea00bc0038065012a003401582cf1dee4de41938345041a0772003c071000d01163418044800f001c12180b9005700dc04a800d025607b4899400780fa02540068037025600ac00382cf001a00dc11880cd009a43cc00f8ff924ca416c06c80b7228212cc022868322bd01360b7905b01b2007c8a080ad1ff1001e01b800d012a01f4095802b059e45540039109003e40ac9329085016e12a425784b3243604e491c4007859e08c40b7908500e622249c9801f042640ac02680072436119453b402ba40644d42c4925d0a7e16e42a2801f01a6405c015807f23f101f603e8095006e00bc07985870362150c064914e81e7025401b802f036248ba03ec0f3012a00bc01b807d00ca3bdc03a80f9064e076409591fe81f3025401b802f003e01d48409265204501f6095818100fa090c05cc2cf01720d1411a887310ea4a2492f8159042901f68ff807d226103ce017800d03da452a069d07924ca405a04ac025006e04ac04a40cd801a07b204ac09501a6003401b802f019a04ec0f69277020e03cc82d905d0202417a079c00d006e04ec08381ed052203cc0df874922d103ce148800d005e45848af82cf252612cc14f8889064e49f477b835f00c9033609d81ed229a041c8a58293037e453a063c05b1cf102be23a8240812b031c057800d006e025407980cd03da007c12440f38a92003401b802f03da452c079905724ca007c7fa40f384860a440df85510536453a04ac00d006e00bc079809503da007c11240f383da44c206dc19525ad02562a48103001a00dc0178069095e10ec93a88c70b8e21c40328ef7012a0c9c0cb9134815f02bc063c00d03da)))) (q (q (ReplayFast.packedGroup 6 0x7c047402b808600ac0428045000e1d2c0ac8025228d0116022809c80fb001c06a404588ea090400380d50522069c3a4874b000e02840df924c8057010c003807104ce01f4015804f037100ae0038071037200ac03881a7008a028c01190d08147028c121804903090116038809f0016069c003801300664d9c03280af015a029c91e9109008a48aa057c2930522065409240ad8486001c0df89cb071a491203ec043003e02ea015c07d00560004003807104ce004c1188c6300ca4994057804f2446484c90d93a5015a2ea2027c1a7009d02be0159265000e01c4133868b02fa013e63180130462027c56a80af02361e5c48980f7009d01f6059807c8177001c036c07100d902de03881b8816701c4015800724ee06e2015c02b0139029e038907d034e421204ec007013701c401f4085803e001c041c071009900ae0388007048200ac23a81b8805701c4003802b013e06e2015c0710002007c81180710002001c0098fc91fd240cc022806500b600ac04140438086004c01780710241010e0218749002605640424093802646ec04f80ce810b00948944043802601c404980e5238e0b3c0388013237a004c09b816f00e2027c8db8121002601c483784af01e61084042804301a62f1a021c013238a04dc053826720de12bc53b80b726be230c30e925f121603ec086816301ba010c8e54093802604dc285824100e204840d280f2811f049c7ed404d809a01b2040d1130e96442a01fc081004600fc86c408180461d1c3a590d680df1ca404e405982ba29f2009c18f0026023c014c68501c2500c43680928027063c0148031031e00a400986bf02b2097c01182fe802700a40c786bf002601640ac825f0046009484940598052063c35f805902b2097c01280230da50166009807100b209cc04d8029031e1afca15806f0102056423e825f01c6009407880fd2146455c091915481031afc03182312486487c8ca855302b2097c2e9915901460bc412890d480b300a40c7809b002601c402c8080813700a40c786bf0462097c075406f800200a60c7806f00521b041d4824701661f9c0e7812b0ece0522014c6c1048e0ea497c8323066e089c014408d8d0e4be2037c06f0082056404d8087008201ba043c01f00e2021a037c0bb00de00940ac84bc80df02ec009806f004a056424c406f80de023404780bb0186083c01280cb02b215243a4911d0db6459a065c1590add030e0048679031e4de40aa93670ece1f9c0a440bb80e202ec01281468177023c004808d00de1a1c0388013004600942fd815904e644fc8ac915522ae07e485184ad0e524994354408f80e2023c00f80f4811f007c043c159010d02360c7940302960e8c06583210696023c0468255001208a418580ee811b063c13f809b031e09fc038808280df023403780090185026e00f809a811b063c19d833700de02340378009066e0cec0c780130252023c12a80bb102a056421e40cb866e032a046c08d02530d443f488ee81fb056482c406f803e01bc07ac02502b21212065c14b063e088204dc025090901be037800f24c601f6038813e80df063c96b8071003e4054816902320563f24037902e80a3003c1548057048e014433c819107ea0a1c01a807d0195014602b82470552003c4fd8bf300a2026c18c808f073e4cc40ba4061874e01840d74083803e021a040c0090d0e07a423a803326b2020c10885af010203f2078c15902c9038619b89fc81b3007c012900081ab1d243cc40938d0a024a065c337011d024e04780cb0175014602a800f03220e9c12389fb26fe05d402883ed011d0246029800f01aa03c4047408d811e035405d406f852e12cc049402b83e20904285802a802701c400940678046007c7f14051854608ac1868282806b0364154805707c619e4340822908560a1c190837104062ca2009c0130396054c00981cb0311004e01a80130bca01bc46c4013806a00c401a801300a202340ab8067003e0242033c01f00cd0236028802328360e8c0f3801f01e9014600980352816004c09886850d0200d419f812900460144a0d8383011a03843a4904521a612e40a740e1a092437c00084b9033203848714129806a007c0ea8157004605aa07ac33f002603d40c58fda81eb0cfc009874903163f82046c1c521a1014601a8013013e008c001805f080500d60cb807102621a14009809f006a0cfc0f3941b0746007c033809104060d049a3825711be04a4309808d0ad216ac02840918046498c7ed4067867e506c1d181e700261d240c5802324c63f8201ac14302621a14009833f03ce506c1908ef70fba0e0c1d181eb011e007c01a80f5004a000c033819b02e20954048822908ca0a3421b88c324be235c13684932266171c88a419b8b92066c3a486ed206d066e81690151f92053e14b859503f6220a01ac013067e3bdc00f81e70fba00d40b88025097a45220a1c0710026027c19f81e728360e8c0a1801f029e1d240c5901e829f0cfc009818b2041050e04f813104a6506c1c1833f1dee083c0a1801f029e407c01281f5227d053e3a4814f23f631dc12d406f80de04c419f868505021d9c1904199859a1e4a0cbc3a92835062e3f98202827f008c0ef40f5895a12bc0ca40ef8316066428240b3827e1eba04fc071031e051404f80ef016603ca077c18f000e051409581368167) (q (ReplayFast.packedGroup 6 0xfe022803e80b70204022806680b31974062405580e2014e00c91ea807b001c03540338e921d1c8f540178e92005a013c13b031a0eac013941b027a0154013813d008e00341328033004e04f4023800d00c602542bd84af022d00ce013813d0756506c023857b001a1acc023818d00c6025477b8327075600cc2dc87af00a606cc3a48167007a41ca02ac039000e045201ec74923ae0a449c880c08067011c24988d3251200cc042812f022d009e77b937906de018c1d586b3007a4bbc3428343008e06d41e583c90732016410d85b900f2015403d86fb095204140138109008a02543e5805b0019009e2548ef726f20dbc1a1841d082200f40238273031a018c09c87e50ece1d8c93282ef028216dc232936701164a1c27280870072001c01391b0810f011c0068749011d01ee33e86e3014a1f9410f40799dee4de41b792ef0d0a06d435983430732107433e80790fca1d9c4fb8add08b501e635992ef0d0a016477b937906de0d0c0da83990792018c37d8885043206ac294876708b5016e93a826480b31acc77b937906de0eac3d687cd02320d0a029c3ab035e06b402d802d02d900f61d585e9007a1eb2028c013013e0d0a021c0130031010680681590077007489540358e8e0032019c74923ad00c68eb80198e92003200ac5490225003603891e9014e006400b91dd00e247a400691f1002a46b435c940325ae50ac0a680f9095a02240838209029644b4027917f0706076c2e38192803300348f880010129005e03891e9002a46b4343800d23e21d2c96b91f2802b006400691f10076477400a91d90002005c0ac8095201e44b400d808324ca41d200dc15f0181006600a91d923de0a4c00691f100e200048f480950e9647cc0ac82090d721f94896917f00f6171c1c1826d170a2224256927d003a47741b681cd201d0036006900f002f056401a400d80e247a400a91d9002e00348d6801923ba11d4005801b012a1d2c8f981590276117c89691ef0006020c02980bd20ea204411f8078803700648ee81a723da002c0068701002a476401980ed01be013c17891ef00860b0c2fd82d303dd006603891e9001a46b400a91d90e9647cc0ac912d003241d4060808302be047404a4019a4ca028200bd17f002e44b400c801d18c6403a00cc017225a45fc00691ad002a476483a80af0042013c02d801d201e01c41e8883b012a3bdc19380c723ba1f2c00c4017802e47cc38080c90159005e1ea917e801b02bc00b80950d7e00348ee820f002a476408e804f0b7a50ac07c91ed024641d4002801b201d005e00691dd002e403c0188101006900c600691dd006212bc83a800f24c5005e0048031002a476400691dd00e247a400b936723de45fc93284ad0bfe41d405988d3052e0cfc0fd4031802a476400691dd009e0b4c2768069201e01048f68017015647ba00bc119015d00360578119011a00c48bf80af028a005c343800d012a0474041400d826a47bc881807123d21c042e38083021647b4394812504ee0034807817904d24cd402c4031815e005c9b380630132028a00ac0bb011a01c40188095002a47740289075095e02cc041801d010d014603891e900ae082c0534015802a111c83a4035803a44b200ac07100a2403c01a9103002a2314034c01b009d00d6018809523d2171c01a91ad0bf22f448f74051806a46b40289103024a00c404a868323de17e42e3806880a3002c462805080d301c48f4405180d2020c23a829d225900d601a8197015d00d6028803520ea00c404a80b7017745fc0c680af815e47ca05bd1dd095e01c4059d1dd23d21f2c36e405180e201448f4408d82b244b2028c08d014d00d6007803500a100c60388030815f01c40564031806247a2056c74b23d100d619f8034806300c4053c74b23e5028e89680a18042013a021d07523de0a340218297235a02fc8ec4095a3c21d2403891de8127477c25691e4811f476c9af91de81070084012804f80e20ff2022c013000e04da021d1ef053241d2017c013005d00f606d85410a860e3c01e402b8026025401b802b008646d2015c095006e090400f823100e2011423a808f0056013c049402b805647f2027c001012a00dc00f8231008a1c2c05080250106013a050c03924190256011802502b242aa049c023012600dc04a80668127008c04980392189024e00f8047008a499401c907a8107008c12182a70e92484401b90e6808b0284808403f8862024c01f80230072431402b807127a2011201fc0830862024c01f8023219e4374872904b048605a48708683003e04947f1403f886201c401f802b00d500fe03886c304be00fa050c0392039020e00f81a70105027663891e8811f00e490440878266403a042c74902cd020639f90bc80fb004c2254039808600e404e404982b2428a01cc04300720124932800702fd012601c9265010d00e6021802b010a00e4003804900be20ec03e80c12726140403880b908be119421c84370a9212e404040498e96001c03e80c1272649f4012804f095e047c3d24039808600ac042804300e2023c2808ba9014202e422f846500be502c06080392726034421b82cb0972035c02440a1800e01c4096408f8086023c03880c1004a057c0a3408f80e2009407e404f82b2454a015c0430056013c00380b6809f001c133804f00e249dc0118045800e) (ReplayFast.packedGroup 5 0x5600580130069002e0388007010e059a003c039000701c40038019002a000c005802d008a05fa005c02d001623143a5803e80070064016809f006e006c0928ad5001611d422393c50006117c02c801f003a244c9a3815902f50076223800b005a027c03a851503e6012c0b9811b0039007e0058003278a111c0d38037005a004c11882dd04fa060c53880fe8037006400a802d006e0114118874b00b5005600c802d008a005402e8e790035007602883208037007c0364015805a008c03880570091001e00c802d008a06e400c801b00e20084016801d004a00bc02281590dca00b40ac815b008a001c038802d004600943a58055026642aa003c02d02b20094022801302061524013874b0056418c8b584af00fe001c032843b0b72018414a88c703660c9c41a8014804f00b40128013026e00dc0a84021805a00bc012804500e205648a9874b22910076038802d008a013200dc0790033007400d807d008e006400ec071003646bc009804723ad005e0098016803701c4023803d00230064038802d23ae0074839829100360254000801123ca1ad4010826b04be0442010c0710042440400e9073005a475c441928901390086038801b012a00848be88f1004e4032010c1590041009e0348071002202e48f2402180e2060400e801b012a00448f286b522560084035805f0a02025c41d8b1900e61304058401d8036025400281590065006e0388159225600448f2801b23b61a0c00e81252019006e038802d23ae10c403180710912083c008801923ca009c0328085003644043e580cd20e6056489580810065006e0388159225602340388159225620ec00d8021285900460088031010900ce038808e8023005c038815922561b1400680330076025400891e700ee041c041401180e20224149808b20e60044931804f0b3607f425493a723c5022e038808901d2139499d845f23c6119423a8161201900ee08e80a0806301c4016803b00610206932808280770064038808120e6022c04a8005201a02a401d408b85261924045408fa256023600e900c811721bc44492b88103022425c80c12726020421d408980e200b40184087808e0062022c12b008902160388262810300343a98757033901ee383861a80d7011c0274057804a00b2003c70100d600b400385490e96171c3a4802300fe015c848800702b24f4406c405780ae0174825402f8c0600b4017809a80f3007c016406b805a004c0878007004a01c402ac05502b243e202ac74b02b243c2016c04700aa01c400c800d00660ea40168067804244aa02ac04f001a04ac3a3805480c700d402a40598b4a0162007c00f0405))) (q (ReplayFast.packedGroup 3 0x235c41a84930922003c3e58019064e0cdc5ee80710006004c880917d0122013c08980b5030e09ba00cc0710026500c436800f1dee0c84073834b22560244041400f80e2004c19f87f30396003c047400980e2004c9f29101067e05dc3f991e3001e4b14806400580e2000c00991e5001a0014938891524c21d4c7d14005800601c400991e5052e500c44188d30386165424883832836052c3e5807b23cd000600180710026014c35f80010012502c027800520e600a4a1591e523c6048c8f3827f00cd0006102800300e2004c80680530d7e41cc00c91e5052e12e4000942b23ce478c233806e803301c4009811900a5) (q (ReplayFast.packedGroup 1 0x4940204001808e000400580710026098a000c00b002a010c038801300a6000408c807100260254006886d28064794049800520e6002446188c724be) (ReplayFast.packedGroup 0 0x380470022000c0058001008e005a001c0710016004c00080470d0e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41414 : (runProg 6 (evenMask 217) (s41414,get4 s41414 0) p41414).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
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
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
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
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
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
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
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
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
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
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [15] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 10] [15] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 10] [63] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 60] [15] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6273 := (m.poolC false [10, 53] [15] 0 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 60] [15] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 60] [15] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6653 := (m.poolC false [51, 53] [15] 0 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [15] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6677 := (m.poolC false [53, 57] [15] 0 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 60] [15] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 60] [15] 0 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h57 h73 h89 h99 h122 h123
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u115 := (R u123 (R u113 (R u99 Z2615 99) 113) 123)
  have u121 := (R u57 Z2893 57)
  have u59 := (R u123 Z2999 123)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s41414 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),(R u112 (R u96 Z3310 96) 112),Z6778,(R u65 Z20 65)⟩,⟨(R u48 (R u32 Z793 32) 48),Z4903,Z7662,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1631 32),Z5430,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2362 48),Z6122,(R u48 Z2362 48),(R u48 Z2362 48)⟩⟩,⟨⟨Z281,Z3515,Z7009,Z281⟩,⟨Z1088,Z5051,Z1088,Z1088⟩,⟨Z1856,Z5608,Z1856,Z1856⟩,⟨(R u113 Z2552 113),Z6274,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z405,Z3741,Z7220,Z405⟩,⟨(R u32 Z1215 32),Z5161,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u99 Z2016 99),Z5814,(R u99 Z2016 99),(R u99 Z2016 99)⟩,⟨Z2787,Z6418,Z2787,Z2787⟩⟩,⟨⟨Z618,Z4751,Z7427,Z618⟩,⟨(R u96 Z1458 96),Z5282,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u99 Z2224 99),Z6002,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R Z3104 u122 122),Z6626,(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z3393,(R Z6845 u122 122),(R u3 (R u1 Z99 1) 3)⟩,⟨Z924,Z4920,(R Z7751 u122 122),Z924⟩,⟨(R u96 Z1651 96),Z5478,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2405 48),Z6153,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z297,Z3568,Z7060,Z297⟩,⟨Z1121,Z5068,Z1121,Z1121⟩,⟨(R Z1919 u97 97),Z5712,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2672,Z6310,Z2672,Z2672⟩⟩,⟨⟨Z502,Z3824,Z7312,Z502⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5199,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2058 112),Z5850,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2836 u115 115),Z6454,(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨Z658,Z4771,Z7489,Z658⟩,⟨(R u89 Z1504 89),Z5312,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u48 Z2261 48),Z6034,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3147,Z6673,Z3147,Z3147⟩⟩⟩,⟨⟨⟨Z184,Z3437,Z6889,Z184⟩,⟨Z992,Z4942,Z7826,Z992⟩,⟨Z1751,Z5511,Z1751,Z1751⟩,⟨(R u48 Z2456 48),Z6193,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z335,Z3633,Z7113,Z335⟩,⟨Z1143,Z5103,Z1143,Z1143⟩,⟨Z1953,Z5749,Z1953,Z1953⟩,⟨(R u113 Z2725 113),Z6346,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u3 Z529 3),Z3864,Z7356,(R u3 Z529 3)⟩,⟨Z1347,Z5225,Z1347,Z1347⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z5875,(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨Z2890,Z6489,Z2890,Z2890⟩⟩,⟨⟨Z694,Z4812,Z7545,Z694⟩,⟨(R u96 Z1546 96),Z5368,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2310,Z6062,Z2310,Z2310⟩,⟨Z3177,Z6713,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3463,(R Z6929 u122 122),(R u65 Z237 65)⟩,⟨Z1039,Z4992,Z1039,Z1039⟩,⟨(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),Z5562,(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115)⟩,⟨(R u112 Z2475 112),Z6237,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z365,Z3675,Z7166,Z365⟩,⟨Z1186,Z5133,Z1186,Z1186⟩,⟨Z1975,Z5788,Z1975,Z1975⟩,⟨Z2771,Z6381,Z2771,Z2771⟩⟩,⟨⟨Z573,Z3886,Z7384,Z573⟩,⟨(R u32 Z1420 32),Z5258,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2169,Z5962,Z2169,Z2169⟩,⟨(R u123 Z3031 123),(R Z6560 u122 122),(R u123 Z3031 123),(R u123 Z3031 123)⟩⟩,⟨⟨Z738,Z4868,(R Z7609 u122 122),Z738⟩,⟨(R u32 Z1581 32),Z5394,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2335,(R Z6092 u122 122),Z2335,Z2335⟩,⟨Z3235,(R Z6745 u122 122),Z3235,Z3235⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3328,Z6800,(R u65 Z64 65)⟩,⟨(R u112 (R u96 Z819 96) 112),Z4907,Z7672,(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1636 32),Z5442,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2376 112),Z6132,(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨Z285,Z3524,(R Z7019 u122 122),Z285⟩,⟨(R Z1093 u81 81),Z5056,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1871,Z5623,Z1871,Z1871⟩,⟨(R Z2574 u122 122),(R Z6282 u122 122),(R Z2574 u122 122),(R Z2574 u122 122)⟩⟩,⟨⟨Z475,Z3760,Z7272,Z475⟩,⟨(R u32 Z1221 32),Z5173,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u99 Z2021 99),Z5830,(R u99 Z2021 99),(R u99 Z2021 99)⟩,⟨Z2807,Z6428,Z2807,Z2807⟩⟩,⟨⟨Z634,Z4757,Z7446,Z634⟩,⟨Z1481,Z5288,Z1481,Z1481⟩,⟨(R u99 Z2230 99),Z6008,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3109,Z6636,Z3109,Z3109⟩⟩⟩,⟨⟨⟨(R u3 Z146 3),Z3399,(R Z6860 u122 122),(R u3 Z146 3)⟩,⟨(R Z930 u81 81),Z4924,(R Z7767 u122 122),(R Z930 u81 81)⟩,⟨(R u96 Z1655 96),Z5487,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2410 48),(R Z6160 u122 122),(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨(R u3 Z305 3),Z3594,(R Z7065 u122 122),(R u3 Z305 3)⟩,⟨Z1127,Z5072,Z1127,Z1127⟩,⟨Z1924,Z5724,Z1924,Z1924⟩,⟨(R Z2676 u115 115),Z6321,(R Z2676 u115 115),(R Z2676 u115 115)⟩⟩,⟨⟨(R Z506 u73 73),Z3828,(R Z7317 u122 122),(R Z506 u73 73)⟩,⟨Z1324,Z5211,Z1324,Z1324⟩,⟨(R u112 Z2067 112),Z5862,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2841,Z6464,Z2841,Z2841⟩⟩,⟨⟨(R Z665 u73 73),Z4777,Z7495,(R Z665 u73 73)⟩,⟨(R u89 Z1510 89),Z5323,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u112 Z2275 112),Z6040,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3154 u121 121),(R Z6680 u122 122),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3445,(R Z6898 u122 122),(R Z188 u67 67)⟩,⟨Z1014,Z4955,(R Z7834 u122 122),Z1014⟩,⟨Z1755,Z5538,Z1755,Z1755⟩,⟨(R u48 Z2461 48),Z6205,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z342,Z3653,(R Z7134 u122 122),Z342⟩,⟨Z1147,Z5107,Z1147,Z1147⟩,⟨Z1957,Z5757,Z1957,Z1957⟩,⟨Z2749,Z6352,Z2749,Z2749⟩⟩,⟨⟨Z544,Z3874,Z7370,Z544⟩,⟨(R u89 Z1388 89),Z5230,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2145,Z5930,Z2145,Z2145⟩,⟨(R u57 (R u49 Z2901 49) 57),Z6540,(R u57 (R u49 Z2901 49) 57),(R u57 (R u49 Z2901 49) 57)⟩⟩,⟨⟨Z705,Z4831,(R Z7549 u122 122),Z705⟩,⟨(R u96 Z1556 96),Z5372,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2314,Z6073,Z2314,Z2314⟩,⟨Z3184,Z6724,Z3184,Z3184⟩⟩⟩,⟨⟨⟨Z247,Z3489,Z6939,Z247⟩,⟨Z1044,Z5014,Z1044,Z1044⟩,⟨(R Z1839 u35 35),Z5568,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R u112 Z2479 112),Z6245,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z377,Z3684,Z7174,Z377⟩,⟨Z1191,Z5141,Z1191,Z1191⟩,⟨Z1991,Z5797,Z1991,Z1991⟩,⟨Z2775,Z6388,Z2775,Z2775⟩⟩,⟨⟨Z586,Z4736,(R Z7392 u122 122),Z586⟩,⟨(R u32 Z1430 32),Z5262,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2183 u122 122),Z5967,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u123 (R (R Z3046 u115 115) u121 121) 123),Z6602,(R u123 (R (R Z3046 u115 115) u121 121) 123),(R u123 (R (R Z3046 u115 115) u121 121) 123)⟩⟩,⟨⟨Z742,Z4874,(R Z7615 u122 122),Z742⟩,⟨(R u96 Z1601 96),Z5410,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2340,Z6102,Z2340,Z2340⟩,⟨(R u123 Z3250 123),Z6757,(R u123 Z3250 123),(R u123 Z3250 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3337,Z6817,(R u65 Z68 65)⟩,⟨Z894,Z4912,(R Z7686 u122 122),Z894⟩,⟨(R u96 Z1643 96),Z5464,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2386 112),Z6142,(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨Z289,Z3531,(R Z7035 u122 122),Z289⟩,⟨Z1101,Z5060,Z1101,Z1101⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5636,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2647,Z6293,Z2647,Z2647⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3764,(R Z7284 u122 122),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1236 96),Z5185,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2038 48),Z5834,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2817,Z6434,Z2817,Z2817⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4761,(R Z7465 u122 122),(R (R Z643 u5 5) u9 9)⟩,⟨(R Z1489 u25 25),Z5303,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u123 (R u99 Z2235 99) 123),Z6016,(R u123 (R u99 Z2235 99) 123),(R u123 (R u99 Z2235 99) 123)⟩,⟨(R u57 Z3117 57),Z6652,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩⟩,⟨⟨⟨Z160,Z3417,(R Z6866 u122 122),Z160⟩,⟨Z936,Z4929,Z7802,Z936⟩,⟨Z1712,Z5499,Z1712,Z1712⟩,⟨(R u112 Z2430 112),Z6172,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z310,Z3614,Z7083,Z310⟩,⟨Z1133,Z5083,Z1133,Z1133⟩,⟨Z1932,Z5733,Z1932,Z1932⟩,⟨(R u113 Z2708 113),Z6326,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z510 u73 73),Z3832,Z7335,(R Z510 u73 73)⟩,⟨(R Z1329 u25 25),Z5215,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u112 Z2076 112),Z5866,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2864,Z6470,Z2864,Z2864⟩⟩,⟨⟨(R Z670 u73 73),Z4782,Z7508,(R Z670 u73 73)⟩,⟨(R u32 Z1521 32),Z5332,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2285 112),Z6046,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3158,(R Z6690 u122 122),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3451,Z6918,(R Z192 u67 67)⟩,⟨Z1021,Z4962,Z1021,Z1021⟩,⟨(R Z1760 u97 97),Z5548,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u48 Z2466 48),Z6212,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨(R Z349 u67 67),Z3660,Z7152,(R Z349 u67 67)⟩,⟨Z1163,Z5114,Z1163,Z1163⟩,⟨Z1966,Z5764,Z1966,Z1966⟩,⟨(R (R Z2756 u50 50) u53 53),Z6362,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z3878,(R Z7374 u122 122),(R (R Z559 u67 67) u73 73)⟩,⟨(R u123 (R u89 Z1399 89) 123),Z5237,(R u123 (R u89 Z1399 89) 123),(R u123 (R u89 Z1399 89) 123)⟩,⟨Z2154,Z5950,Z2154,Z2154⟩,⟨(R u57 Z2950 57),Z6548,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z718,Z4852,(R Z7561 u122 122),Z718⟩,⟨(R u96 Z1560 96),Z5377,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2318,Z6078,Z2318,Z2318⟩,⟨(R Z3207 u122 122),Z6732,(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩⟩,⟨⟨⟨Z267,Z3496,(R Z6956 u122 122),Z267⟩,⟨Z1070,Z5020,Z1070,Z1070⟩,⟨(R u99 Z1846 99),Z5580,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u112 Z2483 112),Z6254,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z382,Z3708,Z7181,Z382⟩,⟨Z1197,Z5145,Z1197,Z1197⟩,⟨(R Z1999 u35 35),Z5801,(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨Z2779,Z6398,Z2779,Z2779⟩⟩,⟨⟨Z593,Z4741,Z7399,Z593⟩,⟨(R u96 Z1444 96),Z5266,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2187 u122 122),Z5980,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u123 (R (R Z3051 u115 115) u121 121) 123),Z6609,(R u123 (R (R Z3051 u115 115) u121 121) 123),(R u123 (R (R Z3051 u115 115) u121 121) 123)⟩⟩,⟨⟨Z761,Z4879,(R Z7627 u122 122),Z761⟩,⟨(R u96 Z1605 96),Z5414,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2344,Z6110,Z2344,Z2344⟩,⟨Z3264,Z6767,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨Z87,Z3375,Z6824,Z87⟩,⟨Z920,Z4916,Z7747,Z920⟩,⟨(R u96 Z1647 96),Z5473,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2390 112),Z6148,(R u112 Z2390 112),(R u112 Z2390 112)⟩⟩,⟨⟨Z293,Z3540,Z7054,Z293⟩,⟨Z1114,Z5064,Z1114,Z1114⟩,⟨Z1900,Z5649,Z1900,Z1900⟩,⟨Z2666,Z6300,Z2666,Z2666⟩⟩,⟨⟨Z498,Z3816,Z7300,Z498⟩,⟨(R u96 Z1244 96),Z5189,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2045 48),Z5844,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2827,Z6445,Z2827,Z2827⟩⟩,⟨⟨Z648,Z4767,Z7473,Z648⟩,⟨(R u89 Z1499 89),Z5307,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u48 Z2254 48),Z6028,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3133,(R Z6662 u122 122),Z3133,Z3133⟩⟩⟩,⟨⟨⟨Z180,Z3432,(R Z6882 u122 122),Z180⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z4934,Z7818,(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5505,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2434 112),Z6184,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z328,Z3618,Z7100,Z328⟩,⟨Z1139,Z5095,Z1139,Z1139⟩,⟨Z1943,Z5745,Z1943,Z1943⟩,⟨(R u113 Z2718 113),Z6334,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z518,Z3860,Z7339,Z518⟩,⟨(R u89 Z1336 89),Z5219,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨(R (R Z2105 u9 9) u33 33),Z5870,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2869,Z6480,Z2869,Z2869⟩⟩,⟨⟨Z678,Z4805,(R Z7528 u122 122),Z678⟩,⟨(R u32 Z1532 32),Z5339,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2295,Z6053,Z2295,Z2295⟩,⟨Z3166,Z6700,Z3166,Z3166⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3456,Z6925,(R u65 Z227 65)⟩,⟨Z1031,Z4981,Z1031,Z1031⟩,⟨(R u99 Z1796 99),Z5557,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u48 Z2471 48),(R Z6224 u122 122),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z354,Z3666,Z7157,Z354⟩,⟨Z1173,Z5125,Z1173,Z1173⟩,⟨Z1971,Z5779,Z1971,Z1971⟩,⟨Z2764,Z6373,Z2764,Z2764⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z3882,Z7379,(R (R Z564 u67 67) u73 73)⟩,⟨(R u123 Z1404 123),Z5247,(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨Z2162,Z5955,Z2162,Z2162⟩,⟨Z2958,Z6554,Z2958,Z2958⟩⟩,⟨⟨Z723,Z4861,(R Z7575 u122 122),Z723⟩,⟨(R u32 Z1575 32),Z5387,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2329,Z6085,Z2329,Z2329⟩,⟨Z3226,Z6740,Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3509,Z6976,(R (R Z272 u2 2) u5 5)⟩,⟨Z1077,Z5027,Z1077,Z1077⟩,⟨(R u99 Z1851 99),Z5584,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u113 Z2507 113),Z6268,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z392,Z3719,Z7187,Z392⟩,⟨(R u32 Z1206 32),Z5152,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u99 Z2009 99),Z5810,(R u99 Z2009 99),(R u99 Z2009 99)⟩,⟨Z2783,Z6409,Z2783,Z2783⟩⟩,⟨⟨Z613,Z4746,(R Z7408 u122 122),Z613⟩,⟨(R u96 Z1451 96),Z5277,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2212 u59 59),Z5990,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨(R Z3075 u59 59),(R Z6617 u122 122),(R Z3075 u59 59),(R Z3075 u59 59)⟩⟩,⟨⟨Z774,Z4896,Z7646,Z774⟩,⟨(R u32 Z1627 32),Z5422,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2351 48),Z6116,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z6773,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97),Z3318,Z6786,(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97)⟩,⟨(R u48 (R u32 Z796 32) 48),Z4904,Z7667,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1632 32),Z5434,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2363 48),Z6124,(R u48 Z2363 48),(R u48 Z2363 48)⟩⟩,⟨⟨Z282,Z3517,(R Z7013 u122 122),Z282⟩,⟨(R Z1089 u81 81),Z5052,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1859,Z5610,Z1859,Z1859⟩,⟨(R u113 Z2554 113),Z6276,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z459,Z3756,(R Z7224 u122 122),Z459⟩,⟨(R u32 Z1216 32),Z5163,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2017,Z5815,Z2017,Z2017⟩,⟨Z2795,Z6420,Z2795,Z2795⟩⟩,⟨⟨Z621,Z4753,Z7429,Z621⟩,⟨Z1466,Z5283,Z1466,Z1466⟩,⟨(R u99 Z2226 99),Z6003,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3105,Z6628,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z3394,Z6856,(R u3 (R u1 Z100 1) 3)⟩,⟨Z925,Z4921,Z7753,Z925⟩,⟨(R u96 Z1652 96),Z5479,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2407 48),Z6154,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z298,Z3572,Z7061,Z298⟩,⟨Z1122,Z5069,Z1122,Z1122⟩,⟨(R Z1920 u97 97),Z5713,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨Z2673,Z6312,Z2673,Z2673⟩⟩,⟨⟨Z503,Z3825,Z7313,Z503⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5201,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2061 112),Z5851,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2838 u115 115),Z6456,(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z659,Z4773,Z7491,Z659⟩,⟨(R u89 Z1505 89),Z5317,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u112 Z2269 112),Z6036,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3151,Z6676,Z3151,Z3151⟩⟩⟩,⟨⟨⟨Z185,Z3439,Z6893,Z185⟩,⟨Z993,Z4948,(R Z7827 u122 122),Z993⟩,⟨Z1752,Z5520,Z1752,Z1752⟩,⟨(R u48 Z2457 48),Z6194,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z336,Z3635,(R Z7115 u122 122),Z336⟩,⟨Z1144,Z5104,Z1144,Z1144⟩,⟨Z1954,Z5750,Z1954,Z1954⟩,⟨(R u113 Z2726 113),Z6348,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u3 Z530 3),Z3866,Z7358,(R u3 Z530 3)⟩,⟨(R Z1359 u122 122),Z5226,(R Z1359 u122 122),(R Z1359 u122 122)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z5879,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨Z2891,Z6490,Z2891,Z2891⟩⟩,⟨⟨Z695,Z4817,Z7546,Z695⟩,⟨(R u96 Z1547 96),Z5369,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2311,Z6064,Z2311,Z2311⟩,⟨Z3180,Z6715,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3464,Z6931,(R u65 Z238 65)⟩,⟨Z1040,Z4993,Z1040,Z1040⟩,⟨(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),Z5563,(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115)⟩,⟨(R u112 Z2476 112),Z6238,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z366,Z3677,(R Z7167 u122 122),Z366⟩,⟨Z1187,Z5138,Z1187,Z1187⟩,⟨Z1976,Z5792,Z1976,Z1976⟩,⟨Z2772,Z6384,Z2772,Z2772⟩⟩,⟨⟨Z574,Z4733,(R Z7385 u122 122),Z574⟩,⟨(R u32 Z1424 32),Z5259,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2171,Z5964,Z2171,Z2171⟩,⟨(R u123 Z3032 123),Z6566,(R u123 Z3032 123),(R u123 Z3032 123)⟩⟩,⟨⟨Z739,Z4869,Z7612,Z739⟩,⟨(R u32 Z1582 32),Z5399,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2337,Z6097,Z2337,Z2337⟩,⟨(R Z3236 u59 59),Z6747,(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3331,(R Z6803 u122 122),(R u65 Z65 65)⟩,⟨(R u112 (R u96 Z822 96) 112),Z4908,(R Z7675 u122 122),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1637 32),Z5454,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2377 112),Z6137,(R u112 Z2377 112),(R u112 Z2377 112)⟩⟩,⟨⟨Z286,Z3525,Z7021,Z286⟩,⟨(R Z1094 u81 81),Z5057,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1873,Z5624,Z1873,Z1873⟩,⟨Z2628,(R Z6284 u122 122),Z2628,Z2628⟩⟩,⟨⟨Z478,Z3761,Z7273,Z478⟩,⟨(R u96 Z1229 96),Z5178,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u99 Z2022 99),Z5831,(R u99 Z2022 99),(R u99 Z2022 99)⟩,⟨(R (R Z2808 u51 51) u53 53),Z6429,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4758,(R Z7450 u122 122),(R (R Z639 u5 5) u9 9)⟩,⟨Z1482,Z5290,Z1482,Z1482⟩,⟨(R u123 Z2231 123),Z6010,(R u123 Z2231 123),(R u123 Z2231 123)⟩,⟨(R u57 Z3111 57),Z6640,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨(R u3 Z150 3),Z3412,Z6863,(R u3 Z150 3)⟩,⟨(R Z932 u81 81),Z4926,Z7797,(R Z932 u81 81)⟩,⟨(R u96 Z1656 96),Z5490,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2411 48),Z6166,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨(R u3 Z306 3),Z3595,Z7067,(R u3 Z306 3)⟩,⟨Z1128,Z5075,Z1128,Z1128⟩,⟨Z1927,Z5727,Z1927,Z1927⟩,⟨(R Z2677 u115 115),Z6322,(R Z2677 u115 115),(R Z2677 u115 115)⟩⟩,⟨⟨(R Z507 u73 73),Z3829,Z7325,(R Z507 u73 73)⟩,⟨Z1325,Z5212,Z1325,Z1325⟩,⟨(R u112 Z2071 112),Z5863,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2843,Z6465,Z2843,Z2843⟩⟩,⟨⟨(R Z666 u73 73),Z4778,Z7496,(R Z666 u73 73)⟩,⟨(R u89 Z1511 89),Z5324,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u112 Z2279 112),Z6042,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3155,Z6685,Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3446,Z6900,(R Z189 u67 67)⟩,⟨Z1015,Z4956,(R Z7841 u122 122),Z1015⟩,⟨Z1756,Z5540,Z1756,Z1756⟩,⟨(R u48 Z2462 48),Z6206,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z346,Z3654,Z7145,Z346⟩,⟨Z1148,Z5108,Z1148,Z1148⟩,⟨Z1958,Z5758,Z1958,Z1958⟩,⟨Z2750,Z6354,Z2750,Z2750⟩⟩,⟨⟨Z545,Z3875,Z7371,Z545⟩,⟨(R u123 (R u89 Z1390 89) 123),Z5231,(R u123 (R u89 Z1390 89) 123),(R u123 (R u89 Z1390 89) 123)⟩,⟨Z2146,Z5934,Z2146,Z2146⟩,⟨(R u57 (R u49 Z2910 49) 57),Z6541,(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩⟩,⟨⟨Z706,Z4837,Z7551,Z706⟩,⟨(R u96 Z1557 96),Z5373,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2315,Z6074,Z2315,Z2315⟩,⟨Z3192,Z6726,Z3192,Z3192⟩⟩⟩,⟨⟨⟨Z261,Z3491,Z6941,Z261⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5015,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R Z1843 u35 35),Z5571,(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨(R u112 Z2480 112),Z6246,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z378,Z3686,Z7176,Z378⟩,⟨Z1193,Z5142,Z1193,Z1193⟩,⟨Z1992,Z5798,Z1992,Z1992⟩,⟨Z2776,(R Z6389 u122 122),Z2776,Z2776⟩⟩,⟨⟨Z588,Z4737,Z7394,Z588⟩,⟨(R u32 Z1431 32),Z5263,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2184,Z5970,Z2184,Z2184⟩,⟨(R u123 (R (R Z3047 u115 115) u121 121) 123),Z6604,(R u123 (R (R Z3047 u115 115) u121 121) 123),(R u123 (R (R Z3047 u115 115) u121 121) 123)⟩⟩,⟨⟨Z747,Z4875,Z7617,Z747⟩,⟨(R u96 Z1602 96),Z5411,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2341,Z6104,Z2341,Z2341⟩,⟨Z3251,Z6759,Z3251,Z3251⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3339,Z6821,(R u65 Z69 65)⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4913,Z7741,(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1644 96),Z5468,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2387 112),Z6144,(R u112 Z2387 112),(R u112 Z2387 112)⟩⟩,⟨⟨Z290,Z3533,Z7037,Z290⟩,⟨Z1102,Z5061,Z1102,Z1102⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5637,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2648,Z6294,Z2648,Z2648⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3794,Z7286,(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1238 96),Z5186,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2039 48),Z5836,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2821,Z6436,Z2821,Z2821⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4762,Z7469,(R (R Z644 u5 5) u9 9)⟩,⟨Z1490,Z5304,Z1490,Z1490⟩,⟨(R u48 Z2248 48),(R Z6018 u122 122),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u57 Z3118 57),Z6653,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨Z161,Z3418,Z6868,Z161⟩,⟨(R u3 Z942 3),Z4930,(R Z7805 u122 122),(R u3 Z942 3)⟩,⟨Z1723,Z5501,Z1723,Z1723⟩,⟨(R u112 Z2431 112),Z6174,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨(R u3 Z318 3),Z3615,Z7088,(R u3 Z318 3)⟩,⟨Z1134,Z5084,Z1134,Z1134⟩,⟨Z1934,Z5738,Z1934,Z1934⟩,⟨(R u113 Z2712 113),Z6328,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z511,Z3854,Z7336,Z511⟩,⟨(R Z1330 u25 25),Z5216,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2083,Z5867,Z2083,Z2083⟩,⟨Z2865,Z6472,Z2865,Z2865⟩⟩,⟨⟨Z671,Z4799,(R Z7509 u122 122),Z671⟩,⟨(R u32 Z1522 32),Z5333,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2286 112),Z6048,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3163,(R Z6692 u122 122),Z3163,Z3163⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3452,Z6920,(R u65 Z221 65)⟩,⟨Z1025,Z4964,Z1025,Z1025⟩,⟨(R Z1761 u97 97),Z5551,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u48 Z2467 48),Z6216,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨(R Z351 u67 67),Z3661,Z7153,(R Z351 u67 67)⟩,⟨Z1164,Z5116,Z1164,Z1164⟩,⟨Z1968,Z5765,Z1968,Z1968⟩,⟨(R (R Z2757 u50 50) u53 53),Z6364,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z3879,Z7376,(R (R Z560 u67 67) u73 73)⟩,⟨(R u89 Z1400 89),Z5238,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2156,Z5951,Z2156,Z2156⟩,⟨(R u57 Z2952 57),Z6549,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z719,Z4854,Z7563,Z719⟩,⟨(R u96 Z1561 96),Z5379,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2319,Z6080,Z2319,Z2319⟩,⟨Z3208,Z6735,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3498,Z6964,(R (R Z268 u2 2) u5 5)⟩,⟨Z1071,Z5022,Z1071,Z1071⟩,⟨(R u99 Z1847 99),Z5581,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u112 Z2484 112),Z6256,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z385,Z3710,Z7182,Z385⟩,⟨Z1198,Z5146,Z1198,Z1198⟩,⟨Z2001,Z5807,Z2001,Z2001⟩,⟨Z2780,Z6400,Z2780,Z2780⟩⟩,⟨⟨Z599,Z4742,Z7403,Z599⟩,⟨(R u96 Z1445 96),Z5267,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2188 u122 122),Z5981,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3066,Z6612,Z3066,Z3066⟩⟩,⟨⟨Z771,Z4881,(R Z7631 u122 122),Z771⟩,⟨(R u96 Z1606 96),Z5415,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2345,Z6112,Z2345,Z2345⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6769,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z3378,(R Z6826 u122 122),(R u3 (R u1 Z89 1) 3)⟩,⟨Z921,Z4917,Z7748,Z921⟩,⟨(R u96 Z1648 96),Z5474,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2402 48),Z6149,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z294,Z3542,Z7055,Z294⟩,⟨Z1116,Z5065,Z1116,Z1116⟩,⟨Z1901,Z5652,Z1901,Z1901⟩,⟨Z2668,Z6301,Z2668,Z2668⟩⟩,⟨⟨Z499,Z3818,Z7302,Z499⟩,⟨(R u96 Z1245 96),Z5192,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2047 48),Z5847,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2833,Z6446,Z2833,Z2833⟩⟩,⟨⟨Z652,Z4768,(R Z7476 u122 122),Z652⟩,⟨Z1500,Z5308,Z1500,Z1500⟩,⟨(R u48 Z2255 48),Z6029,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3134,(R Z6664 u122 122),Z3134,Z3134⟩⟩⟩,⟨⟨⟨Z181,Z3433,Z6884,Z181⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z4935,(R Z7820 u122 122),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5506,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2435 112),Z6185,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z329,Z3619,(R Z7104 u122 122),Z329⟩,⟨Z1140,Z5097,Z1140,Z1140⟩,⟨Z1945,Z5746,Z1945,Z1945⟩,⟨(R u113 Z2719 113),Z6336,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z519,Z3861,(R Z7340 u122 122),Z519⟩,⟨(R u89 Z1338 89),Z5220,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2110,Z5871,Z2110,Z2110⟩,⟨Z2876,(R Z6481 u122 122),Z2876,Z2876⟩⟩,⟨⟨Z679,Z4806,Z7530,Z679⟩,⟨(R u32 Z1533 32),Z5342,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2300,Z6054,Z2300,Z2300⟩,⟨Z3167,(R Z6705 u122 122),Z3167,Z3167⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3458,Z6926,(R u65 Z231 65)⟩,⟨Z1036,Z4982,Z1036,Z1036⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u115 115),Z5558,(R (R u99 (R Z1812 u97 97) 99) u115 115),(R (R u99 (R Z1812 u97 97) 99) u115 115)⟩,⟨(R u112 Z2472 112),Z6230,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z356,Z3668,(R Z7160 u122 122),Z356⟩,⟨Z1177,Z5127,Z1177,Z1177⟩,⟨Z1972,Z5784,Z1972,Z1972⟩,⟨Z2768,Z6377,Z2768,Z2768⟩⟩,⟨⟨Z565,Z3883,(R Z7380 u122 122),Z565⟩,⟨(R u123 Z1405 123),Z5248,(R u123 Z1405 123),(R u123 Z1405 123)⟩,⟨Z2164,Z5956,Z2164,Z2164⟩,⟨Z2959,Z6556,Z2959,Z2959⟩⟩,⟨⟨Z735,Z4862,Z7590,Z735⟩,⟨(R u32 Z1576 32),Z5388,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2331,Z6088,Z2331,Z2331⟩,⟨(R Z3232 u59 59),Z6741,(R Z3232 u59 59),(R Z3232 u59 59)⟩⟩⟩,⟨⟨⟨Z275,Z3510,Z6981,Z275⟩,⟨Z1078,Z5028,Z1078,Z1078⟩,⟨(R u99 Z1852 99),Z5585,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u121 121),Z6270,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u121 121),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u121 121)⟩⟩,⟨⟨Z401,Z3724,Z7202,Z401⟩,⟨(R u32 Z1209 32),Z5157,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u99 Z2010 99),Z5811,(R u99 Z2010 99),(R u99 Z2010 99)⟩,⟨Z2784,Z6410,Z2784,Z2784⟩⟩,⟨⟨Z614,Z4747,Z7410,Z614⟩,⟨(R u96 Z1452 96),Z5278,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R (R Z2214 u35 35) u59 59),Z5992,(R (R Z2214 u35 35) u59 59),(R (R Z2214 u35 35) u59 59)⟩,⟨(R Z3077 u59 59),(R Z6618 u122 122),(R Z3077 u59 59),(R Z3077 u59 59)⟩⟩,⟨⟨Z775,Z4900,(R Z7649 u122 122),Z775⟩,⟨(R u32 Z1628 32),Z5423,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2352 48),Z6118,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z6774,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z62 65),Z3322,(R Z6790 u122 122),(R u65 Z62 65)⟩,⟨(R u48 (R u32 Z797 32) 48),Z4905,Z7668,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1633 32),Z5439,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2364 48),Z6129,(R u48 Z2364 48),(R u48 Z2364 48)⟩⟩,⟨⟨Z283,Z3521,Z7016,Z283⟩,⟨(R Z1090 u81 81),Z5053,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1860,Z5618,Z1860,Z1860⟩,⟨(R u113 Z2555 113),Z6278,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z471,Z3758,Z7230,Z471⟩,⟨(R u32 Z1218 32),Z5164,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2019,Z5816,Z2019,Z2019⟩,⟨Z2796,Z6422,Z2796,Z2796⟩⟩,⟨⟨Z622,Z4754,(R Z7431 u122 122),Z622⟩,⟨Z1476,Z5284,Z1476,Z1476⟩,⟨Z2228,Z6004,Z2228,Z2228⟩,⟨(R u57 Z3106 57),Z6632,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z3395,Z6857,(R u3 (R u1 Z102 1) 3)⟩,⟨Z926,Z4922,(R Z7756 u122 122),Z926⟩,⟨(R u96 Z1653 96),Z5480,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2408 48),Z6156,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z299,Z3589,Z7062,Z299⟩,⟨Z1125,Z5070,Z1125,Z1125⟩,⟨(R Z1922 u97 97),Z5720,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨Z2674,Z6318,Z2674,Z2674⟩⟩,⟨⟨Z504,Z3826,Z7314,Z504⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5203,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2064 112),Z5852,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2839 u115 115),Z6461,(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨Z660,Z4774,Z7493,Z660⟩,⟨Z1508,Z5318,Z1508,Z1508⟩,⟨(R u112 Z2273 112),Z6037,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3152 u121 121),(R Z6677 u122 122),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩⟩,⟨⟨⟨Z186,Z3441,Z6894,Z186⟩,⟨Z1005,Z4950,Z7829,Z1005⟩,⟨Z1753,Z5534,Z1753,Z1753⟩,⟨(R u48 Z2458 48),Z6196,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z340,Z3639,Z7117,Z340⟩,⟨Z1145,Z5105,Z1145,Z1145⟩,⟨Z1955,Z5751,Z1955,Z1955⟩,⟨Z2734,Z6349,Z2734,Z2734⟩⟩,⟨⟨Z531,Z3868,(R Z7359 u122 122),Z531⟩,⟨Z1360,Z5227,Z1360,Z1360⟩,⟨Z2136,Z5883,Z2136,Z2136⟩,⟨Z2892,Z6492,Z2892,Z2892⟩⟩,⟨⟨Z697,Z4825,Z7547,Z697⟩,⟨(R u96 Z1548 96),Z5370,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2312,Z6070,Z2312,Z2312⟩,⟨Z3181,Z6719,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3465,Z6932,(R u65 Z239 65)⟩,⟨Z1041,Z5002,Z1041,Z1041⟩,⟨Z1818,Z5564,Z1818,Z1818⟩,⟨(R u112 Z2477 112),Z6242,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z372,Z3679,Z7169,Z372⟩,⟨Z1189,Z5139,Z1189,Z1189⟩,⟨Z1977,Z5794,Z1977,Z1977⟩,⟨Z2773,Z6385,Z2773,Z2773⟩⟩,⟨⟨Z580,Z4734,Z7388,Z580⟩,⟨(R u32 Z1425 32),Z5260,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2177,Z5965,Z2177,Z2177⟩,⟨(R u123 Z3035 123),Z6568,(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩,⟨⟨Z740,Z4871,Z7613,Z740⟩,⟨(R u96 Z1599 96),Z5408,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2338,Z6098,Z2338,Z2338⟩,⟨(R u123 Z3248 123),Z6748,(R u123 Z3248 123),(R u123 Z3248 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3333,Z6811,(R u65 Z66 65)⟩,⟨(R u112 (R u96 Z823 96) 112),Z4910,Z7677,(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1639 32),Z5455,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2378 112),Z6138,(R u112 Z2378 112),(R u112 Z2378 112)⟩⟩,⟨⟨Z287,Z3528,(R Z7024 u122 122),Z287⟩,⟨Z1095,Z5058,Z1095,Z1095⟩,⟨(R (R Z1892 u33 33) u53 53),Z5634,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2645,Z6289,Z2645,Z2645⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3762,Z7277,(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1232 96),Z5183,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2027,Z5832,Z2027,Z2027⟩,⟨(R (R Z2810 u51 51) u53 53),Z6430,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4759,Z7452,(R (R Z640 u5 5) u9 9)⟩,⟨Z1486,Z5293,Z1486,Z1486⟩,⟨(R u123 (R u99 Z2232 99) 123),Z6012,(R u123 (R u99 Z2232 99) 123),(R u123 (R u99 Z2232 99) 123)⟩,⟨(R u57 Z3112 57),(R Z6641 u122 122),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨Z158,Z3413,Z6864,Z158⟩,⟨(R Z933 u81 81),Z4927,Z7798,(R Z933 u81 81)⟩,⟨(R u96 Z1657 96),Z5493,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2428 112),Z6168,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z308,Z3596,Z7075,Z308⟩,⟨Z1130,Z5077,Z1130,Z1130⟩,⟨Z1930,Z5730,Z1930,Z1930⟩,⟨(R Z2678 u115 115),Z6323,(R Z2678 u115 115),(R Z2678 u115 115)⟩⟩,⟨⟨(R Z508 u73 73),Z3830,(R Z7329 u122 122),(R Z508 u73 73)⟩,⟨Z1327,Z5213,Z1327,Z1327⟩,⟨(R u112 Z2073 112),Z5864,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2853,Z6466,Z2853,Z2853⟩⟩,⟨⟨(R Z667 u73 73),Z4779,(R Z7498 u122 122),(R Z667 u73 73)⟩,⟨Z1512,Z5325,Z1512,Z1512⟩,⟨(R u112 Z2280 112),Z6044,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3156 u121 121),Z6686,(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3447,Z6901,(R Z190 u67 67)⟩,⟨Z1018,Z4957,(R Z7850 u122 122),Z1018⟩,⟨Z1757,Z5541,Z1757,Z1757⟩,⟨(R u48 Z2464 48),Z6208,(R u48 Z2464 48),(R u48 Z2464 48)⟩⟩,⟨⟨(R Z347 u67 67),Z3656,(R Z7149 u122 122),(R Z347 u67 67)⟩,⟨Z1160,Z5110,Z1160,Z1160⟩,⟨Z1959,Z5759,Z1959,Z1959⟩,⟨Z2754,Z6356,Z2754,Z2754⟩⟩,⟨⟨Z548,Z3876,Z7372,Z548⟩,⟨(R u123 Z1396 123),Z5233,(R u123 Z1396 123),(R u123 Z1396 123)⟩,⟨Z2150,(R Z5942 u122 122),Z2150,Z2150⟩,⟨(R u57 Z2947 57),Z6544,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z707,Z4850,(R Z7554 u122 122),Z707⟩,⟨(R u96 Z1558 96),Z5374,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2316,Z6076,Z2316,Z2316⟩,⟨Z3193,(R Z6728 u122 122),Z3193,Z3193⟩⟩⟩,⟨⟨⟨Z262,Z3493,Z6946,Z262⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5016,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1844,Z5577,Z1844,Z1844⟩,⟨(R u112 Z2481 112),Z6248,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z379,Z3701,Z7178,Z379⟩,⟨Z1195,Z5143,Z1195,Z1195⟩,⟨Z1993,Z5799,Z1993,Z1993⟩,⟨Z2777,(R Z6390 u122 122),Z2777,Z2777⟩⟩,⟨⟨Z590,Z4738,(R Z7396 u122 122),Z590⟩,⟨(R u32 Z1432 32),Z5264,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2185 u122 122),Z5974,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u123 (R Z3048 u121 121) 123),Z6606,(R u123 (R Z3048 u121 121) 123),(R u123 (R Z3048 u121 121) 123)⟩⟩,⟨⟨Z748,Z4876,(R Z7620 u122 122),Z748⟩,⟨(R u96 Z1603 96),Z5412,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2342,Z6106,Z2342,Z2342⟩,⟨(R u123 Z3255 123),Z6765,(R u123 Z3255 123),(R u123 Z3255 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3341,Z6822,(R u65 Z70 65)⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4914,Z7744,(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1645 96),Z5470,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2388 112),Z6145,(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨Z291,Z3534,Z7046,Z291⟩,⟨Z1104,Z5062,Z1104,Z1104⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5647,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R (R Z2651 u50 50) u51 51),Z6296,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z496,Z3810,Z7295,Z496⟩,⟨(R u96 Z1241 96),Z5187,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2041 48),Z5837,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2822,(R Z6437 u122 122),Z2822,Z2822⟩⟩,⟨⟨Z646,Z4763,Z7470,Z646⟩,⟨(R u89 Z1497 89),Z5305,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u48 Z2249 48),(R Z6020 u122 122),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3121,Z6656,Z3121,Z3121⟩⟩⟩,⟨⟨⟨Z178,Z3420,(R Z6871 u122 122),Z178⟩,⟨(R (R Z958 u17 17) u51 51),Z4932,Z7808,(R (R Z958 u17 17) u51 51)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5503,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2432 112),Z6177,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨(R u3 Z319 3),Z3616,Z7090,(R u3 Z319 3)⟩,⟨Z1137,Z5091,Z1137,Z1137⟩,⟨Z1937,Z5743,Z1937,Z1937⟩,⟨(R u113 Z2713 113),Z6330,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z512,Z3858,Z7337,Z512⟩,⟨Z1333,Z5217,Z1333,Z1333⟩,⟨Z2084,Z5868,Z2084,Z2084⟩,⟨Z2866,Z6473,Z2866,Z2866⟩⟩,⟨⟨Z676,Z4802,Z7511,Z676⟩,⟨(R u32 Z1523 32),Z5336,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2287 112),Z6050,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3164,Z6697,Z3164,Z3164⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3454,Z6922,(R u65 Z225 65)⟩,⟨Z1027,Z4965,Z1027,Z1027⟩,⟨(R Z1762 u97 97),Z5555,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u48 Z2468 48),Z6220,(R u48 Z2468 48),(R u48 Z2468 48)⟩⟩,⟨⟨(R Z352 u67 67),Z3663,Z7154,(R Z352 u67 67)⟩,⟨Z1167,Z5117,Z1167,Z1167⟩,⟨Z1969,Z5770,Z1969,Z1969⟩,⟨(R (R Z2759 u50 50) u53 53),Z6370,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨(R Z561 u73 73),Z3880,Z7377,(R Z561 u73 73)⟩,⟨(R u123 (R u89 Z1401 89) 123),Z5240,(R u123 (R u89 Z1401 89) 123),(R u123 (R u89 Z1401 89) 123)⟩,⟨Z2158,Z5953,Z2158,Z2158⟩,⟨(R u57 Z2953 57),Z6550,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z720,Z4857,(R Z7565 u122 122),Z720⟩,⟨(R u32 Z1573 32),Z5381,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2327,Z6081,Z2327,Z2327⟩,⟨(R Z3210 u122 122),Z6736,(R Z3210 u122 122),(R Z3210 u122 122)⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3501,(R Z6968 u122 122),(R (R Z269 u2 2) u5 5)⟩,⟨Z1072,Z5024,Z1072,Z1072⟩,⟨(R u99 Z1848 99),Z5582,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u112 Z2485 112),Z6262,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z386,Z3712,Z7184,Z386⟩,⟨Z1199,Z5147,Z1199,Z1199⟩,⟨(R Z2002 u35 35),Z5808,(R Z2002 u35 35),(R Z2002 u35 35)⟩,⟨Z2781,Z6402,Z2781,Z2781⟩⟩,⟨⟨Z605,Z4743,Z7404,Z605⟩,⟨(R u96 Z1446 96),Z5270,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2189,Z5982,Z2189,Z2189⟩,⟨Z3067,Z6613,Z3067,Z3067⟩⟩,⟨⟨Z772,Z4887,Z7644,Z772⟩,⟨(R u96 Z1607 96),Z5416,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2349 48),Z6113,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6771,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z3380,Z6828,(R u3 (R u1 Z90 1) 3)⟩,⟨Z922,Z4918,Z7749,Z922⟩,⟨(R u96 Z1649 96),Z5476,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2403 48),Z6150,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z295,Z3564,Z7056,Z295⟩,⟨Z1117,Z5066,Z1117,Z1117⟩,⟨Z1906,Z5658,Z1906,Z1906⟩,⟨Z2670,Z6302,Z2670,Z2670⟩⟩,⟨⟨Z500,Z3820,(R Z7304 u122 122),Z500⟩,⟨(R u96 Z1247 96),Z5197,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2048 48),Z5848,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2834 u115 115),Z6448,(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨Z653,Z4769,(R Z7480 u122 122),Z653⟩,⟨Z1502,Z5309,Z1502,Z1502⟩,⟨(R u48 Z2259 48),Z6030,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3141,Z6670,Z3141,Z3141⟩⟩⟩,⟨⟨⟨Z182,Z3434,Z6885,Z182⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z4936,Z7822,(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1749,Z5507,Z1749,Z1749⟩,⟨(R u112 Z2436 112),Z6186,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z330,Z3620,Z7106,Z330⟩,⟨Z1141,Z5100,Z1141,Z1141⟩,⟨Z1948,Z5747,Z1948,Z1948⟩,⟨(R u113 Z2720 113),(R Z6338 u122 122),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u3 Z520 3),Z3862,Z7354,(R u3 Z520 3)⟩,⟨(R u89 Z1339 89),Z5221,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨(R (R Z2130 u97 97) u121 121),Z5872,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z2887,(R Z6482 u122 122),Z2887,Z2887⟩⟩,⟨⟨Z680,Z4808,Z7539,Z680⟩,⟨(R u32 Z1534 32),Z5345,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2305,Z6056,Z2305,Z2305⟩,⟨Z3175,(R Z6706 u122 122),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3460,Z6927,(R u65 Z232 65)⟩,⟨Z1037,Z4984,Z1037,Z1037⟩,⟨(R u99 (R (R Z1813 u67 67) u97 97) 99),Z5559,(R u99 (R (R Z1813 u67 67) u97 97) 99),(R u99 (R (R Z1813 u67 67) u97 97) 99)⟩,⟨(R u112 Z2473 112),Z6232,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z357,Z3670,Z7162,Z357⟩,⟨Z1178,Z5128,Z1178,Z1178⟩,⟨Z1973,Z5785,Z1973,Z1973⟩,⟨Z2769,Z6378,Z2769,Z2769⟩⟩,⟨⟨Z567,Z3884,Z7382,Z567⟩,⟨(R u123 Z1406 123),Z5249,(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨Z2166,Z5958,Z2166,Z2166⟩,⟨Z2962,(R Z6557 u122 122),Z2962,Z2962⟩⟩,⟨⟨Z736,Z4863,(R Z7594 u122 122),Z736⟩,⟨(R u32 Z1578 32),Z5389,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2333,(R Z6089 u122 122),Z2333,Z2333⟩,⟨(R Z3233 u59 59),Z6742,(R Z3233 u59 59),(R Z3233 u59 59)⟩⟩⟩,⟨⟨⟨Z276,Z3512,Z6994,Z276⟩,⟨Z1082,Z5047,Z1082,Z1082⟩,⟨(R u99 Z1853 99),Z5586,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u113 Z2549 113),Z6272,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z403,Z3733,Z7211,Z403⟩,⟨(R u32 Z1210 32),Z5158,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u99 Z2014 99),Z5812,(R u99 Z2014 99),(R u99 Z2014 99)⟩,⟨Z2785,Z6412,Z2785,Z2785⟩⟩,⟨⟨Z616,Z4748,Z7416,Z616⟩,⟨(R u96 Z1456 96),Z5280,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u99 Z2217 99),Z5998,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z3078,(R Z6620 u122 122),Z3078,Z3078⟩⟩,⟨⟨Z777,Z4901,Z7651,Z777⟩,⟨(R u32 Z1629 32),Z5427,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2360 48),Z6120,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z6775,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z63 65),Z3326,Z6793,(R u65 Z63 65)⟩,⟨(R u112 (R u96 Z813 96) 112),Z4906,(R Z7670 u122 122),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1634 32),Z5441,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2375 112),Z6130,(R u112 Z2375 112),(R u112 Z2375 112)⟩⟩,⟨⟨Z284,Z3522,Z7017,Z284⟩,⟨(R Z1091 u81 81),Z5054,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1870,Z5621,Z1870,Z1870⟩,⟨(R u113 Z2558 113),Z6280,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z472,Z3759,Z7268,Z472⟩,⟨(R u32 Z1219 32),Z5167,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u99 Z2020 99),Z5819,(R u99 Z2020 99),(R u99 Z2020 99)⟩,⟨Z2797,Z6424,Z2797,Z2797⟩⟩,⟨⟨Z628,Z4755,Z7445,Z628⟩,⟨Z1480,Z5287,Z1480,Z1480⟩,⟨(R u123 (R u99 Z2229 99) 123),Z6006,(R u123 (R u99 Z2229 99) 123),(R u123 (R u99 Z2229 99) 123)⟩,⟨Z3108,Z6633,Z3108,Z3108⟩⟩⟩,⟨⟨⟨Z141,Z3397,Z6859,Z141⟩,⟨Z927,Z4923,(R Z7760 u122 122),Z927⟩,⟨(R u96 Z1654 96),Z5484,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2409 48),(R Z6158 u122 122),(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨Z300,Z3591,Z7063,Z300⟩,⟨Z1126,Z5071,Z1126,Z1126⟩,⟨(R Z1923 u97 97),Z5723,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R Z2675 u115 115),Z6320,(R Z2675 u115 115),(R Z2675 u115 115)⟩⟩,⟨⟨Z505,Z3827,Z7316,Z505⟩,⟨Z1307,Z5208,Z1307,Z1307⟩,⟨(R u112 Z2065 112),Z5859,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2840,Z6462,Z2840,Z2840⟩⟩,⟨⟨Z664,Z4775,Z7494,Z664⟩,⟨(R u89 Z1509 89),Z5320,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨(R u112 Z2274 112),Z6038,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3153 u121 121),(R Z6678 u122 122),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩⟩,⟨⟨⟨Z187,Z3443,Z6896,Z187⟩,⟨Z1010,Z4952,(R Z7831 u122 122),Z1010⟩,⟨Z1754,Z5537,Z1754,Z1754⟩,⟨(R u48 Z2460 48),Z6201,(R u48 Z2460 48),(R u48 Z2460 48)⟩⟩,⟨⟨Z341,Z3641,Z7130,Z341⟩,⟨Z1146,Z5106,Z1146,Z1146⟩,⟨Z1956,Z5752,Z1956,Z1956⟩,⟨Z2748,Z6350,Z2748,Z2748⟩⟩,⟨⟨(R Z535 u9 9),Z3873,Z7361,(R Z535 u9 9)⟩,⟨(R (R Z1383 u25 25) u59 59),Z5228,(R (R Z1383 u25 25) u59 59),(R (R Z1383 u25 25) u59 59)⟩,⟨Z2144,Z5895,Z2144,Z2144⟩,⟨(R u57 (R u49 Z2898 49) 57),Z6538,(R u57 (R u49 Z2898 49) 57),(R u57 (R u49 Z2898 49) 57)⟩⟩,⟨⟨Z702,Z4829,Z7548,Z702⟩,⟨(R u96 Z1549 96),Z5371,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2313,Z6072,Z2313,Z2313⟩,⟨Z3182,Z6723,Z3182,Z3182⟩⟩⟩,⟨⟨⟨Z244,Z3488,Z6934,Z244⟩,⟨Z1042,Z5007,Z1042,Z1042⟩,⟨Z1834,Z5565,Z1834,Z1834⟩,⟨(R u112 Z2478 112),Z6244,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z374,Z3680,(R Z7171 u122 122),Z374⟩,⟨Z1190,Z5140,Z1190,Z1190⟩,⟨Z1980,Z5795,Z1980,Z1980⟩,⟨Z2774,Z6386,Z2774,Z2774⟩⟩,⟨⟨Z581,Z4735,(R Z7389 u122 122),Z581⟩,⟨(R u32 Z1426 32),Z5261,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2180,Z5966,Z2180,Z2180⟩,⟨(R u123 Z3044 123),Z6601,(R u123 Z3044 123),(R u123 Z3044 123)⟩⟩,⟨⟨Z741,Z4872,Z7614,Z741⟩,⟨(R u96 Z1600 96),Z5409,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2339,Z6100,Z2339,Z2339⟩,⟨(R u123 Z3249 123),Z6756,(R u123 Z3249 123),(R u123 Z3249 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3335,(R Z6815 u122 122),(R u65 Z67 65)⟩,⟨Z883,Z4911,(R Z7679 u122 122),Z883⟩,⟨(R u32 Z1642 32),Z5459,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2385 112),Z6140,(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨Z288,Z3530,(R Z7028 u122 122),Z288⟩,⟨Z1099,Z5059,Z1099,Z1099⟩,⟨(R (R Z1893 u5 5) u33 33),Z5635,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨Z2646,Z6290,Z2646,Z2646⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3763,(R Z7280 u122 122),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1235 96),Z5184,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2035 48),Z5833,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2811 u53 53),Z6432,(R Z2811 u53 53),(R Z2811 u53 53)⟩⟩,⟨⟨(R Z642 u5 5),Z4760,Z7461,(R Z642 u5 5)⟩,⟨(R Z1488 u25 25),Z5298,(R Z1488 u25 25),(R Z1488 u25 25)⟩,⟨(R u99 Z2233 99),Z6014,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3115,(R Z6644 u122 122),Z3115,Z3115⟩⟩⟩,⟨⟨⟨Z159,Z3415,Z6865,Z159⟩,⟨(R Z934 u81 81),Z4928,Z7799,(R Z934 u81 81)⟩,⟨(R u96 Z1658 96),Z5498,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2429 112),Z6170,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z309,Z3613,Z7082,Z309⟩,⟨Z1131,Z5078,Z1131,Z1131⟩,⟨Z1931,Z5731,Z1931,Z1931⟩,⟨(R Z2679 u115 115),Z6324,(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨(R Z509 u73 73),Z3831,Z7333,(R Z509 u73 73)⟩,⟨(R Z1328 u25 25),Z5214,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨(R u112 Z2074 112),Z5865,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2861,Z6468,Z2861,Z2861⟩⟩,⟨⟨(R Z669 u73 73),Z4780,Z7505,(R Z669 u73 73)⟩,⟨Z1516,Z5330,Z1516,Z1516⟩,⟨(R u112 Z2281 112),Z6045,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3157 u121 121),Z6688,(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3449,Z6909,(R Z191 u67 67)⟩,⟨Z1019,Z4961,Z1019,Z1019⟩,⟨(R Z1759 u97 97),Z5547,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u48 Z2465 48),Z6210,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨(R Z348 u67 67),Z3658,Z7151,(R Z348 u67 67)⟩,⟨Z1161,Z5111,Z1161,Z1161⟩,⟨Z1960,Z5760,Z1960,Z1960⟩,⟨(R (R Z2755 u50 50) u53 53),Z6361,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z557,Z3877,Z7373,Z557⟩,⟨(R u89 Z1398 89),Z5236,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2153,(R Z5943 u122 122),Z2153,Z2153⟩,⟨(R u57 Z2949 57),Z6546,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z716,Z4851,(R Z7558 u122 122),Z716⟩,⟨(R u96 Z1559 96),Z5375,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2317,Z6077,Z2317,Z2317⟩,⟨(R Z3206 u122 122),Z6731,(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩⟩,⟨⟨⟨Z263,Z3495,Z6952,Z263⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5019,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R u99 Z1845 99),Z5579,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u112 Z2482 112),Z6253,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z380,Z3703,Z7180,Z380⟩,⟨Z1196,Z5144,Z1196,Z1196⟩,⟨Z1997,Z5800,Z1997,Z1997⟩,⟨Z2778,(R Z6392 u122 122),Z2778,Z2778⟩⟩,⟨⟨Z591,Z4740,Z7398,Z591⟩,⟨(R u96 Z1440 96),Z5265,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2186 u122 122),Z5978,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u123 (R (R Z3049 u115 115) u121 121) 123),Z6608,(R u123 (R (R Z3049 u115 115) u121 121) 123),(R u123 (R (R Z3049 u115 115) u121 121) 123)⟩⟩,⟨⟨Z749,Z4878,(R Z7624 u122 122),Z749⟩,⟨(R u96 Z1604 96),Z5413,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2343,Z6108,Z2343,Z2343⟩,⟨Z3261,Z6766,Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3372,Z6823,(R u65 Z71 65)⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4915,(R Z7745 u122 122),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1646 96),Z5472,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2389 112),Z6146,(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨Z292,Z3536,(R Z7050 u122 122),Z292⟩,⟨Z1105,Z5063,Z1105,Z1105⟩,⟨Z1899,Z5648,Z1899,Z1899⟩,⟨(R (R Z2652 u50 50) u51 51),Z6298,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z497,Z3813,Z7297,Z497⟩,⟨(R u96 Z1242 96),Z5188,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2044 48),Z5843,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2823,(R Z6440 u122 122),Z2823,Z2823⟩⟩,⟨⟨Z647,Z4766,(R Z7471 u122 122),Z647⟩,⟨(R u89 Z1498 89),Z5306,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u48 Z2253 48),Z6026,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u57 Z3124 57),Z6660,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩⟩,⟨⟨⟨Z179,Z3424,(R Z6875 u122 122),Z179⟩,⟨Z967,Z4933,(R Z7809 u122 122),Z967⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5504,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2433 112),Z6182,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z320,Z3617,(R Z7092 u122 122),Z320⟩,⟨Z1138,Z5093,Z1138,Z1138⟩,⟨Z1942,Z5744,Z1942,Z1942⟩,⟨(R u113 Z2714 113),Z6332,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u3 Z517 3),Z3859,Z7338,(R u3 Z517 3)⟩,⟨(R u89 Z1335 89),Z5218,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u57 Z2089 57),Z5869,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2867,Z6476,Z2867,Z2867⟩⟩,⟨⟨Z677,Z4804,Z7524,Z677⟩,⟨(R u32 Z1531 32),Z5337,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2292,Z6052,Z2292,Z2292⟩,⟨Z3165,Z6698,Z3165,Z3165⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3455,Z6924,(R u65 Z226 65)⟩,⟨Z1029,Z4969,Z1029,Z1029⟩,⟨(R Z1763 u97 97),Z5556,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u48 Z2469 48),(R Z6221 u122 122),(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z353,Z3665,(R Z7155 u122 122),Z353⟩,⟨Z1172,Z5120,Z1172,Z1172⟩,⟨Z1970,Z5771,Z1970,Z1970⟩,⟨Z2763,Z6372,Z2763,Z2763⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z3881,Z7378,(R (R Z562 u67 67) u73 73)⟩,⟨(R u123 (R u89 Z1402 89) 123),Z5242,(R u123 (R u89 Z1402 89) 123),(R u123 (R u89 Z1402 89) 123)⟩,⟨Z2159,Z5954,Z2159,Z2159⟩,⟨(R u57 Z2956 57),Z6552,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z721,Z4858,Z7571,Z721⟩,⟨(R u32 Z1574 32),Z5386,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2328,Z6084,Z2328,Z2328⟩,⟨Z3211,Z6738,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3505,Z6975,(R (R Z270 u2 2) u5 5)⟩,⟨Z1076,Z5025,Z1076,Z1076⟩,⟨(R u99 Z1850 99),Z5583,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u112 Z2487 112),Z6266,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z391,Z3716,(R Z7185 u122 122),Z391⟩,⟨Z1200,Z5150,Z1200,Z1200⟩,⟨(R u99 Z2004 99),Z5809,(R u99 Z2004 99),(R u99 Z2004 99)⟩,⟨Z2782,Z6404,Z2782,Z2782⟩⟩,⟨⟨Z612,Z4744,Z7406,Z612⟩,⟨(R u96 Z1450 96),Z5272,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2211 u35 35),Z5984,(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨(R Z3074 u59 59),Z6616,(R Z3074 u59 59),(R Z3074 u59 59)⟩⟩,⟨⟨Z773,Z4888,Z7645,Z773⟩,⟨(R u96 Z1608 96),Z5417,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2350 48),Z6114,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z6772,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z3392,Z6841,(R u3 (R u1 Z91 1) 3)⟩,⟨Z923,Z4919,Z7750,Z923⟩,⟨(R u96 Z1650 96),Z5477,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2404 48),Z6152,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨Z296,Z3566,Z7058,Z296⟩,⟨Z1119,Z5067,Z1119,Z1119⟩,⟨(R Z1918 u97 97),Z5707,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2671,Z6304,Z2671,Z2671⟩⟩,⟨⟨Z501,Z3823,Z7307,Z501⟩,⟨(R u89 Z1281 89),Z5198,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u48 Z2050 48),Z5849,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2835 u115 115),Z6453,(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨Z654,Z4770,(R Z7487 u122 122),Z654⟩,⟨(R u89 Z1503 89),Z5310,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u48 Z2260 48),Z6032,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3146,Z6672,Z3146,Z3146⟩⟩⟩,⟨⟨⟨Z183,Z3436,Z6887,Z183⟩,⟨Z989,Z4939,(R Z7824 u122 122),Z989⟩,⟨Z1750,Z5508,Z1750,Z1750⟩,⟨(R u112 Z2437 112),Z6188,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z334,Z3632,Z7111,Z334⟩,⟨Z1142,Z5101,Z1142,Z1142⟩,⟨Z1950,Z5748,Z1950,Z1950⟩,⟨(R u113 Z2724 113),(R Z6340 u122 122),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z522,Z3863,Z7355,Z522⟩,⟨(R u89 Z1341 89),Z5224,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z5874,(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨Z2888,(R Z6484 u122 122),Z2888,Z2888⟩⟩,⟨⟨Z693,Z4811,(R Z7543 u122 122),Z693⟩,⟨(R u32 Z1535 32),Z5363,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2308,Z6061,Z2308,Z2308⟩,⟨Z3176,(R Z6708 u122 122),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3462,Z6928,(R u65 Z233 65)⟩,⟨Z1038,Z4989,Z1038,Z1038⟩,⟨(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),Z5561,(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115)⟩,⟨(R u112 Z2474 112),Z6234,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z360,Z3672,(R Z7164 u122 122),Z360⟩,⟨Z1184,Z5131,Z1184,Z1184⟩,⟨Z1974,Z5787,Z1974,Z1974⟩,⟨Z2770,Z6380,Z2770,Z2770⟩⟩,⟨⟨Z569,Z3885,Z7383,Z569⟩,⟨(R u32 Z1419 32),Z5253,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2167,Z5960,Z2167,Z2167⟩,⟨Z2965,(R Z6558 u122 122),Z2965,Z2965⟩⟩,⟨⟨Z737,Z4867,Z7605,Z737⟩,⟨(R u32 Z1580 32),Z5393,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2334,(R Z6090 u122 122),Z2334,Z2334⟩,⟨(R Z3234 u59 59),Z6743,(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩⟩,⟨⟨⟨Z277,Z3514,(R Z6998 u122 122),Z277⟩,⟨Z1083,Z5050,Z1083,Z1083⟩,⟨(R u99 Z1854 99),Z5603,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u113 Z2551 113),Z6273,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z404,Z3735,Z7217,Z404⟩,⟨(R u32 Z1212 32),Z5160,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u99 Z2015 99),Z5813,(R u99 Z2015 99),(R u99 Z2015 99)⟩,⟨Z2786,Z6417,Z2786,Z2786⟩⟩,⟨⟨Z617,Z4749,(R Z7420 u122 122),Z617⟩,⟨(R u96 Z1457 96),Z5281,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u123 (R u99 Z2223 99) 123),Z6001,(R u123 (R u99 Z2223 99) 123),(R u123 (R u99 Z2223 99) 123)⟩,⟨(R u123 Z3087 123),Z6625,(R u123 Z3087 123),(R u123 Z3087 123)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4902,Z7660,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1630 32),Z5429,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2361 48),Z6121,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z6776 u122 122),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41414 ok41414)
