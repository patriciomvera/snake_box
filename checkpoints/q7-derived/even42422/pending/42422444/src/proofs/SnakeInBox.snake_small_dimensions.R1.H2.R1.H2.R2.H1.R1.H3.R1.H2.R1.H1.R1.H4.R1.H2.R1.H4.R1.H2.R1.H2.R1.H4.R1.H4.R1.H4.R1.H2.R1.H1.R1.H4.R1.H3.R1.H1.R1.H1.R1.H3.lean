import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s37809 : Store4 := (node (node (node (node (node (node (lf 1155209) (lf 3359035) (lf 1125977980356149262) (lf 1155209)) (node (lf 128655344124075) (lf 7822194192156302082076) (lf 1062957271447388228) (lf 128655344124075)) (node (lf 57729796874311) (lf 9371909855430677545006) (lf 57729796874311) (lf 57729796874311)) (node (lf 1777873) (lf 137447611514930) (lf 1777873) (lf 1777873))) (node (node (lf 26939175837705) (lf 5829855753602429288464) (lf 738672807764066326) (lf 26939175837705)) (node (lf 8781505959783715618958) (lf 7895963155152276619294) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130306960629901) (lf 9298122893429356281928) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104127393965) (lf 693629112761401352) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 49480036745243) (lf 7527082309176361648144) (lf 7231889378995314442276) (lf 49480036745243)) (node (lf 8120639513) (lf 9372026940224896368670) (lf 8120639513) (lf 8120639513)) (node (lf 5839167571) (lf 1062938032141598732) (lf 5839167571) (lf 5839167571)) (node (lf 16913465556) (lf 7305577262904345001996) (lf 16913465556) (lf 16913465556))) (node (node (lf 29140078370853) (lf 7600842268271616311320) (lf 1044928579018047530) (lf 29140078370853)) (node (lf 8523341879) (lf 7527082324569524437036) (lf 8523341879) (lf 8523341879)) (node (lf 138003407790235) (lf 1044923634571608090) (lf 138003407790235) (lf 138003407790235)) (node (lf 16980484317) (lf 1062926485121810444) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 21991843299337) (lf 3457359) (lf 8560027921910960783380) (lf 21991843299337)) (node (lf 97318390292621) (lf 7600869292068403839004) (lf 1044946171204354122) (lf 97318390292621)) (node (lf 128107668906181) (lf 9371846808334429126708) (lf 128107668906181) (lf 128107668906181)) (node (lf 15503777959) (lf 108860308865094) (lf 15503777959) (lf 15503777959))) (node (node (lf 46731190542357) (lf 6862891436130552741904) (lf 9224281846451064619030) (lf 46731190542357)) (node (lf 11879686313) (lf 9150368773764572102686) (lf 11879686313) (lf 11879686313)) (node (lf 61028197556239) (lf 9372081014206750490710) (lf 61028197556239) (lf 61028197556239)) (node (lf 132507192090831) (lf 7231871349203642138632) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 33537051025421) (lf 8855337954478412857360) (lf 882795692421578788) (lf 33537051025421)) (node (lf 67624193450011) (lf 9371729708147047514152) (lf 67624193450011) (lf 67624193450011)) (node (lf 47834326425623) (lf 1044923633766301710) (lf 47834326425623) (lf 47834326425623)) (node (lf 139654621479094) (lf 9224065668171392303116) (lf 139654621479094) (lf 139654621479094))) (node (node (lf 100617059377319) (lf 7527172385566955733016) (lf 8560199070791429079082) (lf 100617059377319)) (node (lf 499769) (lf 8043618180232095678508) (lf 499769) (lf 499769)) (node (lf 8389369885) (lf 909817295487451172) (lf 8389369885) (lf 8389369885)) (node (lf 1056889) (lf 675618014934253582) (lf 1056889) (lf 1056889)))) (node (node (node (lf 24191134990349) (lf 3473761) (lf 891794094777843732) (lf 24191134990349)) (node (lf 8707709974640019669132) (lf 8855274910680699322396) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 120410416455883) (lf 7822338321638029361206) (lf 120410416455883) (lf 120410416455883)) (node (lf 1117024664621465800) (lf 137447611514962) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 29688827412503) (lf 9371657637358869921808) (lf 882790193923768346) (lf 29688827412503)) (node (lf 33538661720085) (lf 7600896314765679738910) (lf 33538661720085) (lf 33538661720085)) (node (lf 131405532717199) (lf 882794046778015752) (lf 131405532717199) (lf 131405532717199)) (node (lf 8855513644349823500462) (lf 1044909887320375304) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1302559) (lf 7379400274593406222360) (lf 1071946878650302500) (lf 1302559)) (node (lf 1126004373065261210) (lf 9371783751342576058408) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 5973286937) (lf 891794098737430548) (lf 5973286937) (lf 5973286937)) (node (lf 69827377979483) (lf 7231889365801174908940) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 57727112241161) (lf 9372026936926361485336) (lf 1126007667169984562) (lf 57727112241161)) (node (lf 1515681) (lf 8043708252224643252268) (lf 1515681) (lf 1515681)) (node (lf 6376054863) (lf 882796795087323174) (lf 6376054863) (lf 6376054863)) (node (lf 3522833) (lf 747675606824828942) (lf 3522833) (lf 3522833)))) (node (node (node (lf 43433863667727) (lf 3539321) (lf 8560199058696801173524) (lf 43433863667727)) (node (lf 131403519221931) (lf 7896161312436369653788) (lf 131403519221931) (lf 131403519221931)) (node (lf 59928551661581) (lf 8043699252721969889338) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930637) (lf 8559928836122088685576) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 84628054252200188107210760) (lf 7600833256674315042832) (lf 1044919782925287450) (lf 84628054252200188107210760)) (node (lf 101717107859607) (lf 8855364983772758523934) (lf 101717107859607) (lf 101717107859607)) (node (lf 5436448841) (lf 738678858970333196) (lf 5436448841) (lf 5436448841)) (node (lf 132507191877809) (lf 8707908112678497615880) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 122606218076303) (lf 9297870665461944008728) (lf 1062940778772709414) (lf 122606218076303)) (node (lf 12685107357) (lf 8043735271623384268840) (lf 12685107357) (lf 12685107357)) (node (lf 52232909905947) (lf 1044923634303172630) (lf 52232909905947) (lf 52232909905947)) (node (lf 1144052860663316666) (lf 882782498282045452) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 6789194545579406164104) (lf 9297870667660967264284) (lf 1062977062656868402) (lf 6789194545579406164104)) (node (lf 47834058006599) (lf 9297978763947629002798) (lf 47834058006599) (lf 47834058006599)) (node (lf 778333) (lf 93467146076202) (lf 778333) (lf 778333)) (node (lf 3522847) (lf 1062927584633176078) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1220749) (lf 3375425) (lf 8781713106670514438158) (lf 1220749)) (node (lf 24741897609229) (lf 6715398554930970476572) (lf 9224434994127162933316) (lf 24741897609229)) (node (lf 57730333745221) (lf 7527091336166825705524) (lf 57730333745221) (lf 57730333745221)) (node (lf 9445732885817342951584) (lf 107757643005985) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 82209907429036952849072140) (lf 6641512492847125954576) (lf 765694403380854806) (lf 82209907429036952849072140)) (node (lf 3288719377) (lf 6862963501421172195358) (lf 3288719377) (lf 3288719377)) (node (lf 8707854109071898132620) (lf 9298140910026889052236) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1135037413930401964) (lf 8781343808202534502408) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 120407194837147) (lf 7379517363785671557136) (lf 8560054952304818077732) (lf 120407194837147)) (node (lf 16711622839) (lf 7379472340983537303592) (lf 16711622839) (lf 16711622839)) (node (lf 1744981) (lf 725164211931660302) (lf 1744981) (lf 1744981)) (node (lf 17114800359) (lf 8707529812508821061644) (lf 17114800359) (lf 17114800359))) (node (node (lf 3490021413) (lf 6715425574329711493144) (lf 7305793452179133595690) (lf 3490021413)) (node (lf 12819325111) (lf 9371756731943835041836) (lf 12819325111) (lf 12819325111)) (node (lf 9224371956933029609626) (lf 747687700647411745) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 69827243663423) (lf 8781695091172493295628) (lf 69827243663423) (lf 69827243663423)))) (node (node (node (lf 11342585993) (lf 3473749) (lf 747678905359712276) (lf 11342585993)) (node (lf 103915460059277) (lf 7527091322972686172188) (lf 8707908148962381332554) (lf 103915460059277)) (node (lf 8560262142083443769540) (lf 9371864822732938641460) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129453998121) (lf 111061479604298) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 46182978224149) (lf 8043483056850111528976) (lf 1125982378402660374) (lf 46182978224149)) (node (lf 16174686377) (lf 7379508364282998194206) (lf 16174686377) (lf 16174686377)) (node (lf 61029271330831) (lf 88520619204628) (lf 61029271330831) (lf 61029271330831)) (node (lf 132507192058031) (lf 765686706799460360) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 85837127663781805736280084) (lf 7896125277042280857616) (lf 9224254832549881741348) (lf 85837127663781805736280084)) (node (lf 67623924883483) (lf 7822230227550390878248) (lf 67623924883483) (lf 67623924883483)) (node (lf 119311441649815) (lf 725164212334313492) (lf 119311441649815) (lf 119311441649815)) (node (lf 1693423836756377656) (lf 7231862344203410636812) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 100067236446375) (lf 9298059816646293913624) (lf 1062942977796227114) (lf 100067236446375)) (node (lf 1056825) (lf 7822320301741961707564) (lf 1056825) (lf 1056825)) (node (lf 14832853149) (lf 1044925284308811812) (lf 14832853149) (lf 14832853149)) (node (lf 2105593) (lf 7231817309306648477710) (lf 2105593) (lf 2105593)))) (node (node (node (lf 10537279629) (lf 3375473) (lf 1062930883168059412) (lf 10537279629)) (node (lf 26941189349391) (lf 7896107269240841109532) (lf 26941189349391) (lf 26941189349391)) (node (lf 128656686547147) (lf 9298086854736732602422) (lf 128656686547147) (lf 128656686547147)) (node (lf 1117024664621220008) (lf 1126030759531855982) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 118209782161559) (lf 7527028265980833103888) (lf 1044919782925025306) (lf 118209782161559)) (node (lf 12416622757) (lf 8855274911780210950174) (lf 12416622757) (lf 12416622757)) (node (lf 131406606491791) (lf 74772293885960) (lf 131406606491791) (lf 131406606491791)) (node (lf 1974385) (lf 882780299258789896) (lf 1974385) (lf 1974385))) (node (node (lf 34636696870927) (lf 8043483061248158040088) (lf 9224434976534976888868) (lf 34636696870927)) (node (lf 4094124085) (lf 8855337967672552390696) (lf 4094124085) (lf 4094124085)) (node (lf 16711885015) (lf 1044923634168954900) (lf 16711885015) (lf 16711885015)) (node (lf 68727731871803) (lf 8781415867995595816972) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 89464347826477860678565896) (lf 6420178592157042720796) (lf 1062958370958917682) (lf 89464347826477860678565896)) (node (lf 1613893) (lf 9371900847131911159852) (lf 1613893) (lf 1613893)) (node (lf 6375989279) (lf 1044926383820439590) (lf 6375989279) (lf 6375989279)) (node (lf 3473689) (lf 765690005334343694) (lf 3473689) (lf 3473689)))) (node (node (node (lf 42884040736783) (lf 3441021) (lf 1062930883168321556) (lf 42884040736783)) (node (lf 96218744414351) (lf 8855401011470265925660) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912724082885) (lf 8043708259921224646714) (lf 114912724082885) (lf 114912724082885)) (node (lf 68177238007852) (lf 6124985639985762959368) (lf 68177238007852) (lf 68177238007852))) (node (node (lf 119309428007049) (lf 8855211853688846254096) (lf 8707908122574102265882) (lf 119309428007049)) (node (lf 12819292327) (lf 8043735266125826129950) (lf 12819292327) (lf 12819292327)) (node (lf 7583965201) (lf 88520081686540) (lf 7583965201) (lf 7583965201)) (node (lf 9445818464107210014928) (lf 6272532573176966791180) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 8191210140627843104910) (lf 7379454317788934766616) (lf 8560172046994641551398) (lf 8191210140627843104910)) (node (lf 16980091061) (lf 9371927866530652176424) (lf 16980091061) (lf 16980091061)) (node (lf 50033349713947) (lf 1125988427595989014) (lf 50033349713947) (lf 50033349713947)) (node (lf 68727732019293) (lf 9224254819355742208012) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 8560118009301034123400) (lf 7379454319987958022172) (lf 1126029657402867762) (lf 8560118009301034123400)) (node (lf 5772001351) (lf 7822320302841473335342) (lf 5772001351) (lf 5772001351)) (node (lf 1056857) (lf 1125993376136511530) (lf 1056857) (lf 1056857)) (node (lf 3457325) (lf 882783597793673230) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1613973) (lf 3506497) (lf 9224047658170929299476) (lf 1613973)) (node (lf 59926672416805) (lf 7600842270470639566876) (lf 8707773038774536716358) (lf 59926672416805)) (node (lf 119310502125765) (lf 7527109350565335220276) (lf 119310502125765) (lf 119310502125765)) (node (lf 1908967) (lf 1044942874347372612) (lf 1908967) (lf 1908967))) (node (node (lf 97316511015053) (lf 7600743184681767469072) (lf 909809593067388950) (lf 97316511015053)) (node (lf 7583703085) (lf 9297933719155262193694) (lf 7583703085) (lf 7583703085)) (node (lf 44535523139655) (lf 9298122896727891165262) (lf 44535523139655) (lf 44535523139655)) (node (lf 69826572574767) (lf 7305649318299359805448) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 119857371906203) (lf 9371765723749927010320) (lf 891802890870865956) (lf 119857371906203)) (node (lf 16711622809) (lf 7895981175048344272936) (lf 16711622809) (lf 16711622809)) (node (lf 12544200349672429731908) (lf 88520215904270) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 16711999671) (lf 675616915422625804) (lf 16711999671) (lf 16711999671))) (node (node (lf 98967590600869) (lf 7600878297068635340824) (lf 8707746001783609655338) (lf 98967590600869)) (node (lf 12819292335) (lf 7600878308063751618604) (lf 12819292335) (lf 12819292335)) (node (lf 6241869901) (lf 765702107411333156) (lf 6241869901) (lf 6241869901)) (node (lf 14093889002892771967038) (lf 666610815679496206) (lf 14093889002892771967038) (lf 14093889002892771967038)))) (node (node (node (lf 13490266249) (lf 3539287) (lf 7231889370199221420052) (lf 13490266249)) (node (lf 130304007577741) (lf 9297978754052024352796) (lf 1062977062656868434) (lf 130304007577741)) (node (lf 8560262142083443769480) (lf 9371927873127721943092) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 65977744687144) (lf 1071967772794011722) (lf 65977744687144) (lf 65977744687144))) (node (node (lf 14295474325) (lf 6862900443329807499280) (lf 7305649328194964455450) (lf 14295474325)) (node (lf 3959857203) (lf 7379517371482252951582) (lf 3959857203) (lf 3959857203)) (node (lf 131405666967755) (lf 725156514947497992) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203773485263) (lf 765686708946944008) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 103914386186389) (lf 7822347307946563190800) (lf 8781541981979301953572) (lf 103914386186389)) (node (lf 138001394393259) (lf 7527091329569755938856) (lf 138001394393259) (lf 138001394393259)) (node (lf 14430036119) (lf 1157516373631746068) (lf 14430036119) (lf 14430036119)) (node (lf 2040025) (lf 8707601870102859120652) (lf 2040025) (lf 2040025))) (node (node (lf 126456052433063) (lf 9298086838244058185752) (lf 8781695107665167712298) (lf 126456052433063)) (node (lf 1564857) (lf 7600977387255553949740) (lf 1564857) (lf 1564857)) (node (lf 16980353229) (lf 1157562554194542628) (lf 16980353229) (lf 16980353229)) (node (lf 3482023) (lf 8559982882616152113166) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13758603405) (lf 3506545) (lf 7453367392674450538516) (lf 13758603405)) (node (lf 34637770743823) (lf 7896125283639350624284) (lf 34637770743823) (lf 34637770743823)) (node (lf 44535388921869) (lf 9371900852629469298742) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906726059) (lf 630578720125583368) (lf 15906726059) (lf 15906726059))) (node (node (lf 963870386419859607) (lf 8043537100045640073232) (lf 882790194863439898) (lf 963870386419859607)) (node (lf 1499191) (lf 7896107270340352737310) (lf 1499191) (lf 1499191)) (node (lf 8781650092566125297806) (lf 1062938031873163272) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 111225898279995991998988336) (lf 909801897023062024) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 52228882882575) (lf 6862900447727854010392) (lf 765703201621360678) (lf 52228882882575)) (node (lf 4094074925) (lf 7896125290236420390952) (lf 4094074925) (lf 4094074925)) (node (lf 14564368537) (lf 738678859641421846) (lf 14564368537) (lf 14564368537)) (node (lf 8255135803) (lf 909804095509250060) (lf 8255135803) (lf 8255135803))) (node (node (lf 128104447402149) (lf 7379409283991684235292) (lf 1044946171204288562) (lf 128104447402149)) (node (lf 5100863557) (lf 7527082325669036064814) (lf 5100863557) (lf 5100863557)) (node (lf 17114587355) (lf 93461844148257) (lf 17114587355) (lf 17114587355)) (node (lf 3391773) (lf 765690007481827342) (lf 3391773) (lf 3391773)))) (node (node (node (lf 113260302041231) (lf 3359103) (lf 8781695095570539806740) (lf 113260302041231)) (node (lf 131403384971407) (lf 9150566931048665137180) (lf 131403384971407) (lf 131403384971407)) (node (lf 130305886871749) (lf 9150566947541339553850) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057873101) (lf 666607517144612872) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 7969822190145161576584) (lf 6715398548333900709904) (lf 7231871364596804927524) (lf 7969822190145161576584)) (node (lf 3825655861) (lf 8855401012569777553438) (lf 3825655861) (lf 3825655861)) (node (lf 14027448465) (lf 891801246301208588) (lf 14027448465) (lf 14027448465)) (node (lf 9445818463007429755056) (lf 7453124193896525578252) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 270365) (lf 9297915701458217795608) (lf 1044926379995054118) (lf 270365)) (node (lf 9298010295745849426076) (lf 6862972516317008347180) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 104576584825608357357961242) (lf 84665751052314) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14020102025499227553852) (lf 8707754992490189996044) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 31888924573739) (lf 8043537106642709839900) (lf 8560181070686570725444) (lf 31888924573739)) (node (lf 126457663258823) (lf 9371864819434403758126) (lf 126457663258823) (lf 126457663258823)) (node (lf 1827037) (lf 5503336481) (lf 1827037) (lf 1827037)) (node (lf 3457327) (lf 7453376396575170412558) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 22541666230281) (lf 3391821) (lf 8559982885914686996500) (lf 22541666230281)) (node (lf 59927477723149) (lf 9297942725255005323292) (lf 1071965570347974726) (lf 59927477723149)) (node (lf 114912455614601) (lf 7527172400960118521908) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911047) (lf 1126007667640188996) (lf 16040911047) (lf 16040911047))) (node (node (lf 7674638256168252850312) (lf 6198808649475800924176) (lf 1071939182068645910) (lf 7674638256168252850312)) (node (lf 11879702701) (lf 6862972508620426952734) (lf 11879702701) (lf 11879702701)) (node (lf 52232104534087) (lf 9298122900026426048596) (lf 52232104534087) (lf 52232104534087)) (node (lf 69276749652014) (lf 8781388844198808289288) (lf 69276749652014) (lf 69276749652014))) (node (node (lf 1286173) (lf 7527172381168909221904) (lf 1062939679261081636) (lf 1286173)) (node (lf 33539064422427) (lf 7527055300772736909352) (lf 33539064422427) (lf 33539064422427)) (node (lf 14832804037) (lf 909815644944941070) (lf 14832804037) (lf 14832804037)) (node (lf 17114521783) (lf 7231817308207136849932) (lf 17114521783) (lf 17114521783))) (node (node (lf 29689901285415) (lf 9297978751853001097240) (lf 8560181056392919564330) (lf 29689901285415)) (node (lf 17114325167) (lf 7379535393577343860780) (lf 17114325167) (lf 17114325167)) (node (lf 8389369941) (lf 882795691481792545) (lf 8389369941) (lf 8389369941)) (node (lf 140204578824383) (lf 6051207674188580175886) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 24740957921293) (lf 3539291) (lf 8560054943508725055508) (lf 24740957921293)) (node (lf 6936768500368374268044) (lf 7600896313666168111132) (lf 1126029657402867794) (lf 6936768500368374268044)) (node (lf 49483258363979) (lf 7822320307239519846454) (lf 49483258363979) (lf 49483258363979)) (node (lf 136905372803273) (lf 129751030005842) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 30238650343447) (lf 7822131135164449013776) (lf 765696602404110362) (lf 30238650343447)) (node (lf 31339638579237) (lf 9297978755151535980574) (lf 31339638579237) (lf 31339638579237)) (node (lf 122609439695047) (lf 738678858701897736) (lf 122609439695047) (lf 122609439695047)) (node (lf 131407143362735) (lf 882780298319118344) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 121508719730837) (lf 6346382606463792283672) (lf 8781559996377811468324) (lf 121508719730837)) (node (lf 138001528610971) (lf 9371765736944066543656) (lf 138001528610971) (lf 138001528610971)) (node (lf 5973401625) (lf 81372517908500) (lf 5973401625) (lf 5973401625)) (node (lf 16712016089) (lf 7453232280287582666764) (lf 16712016089) (lf 16712016089))) (node (node (lf 22542605918217) (lf 8855401009271242670104) (lf 107757643006002) (lf 22542605918217)) (node (lf 1548465) (lf 8855355984270085161004) (lf 1548465) (lf 1548465)) (node (lf 6376087639) (lf 91270270042150) (lf 6376087639) (lf 6376087639)) (node (lf 3408145) (lf 738668407570071566) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1171471) (lf 3424633) (lf 891794095583313940) (lf 1171471)) (node (lf 91276186993368266130636814) (lf 7896134290838605381660) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 51132458688525) (lf 9372080996614564446262) (lf 51132458688525) (lf 51132458688525)) (node (lf 16846250187) (lf 639585917232857096) (lf 16846250187) (lf 16846250187))) (node (node (lf 13745439023113) (lf 6715389541134645952528) (lf 9224254827052323602458) (lf 13745439023113)) (node (lf 30239992635415) (lf 8043699237328807100446) (lf 30239992635415) (lf 30239992635415)) (node (lf 5436465229) (lf 725160913262510092) (lf 5436465229) (lf 5436465229)) (node (lf 132507192107217) (lf 1044909887320637448) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 87421577519247) (lf 7822131139562495524888) (lf 891803990382493734) (lf 87421577519247)) (node (lf 8389107757) (lf 8043708250025619996712) (lf 8389107757) (lf 8389107757)) (node (lf 1794139) (lf 882794047717539862) (lf 1794139) (lf 1794139)) (node (lf 140204578660539) (lf 1071933684510507020) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 128105521160359) (lf 7895918118056491204636) (lf 127550328815666) (lf 128105521160359)) (node (lf 13758963909) (lf 7379517380278345973806) (lf 13758963909) (lf 13758963909)) (node (lf 14967038111) (lf 891806195512819754) (lf 14967038111) (lf 14967038111)) (node (lf 3522845) (lf 891790796242960398) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1187857) (lf 3473791) (lf 693636809342795798) (lf 1187857)) (node (lf 7010555477762724118670) (lf 6715371534432717832222) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130305886871693) (lf 8855355999663247949896) (lf 130305886871693) (lf 130305886871693)) (node (lf 130307900154029) (lf 9224038644374604775432) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 50029859676187) (lf 7822203192758487072784) (lf 8560036937906308562980) (lf 50029859676187)) (node (lf 3825639465) (lf 9150566932148176764958) (lf 3825639465) (lf 3825639465)) (node (lf 16174948553) (lf 76974471659532) (lf 16174948553) (lf 16174948553)) (node (lf 16980582613) (lf 8781289767206029213708) (lf 16980582613) (lf 16980582613))) (node (node (lf 1319069) (lf 7527046284777389129752) (lf 882798990016790570) (lf 1319069)) (node (lf 4228341791) (lf 7822203208151649861676) (lf 4228341791) (lf 4228341791)) (node (lf 138003542139035) (lf 891801247240732698) (lf 138003542139035) (lf 138003542139035)) (node (lf 16980599021) (lf 8707773006888699510796) (lf 16980599021) (lf 16980599021))) (node (node (lf 102816082665643) (lf 6862963500321660567580) (lf 8560199085085080240196) (lf 102816082665643)) (node (lf 44535120453701) (lf 7896161322331974303790) (lf 44535120453701) (lf 44535120453701)) (node (lf 1810649) (lf 129753177489458) (lf 1810649) (lf 1810649)) (node (lf 3359031) (lf 9224281842053018107918) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 1220745) (lf 3391803) (lf 8707908115977032499214) (lf 1220745)) (node (lf 1417261) (lf 8043555121041219354652) (lf 1071964470836346948) (lf 1417261)) (node (lf 44535120453641) (lf 9372026949020989390894) (lf 44535120453641) (lf 44535120453641)) (node (lf 2105561) (lf 891820489163980868) (lf 2105561) (lf 2105561))) (node (node (lf 44531361882121) (lf 6198790635077291409424) (lf 8707601875600417259542) (lf 44531361882121)) (node (lf 8781505959233624260750) (lf 8043537107742221467678) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854109071898132676) (lf 9371909869724328706120) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1135039063399416012) (lf 7305604282303086018568) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 49481915793435) (lf 7822230214356251344912) (lf 7305676355290286866468) (lf 49481915793435)) (node (lf 12416639157) (lf 9372080983420424912926) (lf 12416639157) (lf 12416639157)) (node (lf 6107603027) (lf 1071945231396356108) (lf 6107603027) (lf 6107603027)) (node (lf 16913465524) (lf 7453151215494289850380) (lf 16913465524) (lf 16913465524))) (node (node (lf 28590255439909) (lf 7822203197156533583896) (lf 1062942977795964970) (lf 28590255439909)) (node (lf 4228243487) (lf 7600869300864496861228) (lf 4228243487) (lf 4228243487)) (node (lf 1126021967399051466) (lf 1062938033081122842) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 16980484285) (lf 1071933684510769164) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 39584029343753) (lf 3375445) (lf 8707601874500905631764) (lf 39584029343753)) (node (lf 130304007577771) (lf 8043591149838238384156) (lf 1062960569982271562) (lf 130304007577771)) (node (lf 128106595131529) (lf 7600977391653600460852) (lf 128106595131529) (lf 128106595131529)) (node (lf 1908841) (lf 1044943976006484038) (lf 1908841) (lf 1908841))) (node (node (lf 46732801155093) (lf 7379400270195359711248) (lf 1044917583902031894) (lf 46732801155093)) (node (lf 11879686289) (lf 9297942726354516951070) (lf 11879686289) (lf 11879686289)) (node (lf 61029271330887) (lf 9372081028500401651824) (lf 61029271330887) (lf 61029271330887)) (node (lf 132507192090799) (lf 7305658325498614562824) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 51129237069837) (lf 9298059812248247402512) (lf 8560172045895129923620) (lf 51129237069837)) (node (lf 32439015923739) (lf 6715425583125804515368) (lf 32439015923739) (lf 32439015923739)) (node (lf 12617996333166656897046) (lf 1062938032275816462) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 136354878636214) (lf 6125057699778824273932) (lf 136354878636214) (lf 136354878636214))) (node (node (lf 127005338443943) (lf 7822320290746845429784) (lf 8707773023381373927466) (lf 127005338443943)) (node (lf 499761) (lf 8855274919476792344620) (lf 499761) (lf 499761)) (node (lf 14832853205) (lf 90165456699425) (lf 14832853205) (lf 14832853205)) (node (lf 1056881) (lf 8559964868217642598414) (lf 1056881) (lf 1056881)))) (node (node (node (lf 41783321034765) (lf 3490145) (lf 909808493555761172) (lf 41783321034765)) (node (lf 8707709976289488437388) (lf 9150422815860589019164) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 129206509478091) (lf 9371864823832450269238) (lf 129206509478091) (lf 129206509478091)) (node (lf 1117024664621465768) (lf 1071984265468428392) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 47281013456919) (lf 6420223621556246741008) (lf 891797393312727066) (lf 47281013456919)) (node (lf 11363464596172608782372) (lf 7822257243650597011486) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 131406606491847) (lf 882780302412906504) (lf 131406606491847) (lf 131406606491847)) (node (lf 9372026984762365821102) (lf 1062924286098292744) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 17044242358287) (lf 7526974227183351070744) (lf 1125990074984054820) (lf 17044242358287)) (node (lf 9224227824150619963546) (lf 7527172394363048755240) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8120901657) (lf 909815645347594260) (lf 8120901657) (lf 8120901657)) (node (lf 69827377979451) (lf 7305676342096147333132) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 26940786647049) (lf 9372080980121890029592) (lf 909835981346619442) (lf 26940786647049)) (node (lf 2105529) (lf 9371873825534146887724) (lf 2105529) (lf 2105529)) (node (lf 8523604055) (lf 891803996489564198) (lf 8523604055) (lf 8523604055)) (node (lf 3375385) (lf 7231871352502177021966) (lf 3375385) (lf 3375385)))) (node (node (node (lf 25290780835855) (lf 3375485) (lf 8707773011286746021908) (lf 25290780835855)) (node (lf 97318524477583) (lf 8043735265026314502172) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344827939109294114947140) (lf 9298077849736501100602) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68727060930605) (lf 8707502788712033533960) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 84628054252200188107194376) (lf 7822194185559232315408) (lf 1062934181703204890) (lf 84628054252200188107194376)) (node (lf 12416639143) (lf 9298086841542593069086) (lf 12416639143) (lf 12416639143)) (node (lf 5436448785) (lf 1157515273583230988) (lf 5436448785) (lf 5436448785)) (node (lf 132507057856721) (lf 8781695088973470040072) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 122606218043535) (lf 6346436649659320827928) (lf 1071947978161668134) (lf 122606218043535)) (node (lf 16980091067) (lf 9371900844932887904296) (lf 16980091067) (lf 16980091067)) (node (lf 52232909840411) (lf 1157552657650221078) (lf 52232909840411) (lf 52232909840411)) (node (lf 1135045110511911098) (lf 8560172032700990390284) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 8560118009301034123428) (lf 9371657643955939688476) (lf 1071984262045827122) (lf 8560118009301034123428)) (node (lf 47284235075655) (lf 9371765740242601426990) (lf 47284235075655) (lf 47284235075655)) (node (lf 778321) (lf 1044928582843695146) (lf 778321) (lf 778321)) (node (lf 3424553) (lf 1071934784022134798) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1351821) (lf 3408193) (lf 9224443971639603740686) (lf 1351821)) (node (lf 59926403964965) (lf 6862972507520915324956) (lf 9224444001326417690692) (lf 59926403964965)) (node (lf 57729259970569) (lf 7822239241346715402292) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925351) (lf 107762944720964) (lf 1925351) (lf 1925351))) (node (node (lf 82209907429036952849072136) (lf 6715299469142098378768) (lf 7231889371298733047830) (lf 82209907429036952849072136)) (node (lf 7583703087) (lf 7379472335485979164702) (lf 7583703087) (lf 7583703087)) (node (lf 8707854107422429315212) (lf 7896161339924160348238) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1135039063399170220) (lf 6272631650169745866760) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 120409073885339) (lf 7527091316375616405520) (lf 8781415881189735350308) (lf 120409073885339)) (node (lf 12416622761) (lf 7527046293573482151976) (lf 12416622761) (lf 12416622761)) (node (lf 46734814781461) (lf 738678859104550926) (lf 46734814781461) (lf 46734814781461)) (node (lf 17114800343) (lf 6051207673089068548108) (lf 17114800343) (lf 17114800343))) (node (node (lf 99517413531813) (lf 7379508360984463310872) (lf 7453367404769078444074) (lf 99517413531813)) (node (lf 12819325103) (lf 6863008545114027376684) (lf 12819325103) (lf 12819325103)) (node (lf 1126020867820175514) (lf 747687708901818404) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 14093889002893577404478) (lf 8781713105571002810380) (lf 14093889002893577404478) (lf 14093889002893577404478)))) (node (node (node (lf 13490069641) (lf 3539285) (lf 747678907507195924) (lf 13490069641)) (node (lf 130304812884139) (lf 7822239228152575868956) (lf 8781695125257353756746) (lf 130304812884139)) (node (lf 7969930299079227113608) (lf 8043708256622689763380) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 65978214719560) (lf 111059332120650) (lf 65978214719560) (lf 65978214719560))) (node (node (lf 46182978256917) (lf 9371648630159615164432) (lf 8781695096670051434518) (lf 46182978256917)) (node (lf 16174686353) (lf 7527082316872943042590) (lf 16174686353) (lf 16174686353)) (node (lf 100948774286038799349235726) (lf 88521021857818) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140203907735759) (lf 7231889363602151653384) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 85837127663781805736280076) (lf 8043699229632225706000) (lf 891802891676336164) (lf 85837127663781805736280076)) (node (lf 94905178124558541550665754) (lf 7896017203845363302440) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564384919) (lf 738678859507204116) (lf 14564384919) (lf 14564384919)) (node (lf 13872528070709319761976) (lf 7305649320498383061004) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 1035927981531660455) (lf 9371846792941266337816) (lf 1071950177185185834) (lf 1035927981531660455)) (node (lf 1056817) (lf 7896107278036934131756) (lf 1056817) (lf 1056817)) (node (lf 14832804045) (lf 1062939679260966945) (lf 14832804045) (lf 14832804045)) (node (lf 2105585) (lf 7305604285601620901902) (lf 2105585) (lf 2105585)))) (node (node (node (lf 11611021453) (lf 3408241) (lf 1071938082557018132) (lf 11611021453)) (node (lf 34637770743847) (lf 8043681221830785957916) (lf 34637770743847) (lf 34637770743847)) (node (lf 128657491853515) (lf 9371873831031705026614) (lf 128657491853515) (lf 128657491853515)) (node (lf 16040960235) (lf 5460866824533992112136) (lf 16040960235) (lf 16040960235))) (node (node (lf 118209782210711) (lf 7600815242275805528080) (lf 1062934181702942746) (lf 118209782210711)) (node (lf 12685058213) (lf 9150422816960100646942) (lf 12685058213) (lf 12685058213)) (node (lf 8781650092566125297862) (lf 88519813513224) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129856946281) (lf 8560172030501967134728) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 52228882915343) (lf 9371648634557661675544) (lf 9224443983734231646244) (lf 52228882915343)) (node (lf 4094124077) (lf 9371846801737359360040) (lf 4094124077) (lf 4094124077)) (node (lf 14564384921) (lf 1062938032678469652) (lf 14564384921) (lf 14564384921)) (node (lf 8523833435) (lf 9224137725765430362124) (lf 8523833435) (lf 8523833435))) (node (node (lf 97318121824421) (lf 6641539521041959993372) (lf 1071965570347876402) (lf 97318121824421)) (node (lf 46734412161093) (lf 9371909854331165917228) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523603999) (lf 1062940782329954342) (lf 8523603999) (lf 8523603999)) (node (lf 3490073) (lf 7231889366900686536718) (lf 3490073) (lf 3490073)))) (node (node (node (lf 113811198713999) (lf 3473789) (lf 1071938082557280276) (lf 113811198713999)) (node (lf 131403384971431) (lf 9298122869240100470812) (lf 131403384971431) (lf 131403384971431)) (node (lf 130306155323595) (lf 8043735281518988918842) (lf 130306155323595) (lf 130306155323595)) (node (lf 61579966644268) (lf 6272559592575707807752) (lf 61579966644268) (lf 61579966644268))) (node (node (lf 6789122479188201341064) (lf 9297933711458680799248) (lf 8781713113267584204826) (lf 6789122479188201341064)) (node (lf 12819292311) (lf 8855392005370522796062) (lf 12819292311) (lf 12819292311)) (node (lf 14027448525) (lf 882794047046451212) (lf 14027448525) (lf 14027448525)) (node (lf 9445818464107210014896) (lf 639588116256112652) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 8191210140627843072142) (lf 7527028270378879615000) (lf 8781532975879558823974) (lf 8191210140627843072142)) (node (lf 12684992669) (lf 9372026945722454507560) (lf 12684992669) (lf 12684992669)) (node (lf 67626072694811) (lf 738678859909857306) (lf 67626072694811) (lf 67626072694811)) (node (lf 68727732019261) (lf 7453376395475658784780) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 8560118009301034107016) (lf 7527028272577902870556) (lf 1126030756914511922) (lf 8560118009301034107016)) (node (lf 118211393167559) (lf 9371846805035894243374) (lf 118211393167559) (lf 118211393167559)) (node (lf 729121) (lf 107762944606258) (lf 729121) (lf 729121)) (node (lf 3506477) (lf 8560172033800502018062) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1613989) (lf 3522881) (lf 6272586620770541846548) (lf 1613989)) (node (lf 33538124849165) (lf 7822203199355556839452) (lf 8781560015069509140550) (lf 33538124849165)) (node (lf 128106595147973) (lf 7600896326860307644468) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257863) (lf 1071964470836232225) (lf 15638257863) (lf 15638257863))) (node (node (lf 114908697059469) (lf 7822104113566684741648) (lf 82468875419670) (lf 114908697059469)) (node (lf 3288670225) (lf 9371720695450234617886) (lf 3288670225) (lf 3288670225)) (node (lf 44535523139599) (lf 9371909873022863589454) (lf 44535523139599) (lf 44535523139599)) (node (lf 62129856700463) (lf 7453223270889304653832) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 981886983952629915) (lf 7527109330774125920272) (lf 909817289648783396) (lf 981886983952629915)) (node (lf 1531963) (lf 8043555127638289121320) (lf 1531963) (lf 1531963)) (node (lf 12544200349672429731860) (lf 882794047180668942) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 16711868599) (lf 8707538819708075819020) (lf 16711868599) (lf 16711868599))) (node (node (lf 1368103) (lf 7822239225953552613400) (lf 8781532978078582079530) (lf 1368103)) (node (lf 12819292319) (lf 7822239236948668891180) (lf 12819292319) (lf 12819292319)) (node (lf 8389369947) (lf 90163309215777) (lf 8389369947) (lf 8389369947)) (node (lf 17114816751) (lf 8559955861018387841038) (lf 17114816751) (lf 17114816751)))) (node (node (node (lf 110512261177481) (lf 3359067) (lf 7305676346494193844244) (lf 110512261177481)) (node (lf 130304812884133) (lf 9371765730346996776988) (lf 1071984262045827154) (lf 130304812884133)) (node (lf 8560262142083443753096) (lf 8043618185729653817398) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136905372803303) (lf 127550328815649) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 14295670933) (lf 7379409277394614468624) (lf 738675006787321882) (lf 14295670933)) (node (lf 3959873587) (lf 7600878300367170224158) (lf 3959873587) (lf 3959873587)) (node (lf 114912858300559) (lf 725157614459142152) (lf 114912858300559) (lf 114912858300559)) (node (lf 140203773485231) (lf 8560054936911655288840) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 121506572230805) (lf 8043708236831480463376) (lf 9224263839749136498724) (lf 121506572230805)) (node (lf 138001394393243) (lf 7822239234749645635624) (lf 138001394393243) (lf 138001394393243)) (node (lf 999917878962077846) (lf 765700457271476244) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 2039993) (lf 8781388846397831544844) (lf 2039993) (lf 2039993))) (node (node (lf 1384489) (lf 9371873814539030609944) (lf 8781713122063677227050) (lf 1384489)) (node (lf 1564849) (lf 7822338316140471222316) (lf 1564849) (lf 1564849)) (node (lf 14832738461) (lf 765703206922960934) (lf 14832738461) (lf 14832738461)) (node (lf 3514795) (lf 8781343811501069385742) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13758734477) (lf 3539313) (lf 882786896328556564) (lf 13758734477)) (node (lf 61026049810447) (lf 8043699236229295472668) (lf 61026049810447) (lf 61026049810447)) (node (lf 59928551710789) (lf 9371927874227233570870) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846282987) (lf 8559919828922833928200) (lf 16846282987) (lf 16846282987))) (node (node (lf 117659959230615) (lf 9371702673355143708688) (lf 8560172040397571784730) (lf 117659959230615)) (node (lf 31339772796967) (lf 8043681222930297585694) (lf 31339772796967) (lf 31339772796967)) (node (lf 8781650092566125265038) (lf 1071945231127920648) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 111225898279995991730552880) (lf 8560199052099731406856) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 86441664369572614550798358) (lf 7379409281792660979736) (lf 8560054953404329705510) (lf 86441664369572614550798358)) (node (lf 4094074909) (lf 8043699242826365239336) (lf 4094074909) (lf 4094074909)) (node (lf 16711885001) (lf 747686058896179222) (lf 16711885001) (lf 16711885001)) (node (lf 140204713140459) (lf 76971317280780) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 97318121824393) (lf 7526983236581629083676) (lf 1062960569982206002) (lf 97318121824393)) (node (lf 5637734469) (lf 7822230230848925761582) (lf 5637734469) (lf 5637734469)) (node (lf 14967070879) (lf 93469293297706) (lf 14967070879) (lf 14967070879)) (node (lf 3440925) (lf 8560054940210190172174) (lf 3440925) (lf 3440925)))) (node (node (node (lf 113261375783055) (lf 3383707) (lf 9224416953340374351892) (lf 113261375783055)) (node (lf 105015105872015) (lf 9298140883638609985564) (lf 105015105872015) (lf 105015105872015)) (node (lf 112713566560397) (lf 9298140900131284402234) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057873069) (lf 8559955857719852957704) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7969822190145161560200) (lf 7379481334988652527632) (lf 7305658340891777351716) (lf 7969822190145161560200)) (node (lf 3825655849) (lf 9298122870339612098590) (lf 3825655849) (lf 3825655849)) (node (lf 14027432137) (lf 891789700690919436) (lf 14027432137) (lf 14027432137)) (node (lf 1007699) (lf 639588118403596300) (lf 1007699) (lf 1007699))) (node (node (lf 270361) (lf 9371702677753190219800) (lf 1062940778772971558) (lf 270361)) (node (lf 1564735) (lf 7379481350381815316524) (lf 1564735) (lf 1564735)) (node (lf 104576584825608357357895706) (lf 88521021210650) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 14020102025499227422780) (lf 8781541968785162420236) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 3087368235) (lf 9371702679952213475356) (lf 8707755023276515573828) (lf 3087368235)) (node (lf 126458200129735) (lf 7822347324439237607470) (lf 126458200129735) (lf 126458200129735)) (node (lf 1827033) (lf 10805198898) (lf 1827033) (lf 1827033)) (node (lf 3506479) (lf 891790797048430606) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 40133852274697) (lf 3457357) (lf 8781343814799604269076) (lf 40133852274697)) (node (lf 90673421238059478307651620) (lf 9371729701549977747484) (lf 1126008766681727046) (lf 90673421238059478307651620)) (node (lf 128107668906183) (lf 7600959377255090946100) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040911015) (lf 909835987185123398) (lf 16040911015) (lf 16040911015))) (node (node (lf 7674638256168252833928) (lf 6346382602065745772560) (lf 1125982378402398230) (lf 7674638256168252833928)) (node (lf 11879702697) (lf 7822203200455068467230) (lf 11879702697) (lf 11879702697)) (node (lf 61028197556295) (lf 9371927890719907987540) (lf 61028197556295) (lf 61028197556295)) (node (lf 61580100878382) (lf 9224110701968642834440) (lf 61580100878382) (lf 61580100878382))) (node (node (lf 15944730714125) (lf 7600959357463881646096) (lf 1071946878650040356) (lf 15944730714125)) (node (lf 67624059232283) (lf 7822203205952626606120) (lf 67624059232283) (lf 67624059232283)) (node (lf 14295802005) (lf 78070828769294) (lf 14295802005) (lf 14295802005)) (node (lf 15503909047) (lf 7305604284502109274124) (lf 15503909047) (lf 15503909047))) (node (node (lf 3087335463) (lf 9371765728147973521432) (lf 8707755008982864412714) (lf 3087335463)) (node (lf 516157) (lf 7600896322462261133356) (lf 516157) (lf 516157)) (node (lf 6241820701) (lf 882795697723179044) (lf 6241820701) (lf 6241820701)) (node (lf 9445881521099197104318) (lf 675618012786769934) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 42333143965709) (lf 3375457) (lf 8707628896098669903892) (lf 42333143965709)) (node (lf 8707709976289488486564) (lf 7822257242551085383708) (lf 1126030756914511954) (lf 8707709976289488486564)) (node (lf 5235114059) (lf 7896107283534492270646) (lf 5235114059) (lf 5235114059)) (node (lf 136905372803241) (lf 130852689133650) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 47830836387863) (lf 8043492064049366286352) (lf 765696604551594010) (lf 47830836387863)) (node (lf 33538661834789) (lf 9371765731446508404766) (lf 33538661834789) (lf 33538661834789)) (node (lf 131405532717255) (lf 747686057956655112) (lf 131405532717255) (lf 131405532717255)) (node (lf 140203773255855) (lf 891787497708077064) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 8117414157133615939732) (lf 6420169582758764707864) (lf 9224281854147646013476) (lf 8117414157133615939732)) (node (lf 138001260044443) (lf 7527109343968265453608) (lf 138001260044443) (lf 138001260044443)) (node (lf 5973385289) (lf 882794047583322132) (lf 5973385289) (lf 5973385289)) (node (lf 16712016057) (lf 747674509460684812) (lf 16712016057) (lf 16712016057))) (node (node (lf 57727112241189) (lf 9371909843336049639448) (lf 1044942872669356082) (lf 57727112241189)) (node (lf 1548449) (lf 9371864818334892130348) (lf 1548449) (lf 1548449)) (node (lf 6376087631) (lf 91268122558502) (lf 6376087631) (lf 6376087631)) (node (lf 3440913) (lf 7231862345302922264590) (lf 3440913) (lf 3440913)))) (node (node (node (lf 25840603766799) (lf 3449251) (lf 8707754996888236507156) (lf 25840603766799)) (node (lf 91277957943850287122137102) (lf 8043708243428550230044) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 59928551710733) (lf 8043681238323460374586) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846250155) (lf 7231763262812585050120) (lf 16846250155) (lf 16846250155))) (node (node (lf 31337759301653) (lf 6862963493724590800912) (lf 891797394118197274) (lf 31337759301653)) (node (lf 11437260579666835947558) (lf 7822347315643144585246) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 5436465225) (lf 725162012774154252) (lf 5436465225) (lf 5436465225)) (node (lf 132507192107185) (lf 1062924286098554888) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 105014032031895) (lf 7895918115857467949080) (lf 909818389160411174) (lf 105014032031895)) (node (lf 8389107741) (lf 9298086847040151207976) (lf 8389107741) (lf 8389107741)) (node (lf 51133398278171) (lf 82468875280406) (lf 51133398278171) (lf 51133398278171)) (node (lf 138004481663163) (lf 1125976880844259340) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 128104447402121) (lf 8043492070646436053020) (lf 129749620506674) (lf 128104447402121)) (node (lf 14295867589) (lf 7527091332868290822190) (lf 14295867589) (lf 14295867589)) (node (lf 17114587343) (lf 909820594022334506) (lf 17114587343) (lf 17114587343)) (node (lf 3359007) (lf 909805195020877838) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9346855575561) (lf 3506559) (lf 738672805616582678) (lf 9346855575561)) (node (lf 8781505959783715651750) (lf 6862945487022662680606) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130306155323589) (lf 9371864833728054919240) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104396091597) (lf 675614714251886600) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 50031738724379) (lf 9371729694952907980816) (lf 8781397866791225835556) (lf 50031738724379)) (node (lf 3825639449) (lf 9298140884738121613342) (lf 3825639449) (lf 3825639449)) (node (lf 14027399313) (lf 141296640081932) (lf 14027399313) (lf 14027399313)) (node (lf 16980582581) (lf 6051198665889813790732) (lf 16980582581) (lf 16980582581))) (node (node (lf 1319065) (lf 6715398552731947221016) (lf 891806189405749290) (lf 1319065)) (node (lf 8523341883) (lf 9371729710346070769708) (lf 8523341883) (lf 8523341883)) (node (lf 138003676356811) (lf 909815645750247450) (lf 138003676356811) (lf 138003676356811)) (node (lf 16980599005) (lf 8781559983183671934988) (lf 16980599005) (lf 16980599005))) (node (node (lf 102266259734699) (lf 7379472334386467536924) (lf 8707773037675025088580) (lf 102266259734699)) (node (lf 48933166964805) (lf 9298113871936450363438) (lf 48933166964805) (lf 48933166964805)) (node (lf 1810641) (lf 130852689133618) (lf 1810641) (lf 1810641)) (node (lf 3424567) (lf 1044913185855520782) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 1351817) (lf 3473723) (lf 8781695092272004923406) (lf 1351817)) (node (lf 26941055131685) (lf 9297933718055750565916) (lf 1126007667170099268) (lf 26941055131685)) (node (lf 48933166964745) (lf 9372080992216517935150) (lf 48933166964745) (lf 48933166964745)) (node (lf 1777825) (lf 891820487016497220) (lf 1777825) (lf 1777825))) (node (node (lf 44533509398537) (lf 6346364587667236257808) (lf 8781388851895389683734) (lf 44533509398537)) (node (lf 1450033) (lf 9297915704756752678942) (lf 1450033) (lf 1450033)) (node (lf 8117504253868195217548) (lf 8043735291414593568844) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1135039063399415980) (lf 693629114908885000) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 49481915809819) (lf 8043591143241168617488) (lf 7453250307880231714852) (lf 49481915809819)) (node (lf 12416639145) (lf 6715389554328785485864) (lf 12416639145) (lf 12416639145)) (node (lf 6107619411) (lf 1125988426924900364) (lf 6107619411) (lf 6107619411)) (node (lf 16644735156) (lf 666609716167868428) (lf 16644735156) (lf 16644735156))) (node (node (lf 2953117733) (lf 7895990173451506008088) (lf 1071950177184923690) (lf 2953117733)) (node (lf 8523341871) (lf 7822230229749414133804) (lf 8523341871) (lf 8523341871)) (node (lf 999920078253801626) (lf 1071945232335880218) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 9445872513899808129212) (lf 1125976880844521484) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 39585103085577) (lf 3391829) (lf 8781388850795878055956) (lf 39585103085577)) (node (lf 95119232770189) (lf 6863008536317934354460) (lf 1071967769371230282) (lf 95119232770189)) (node (lf 128107132035209) (lf 7822338320538517733428) (lf 128107132035209) (lf 128107132035209)) (node (lf 66528037642313) (lf 1071965573770756166) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 46732801187861) (lf 7600761199080276983824) (lf 1062931982679949334) (lf 46732801187861)) (node (lf 16174686381) (lf 9371729702649489375262) (lf 16174686381) (lf 16174686381)) (node (lf 52232104501263) (lf 88520082333708) (lf 52232104501263) (lf 52232104501263)) (node (lf 140203907735783) (lf 747672310437429256) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 33537050976269) (lf 9371846788543219826704) (lf 8707745998485074772004) (lf 33537050976269)) (node (lf 67623924949035) (lf 7379508369780556333096) (lf 67623924949035) (lf 67623924949035)) (node (lf 12617996333166656798742) (lf 1071945231530573838) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 139653413519542) (lf 6272631652368769122316) (lf 139653413519542) (lf 139653413519542))) (node (node (lf 127005875314855) (lf 7896107267041817853976) (lf 8781559999676346351658) (lf 127005875314855)) (node (lf 1056829) (lf 7527172396562072010796) (lf 1056829) (lf 1056829)) (node (lf 14832853197) (lf 90170758676516) (lf 14832853197) (lf 14832853197)) (node (lf 2105599) (lf 8781325797102559870990) (lf 2105599) (lf 2105599)))) (node (node (node (lf 41784394776589) (lf 3514795) (lf 81369363791892) (lf 41784394776589)) (node (lf 1433647) (lf 9297996768450533867548) (lf 1433647) (lf 1433647)) (node (lf 129207314800843) (lf 7822347328837284118582) (lf 129207314800843) (lf 129207314800843)) (node (lf 1080992019110232232) (lf 1126027460996972648) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 47282624069655) (lf 6641584550441164013584) (lf 909811792090644506) (lf 47282624069655)) (node (lf 11363464596172608782356) (lf 7896044219945569435678) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 122609439662223) (lf 891801246032773128) (lf 122609439662223) (lf 122609439662223)) (node (lf 9372026984762097385646) (lf 1071931485487251464) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 34636696870935) (lf 7600761203478323494936) (lf 8781695104366632828964) (lf 34636696870935)) (node (lf 1126003273486385306) (lf 7822320299542938452008) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 14564384981) (lf 81369363652628) (lf 14564384981) (lf 14564384981)) (node (lf 8389615707) (lf 7453250294686092181516) (lf 8389615707) (lf 8389615707))) (node (node (lf 57727112224777) (lf 6198817663272125448220) (lf 108857154650162) (lf 57727112224777)) (node (lf 1450145) (lf 7896161321232462676012) (lf 1450145) (lf 1450145)) (node (lf 6376054815) (lf 909818394999078950) (lf 6376054815) (lf 6376054815)) (node (lf 3408153) (lf 7305658328797149446158) (lf 3408153) (lf 3408153)))) (node (node (node (lf 42882966880271) (lf 3391869) (lf 9224281845351552991252) (lf 42882966880271)) (node (lf 131403519221927) (lf 9371900838335818137628) (lf 131403519221927) (lf 131403519221927)) (node (lf 100344827939109294114947084) (lf 9371864826031473524794) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129722466349) (lf 9224011622776840503304) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 84122774184073) (lf 7895981161854204739600) (lf 1071941381092163610) (lf 84122774184073)) (node (lf 12416639127) (lf 9371873817837565493278) (lf 12416639127) (lf 12416639127)) (node (lf 7583965257) (lf 747686058225090572) (lf 7583965257) (lf 7583965257)) (node (lf 132507057856689) (lf 9224443968341068857352) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 7010483411371519295630) (lf 6641584554839210524696) (lf 1125991174495420454) (lf 7010483411371519295630)) (node (lf 12685058221) (lf 9298122875837170237480) (lf 12685058221) (lf 12685058221)) (node (lf 67626341195803) (lf 1062938032812687382) (lf 67626341195803) (lf 67626341195803)) (node (lf 1144052309766652090) (lf 8707745985290935238668) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 8560081976655523119240) (lf 6346436651858344083484) (lf 1126027458379579442) (lf 8560081976655523119240)) (node (lf 5235081287) (lf 8043618181331607306286) (lf 5235081287) (lf 5235081287)) (node (lf 761945) (lf 1062942981353209898) (lf 761945) (lf 761945)) (node (lf 3457321) (lf 1125977980355887118) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1613965) (lf 3440961) (lf 675621311321653268) (lf 1613965)) (node (lf 59926403964941) (lf 7379481341585722294300) (lf 909835981883523142) (lf 59926403964941)) (node (lf 99135164195684672269221896) (lf 7896026217641687826484) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1917158) (lf 107760797237316) (lf 1917158) (lf 1917158))) (node (node (lf 82209907429036952849055752) (lf 7379382255796850196496) (lf 765694405528338454) (lf 82209907429036952849055752)) (node (lf 3288703017) (lf 7527046288075924013086) (lf 3288703017) (lf 3288703017)) (node (lf 8707854109071898083468) (lf 8043735292514105196622) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1957999) (lf 738665109035188232) (lf 1957999) (lf 1957999))) (node (node (lf 120409073901723) (lf 7822239221555506102288) (lf 9224137738959569895460) (lf 120409073901723)) (node (lf 16711622837) (lf 7600833269868454576168) (lf 16711622837) (lf 16711622837)) (node (lf 48933972254741) (lf 747686058359308302) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114800311) (lf 675616913275142156) (lf 17114800311) (lf 17114800311))) (node (node (lf 12148088997) (lf 7379517368183718068248) (lf 882798990956462122) (lf 12148088997)) (node (lf 12819325087) (lf 7379517379178834346028) (lf 12819325087) (lf 12819325087)) (node (lf 1126021967331803290) (lf 747687706754334756) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 14093889002893577273406) (lf 6272559595874242691086) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 11342651529) (lf 3359063) (lf 8560036929110215540756) (lf 11342651529)) (node (lf 130303739125901) (lf 7896026204447548293148) (lf 8781713139655863271498) (lf 130303739125901)) (node (lf 8560226109437932765320) (lf 9371873829932193398836) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 65978214719528) (lf 1044946175029739594) (lf 65978214719528) (lf 65978214719528))) (node (node (lf 10537345173) (lf 6198817656675055681552) (lf 9224443976037650251798) (lf 10537345173)) (node (lf 32439284441139) (lf 8043591150937750011934) (lf 32439284441139) (lf 32439284441139)) (node (lf 100949364644900102929432590) (lf 93469293944874) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203907735727) (lf 7305676339897124077576) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 85837127663781805736230924) (lf 9298077826646756917264) (lf 8560181053094384680996) (lf 85837127663781805736230924)) (node (lf 94905178124558541550600218) (lf 9371756729744811786280) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14967038151) (lf 1157515274120101908) (lf 14967038151) (lf 14967038151)) (node (lf 13872528070709319761976) (lf 7453223273088327909388) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 126455515512999) (lf 7896134288639582126104) (lf 1125993373518938154) (lf 126455515512999)) (node (lf 96718788214909369626001440) (lf 8855337969871575646252) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16980353237) (lf 1062939682818326564) (lf 16980353237) (lf 16980353237)) (node (lf 3416479) (lf 7453178238191565750286) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13758505101) (lf 3457393) (lf 1125981278890770452) (lf 13758505101)) (node (lf 25841409253391) (lf 7600977378459460927516) (lf 25841409253391) (lf 25841409253391)) (node (lf 128657491869899) (lf 7896161326730020814902) (lf 128657491869899) (lf 128657491869899)) (node (lf 16846266603) (lf 630578717978099720) (lf 16846266603) (lf 16846266603))) (node (node (lf 100066162573463) (lf 7822176171160722800656) (lf 1071941381091901466) (lf 100066162573463)) (node (lf 12148056213) (lf 9297996769550045495326) (lf 12148056213) (lf 12148056213)) (node (lf 8191291231262545068174) (lf 74775448403976) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129856946257) (lf 7453376393276635529224) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 52231030431771) (lf 6198817661073102192664) (lf 765703199473877030) (lf 52231030431771)) (node (lf 4094124061) (lf 7600977385056530694184) (lf 4094124061) (lf 4094124061)) (node (lf 14564368585) (lf 1071945231933227028) (lf 14564368585) (lf 14564368585)) (node (lf 8523833403) (lf 882782497342373900) (lf 8523833403) (lf 8523833403))) (node (node (lf 101716168335525) (lf 6715326497336932417564) (lf 1126008766681628722) (lf 101716168335525)) (node (lf 46184589230149) (lf 9371927868729675431980) (lf 46184589230149) (lf 46184589230149)) (node (lf 14967070935) (lf 1071947981584711718) (lf 14967070935) (lf 14967070935)) (node (lf 3522841) (lf 7305676343195658960910) (lf 3522841) (lf 3522841)))) (node (node (node (lf 113811198828687) (lf 3506557) (lf 1125981278891032596) (lf 113811198828687)) (node (lf 105015105904783) (lf 9371909845535072895004) (lf 105015105904783) (lf 105015105904783)) (node (lf 114912724082829) (lf 8043744288718243676218) (lf 114912724082829) (lf 114912724082829)) (node (lf 68177036410924) (lf 666607514997129224) (lf 68177036410924) (lf 68177036410924))) (node (node (lf 7969714099905612644488) (lf 9371720687753653223440) (lf 6272640672762163413028) (lf 7969714099905612644488)) (node (lf 12282290327) (lf 9298113863140357341214) (lf 12282290327) (lf 12282290327)) (node (lf 14027448521) (lf 882782501436162060) (lf 14027448521) (lf 14027448521)) (node (lf 9445818464107209818288) (lf 7231763265011608305676) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1318945) (lf 7822176175558769311768) (lf 891803991187963942) (lf 1318945)) (node (lf 16980091053) (lf 9372080988917983051816) (lf 16980091053) (lf 16980091053)) (node (lf 67626072629275) (lf 747686059164614682) (lf 67626072629275) (lf 67626072629275)) (node (lf 68727731888189) (lf 891789697536802828) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 1400875) (lf 7600815248872875294748) (lf 7453376426261984362564) (lf 1400875)) (node (lf 127007486189767) (lf 7600977388355065577518) (lf 127007486189767) (lf 127007486189767)) (node (lf 1056849) (lf 108862456250418) (lf 1056849) (lf 1056849)) (node (lf 3522861) (lf 8707745986390446866446) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 882795696851353736) (lf 3547567) (lf 693635709831168020) (lf 882795696851353736)) (node (lf 59927477723173) (lf 7895990175650529263644) (lf 1044943972181098566) (lf 59927477723173)) (node (lf 110514274869385) (lf 8043618184630142189620) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257831) (lf 1126007667169984545) (lf 15638257831) (lf 15638257831))) (node (node (lf 7674566190327676371080) (lf 7895891089861657165840) (lf 1044917583901769750) (lf 7674566190327676371080)) (node (lf 7583703081) (lf 6641611579735509680158) (lf 7583703081) (lf 7583703081)) (node (lf 61028331806791) (lf 9372081009808703979598) (lf 61028331806791) (lf 61028331806791)) (node (lf 69826438094895) (lf 738665111182671880) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 119859250954395) (lf 7600896307069098344464) (lf 90165456814116) (lf 119859250954395)) (node (lf 33539064487979) (lf 9371720700947792756776) (lf 33539064487979) (lf 33539064487979)) (node (lf 12544200349672429617172) (lf 1157532865903755278) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 17114652887) (lf 6272586616372495335436) (lf 17114652887) (lf 17114652887))) (node (node (lf 30239724216359) (lf 7896026202248525037592) (lf 7453376411968333201450) (lf 30239724216359)) (node (lf 17114325175) (lf 7896026213243641315372) (lf 17114325175) (lf 17114325175)) (node (lf 6241869853) (lf 90170758414372) (lf 6241869853) (lf 6241869853)) (node (lf 17114816735) (lf 8781316789903305113614) (lf 17114816735) (lf 17114816735)))) (node (node (node (lf 900812294652559497) (lf 3391835) (lf 7453250299084138692628) (lf 900812294652559497)) (node (lf 130303739076749) (lf 7379535384781250838556) (lf 1126027458379579474) (lf 130303739076749)) (node (lf 1663051) (lf 9371783759039157452854) (lf 1663051) (lf 1663051)) (node (lf 132506789404873) (lf 127554154201170) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 954862087519273109) (lf 7526983229984559317008) (lf 747682203894595610) (lf 954862087519273109)) (node (lf 31889461510195) (lf 7822239229252087496734) (lf 31889461510195) (lf 31889461510195)) (node (lf 131405666967751) (lf 725160912994074632) (lf 131405666967751) (lf 131405666967751)) (node (lf 140203773452495) (lf 8707628889501600137224) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 103914386186381) (lf 9371900831738748370960) (lf 909817290185850916) (lf 103914386186381)) (node (lf 105015911211163) (lf 7896026211044618059816) (lf 105015911211163) (lf 105015911211163)) (node (lf 5973401685) (lf 81367216168980) (lf 5973401685) (lf 5973401685)) (node (lf 16712016089) (lf 6272640659568023879692) (lf 16712016089) (lf 16712016089))) (node (node (lf 26940786663461) (lf 7896161310237346398232) (lf 891820483057057842) (lf 26940786663461)) (node (lf 1564833) (lf 7896125292435443646508) (lf 1564833) (lf 1564833)) (node (lf 16980353181) (lf 1157518573862993958) (lf 16980353181) (lf 16980353181)) (node (lf 3547567) (lf 9224065669270903930894) (lf 3547567) (lf 3547567)))) (node (node (node (lf 112711552966797) (lf 3375481) (lf 8781532965983954173972) (lf 112711552966797)) (node (lf 34637770711055) (lf 9298077833243826683932) (lf 34637770711055) (lf 34637770711055)) (node (lf 42336231399437) (lf 9298239977124063477814) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943819) (lf 8707493781512778776584) (lf 16040943819) (lf 16040943819))) (node (node (lf 117659959279767) (lf 6420241635954756255760) (lf 8707745992987516633114) (lf 117659959279767)) (node (lf 31339772698647) (lf 9298059819944828796958) (lf 31339772698647) (lf 31339772698647)) (node (lf 8781650092016033906830) (lf 1125988426656464904) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 111225898279994892218925104) (lf 8781559980984648679432) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 86441664369572614550798350) (lf 7526983234382605828120) (lf 8707628905994274553894) (lf 86441664369572614550798350)) (node (lf 8389107765) (lf 9371864816135868874792) (lf 8389107765) (lf 8389107765)) (node (lf 14564270233) (lf 765700457405693974) (lf 14564270233) (lf 14564270233)) (node (lf 139105067032763) (lf 1044912086343630860) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 128104984289447) (lf 7600770212876601507868) (lf 1071967769371164722) (lf 128104984289447)) (node (lf 5637767237) (lf 8043591159733843034158) (lf 5637767237) (lf 5637767237)) (node (lf 14967038159) (lf 93467145814058) (lf 14967038159) (lf 14967038159)) (node (lf 3473693) (lf 8707628892800135020558) (lf 3473693) (lf 3473693)))) (node (node (node (lf 927837191354318991) (lf 3408255) (lf 8781713109969049321492) (lf 927837191354318991)) (node (lf 131404458746023) (lf 9371927859933582409756) (lf 131404458746023) (lf 131404458746023)) (node (lf 130306960629963) (lf 9371927876426256826426) (lf 130306960629963) (lf 130306960629963)) (node (lf 139104127639757) (lf 8707529810309797806088) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1269787) (lf 7527055287578597376016) (lf 7453232293481722200100) (lf 1269787)) (node (lf 3825655833) (lf 9371909846634584522782) (lf 3825655833) (lf 3825655833)) (node (lf 16174948557) (lf 909815644810723340) (lf 16174948557) (lf 16174948557)) (node (lf 1007667) (lf 8559928838321111941132) (lf 1007667) (lf 1007667))) (node (node (lf 270353) (lf 6715389545532692463640) (lf 1071947978161930278) (lf 270353)) (node (lf 4228341815) (lf 7527055302971760164908) (lf 4228341815) (lf 4228341815)) (node (lf 138003542139083) (lf 84671052791834) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792889672121417788) (lf 909804096046317580) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3892674603) (lf 6420241642551826022428) (lf 8781541999571487998020) (lf 3892674603)) (node (lf 126458200178887) (lf 9298086850338686091310) (lf 126458200178887) (lf 126458200178887)) (node (lf 1827025) (lf 8657715250) (lf 1827025) (lf 1827025)) (node (lf 3391797) (lf 909805195557945358) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 40134926016521) (lf 3490125) (lf 6125057704176870785044) (lf 40134926016521)) (node (lf 90673421238059478307651596) (lf 6862999529118679597084) (lf 8781695123058330501190) (lf 90673421238059478307651596)) (node (lf 119310502125705) (lf 7822320306140008218676) (lf 119310502125705) (lf 119310502125705)) (node (lf 1892551) (lf 108857154650145) (lf 1892551) (lf 1892551))) (node (node (lf 1220629) (lf 6420169578360718196752) (lf 8781532967083465801750) (lf 1220629)) (node (lf 11879702673) (lf 8043564129339985739806) (lf 11879702673) (lf 11879702673)) (node (lf 43435743043599) (lf 9372026969911710318676) (lf 43435743043599) (lf 43435743043599)) (node (lf 69276682272814) (lf 6272640657369000624136) (lf 69276682272814) (lf 69276682272814))) (node (node (lf 33537051025429) (lf 7822320286348798918672) (lf 1125990074983792676) (lf 33537051025429)) (node (lf 34638576115755) (lf 8043564134837543878696) (lf 34638576115755) (lf 34638576115755)) (node (lf 990910679573102740) (lf 88520216166414) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 139654621610198) (lf 693631313932140556) (lf 139654621610198) (lf 139654621610198))) (node (node (lf 3624206375) (lf 7379535382582227583000) (lf 8781541985277836836906) (lf 3624206375)) (node (lf 516153) (lf 7822257251347178405932) (lf 516153) (lf 516153)) (node (lf 8389369933) (lf 882795695575695396) (lf 8389369933) (lf 8389369933)) (node (lf 1056895) (lf 7305586271203111387150) (lf 1056895) (lf 1056895)))) (node (node (node (lf 42334217707533) (lf 3408225) (lf 8781415872393642328084) (lf 42334217707533)) (node (lf 8707655931444491223180) (lf 7896044218846057807900) (lf 8781713156148537688168) (lf 8707655931444491223180)) (node (lf 6040420427) (lf 9298059833138968330294) (lf 6040420427) (lf 6040420427)) (node (lf 132506789159081) (lf 137447141425185) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 47832447000599) (lf 8855148803294062952464) (lf 8560054946807259938842) (lf 47832447000599)) (node (lf 29140480991253) (lf 7379535385880762466334) (lf 29140480991253) (lf 29140480991253)) (node (lf 113813078204559) (lf 765700456466169864) (lf 113813078204559) (lf 113813078204559)) (node (lf 9372026984762366017742) (lf 909801896485994504) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 8117414157133615939724) (lf 6715317487938654404632) (lf 1044925280483426340) (lf 8117414157133615939724)) (node (lf 855787295844155546) (lf 7600896320263237877800) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 5973385241) (lf 891794094777704468) (lf 5973385241) (lf 5973385241)) (node (lf 2056315) (lf 8707610877302113878028) (lf 2056315) (lf 2056315))) (node (node (lf 26940786663433) (lf 8855419023669752184856) (lf 1062957271447273522) (lf 26940786663433)) (node (lf 2105533) (lf 7822347323339725979692) (lf 2105533) (lf 2105533)) (node (lf 8523604059) (lf 882796790993436705) (lf 8523604059) (lf 8523604059)) (node (lf 3457297) (lf 738668409717555214) (lf 3457297) (lf 3457297)))) (node (node (node (lf 43432789811215) (lf 3473785) (lf 8781541973183208931348) (lf 43432789811215)) (node (lf 97318524510375) (lf 9298086840443081441308) (lf 97318524510375) (lf 97318524510375)) (node (lf 44535388872717) (lf 7600977394952135344186) (lf 44535388872717) (lf 44535388872717)) (node (lf 15772246187) (lf 7453124191697502322696) (lf 15772246187) (lf 15772246187))) (node (node (lf 31337759301641) (lf 7379472327789397770256) (lf 8560181047596826542106) (lf 31337759301641)) (node (lf 11437260579666835947542) (lf 7896134291938117009438) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 7583965263) (lf 725164211797442572) (lf 7583965263) (lf 7583965263)) (node (lf 132507192074449) (lf 1071931485487513608) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 122606218076311) (lf 8043492068447412797464) (lf 91264968441894) (lf 122606218076311)) (node (lf 12685107381) (lf 9371873823335123632168) (lf 12685107381) (lf 12685107381)) (node (lf 51133398212635) (lf 88520753037334) (lf 51133398212635) (lf 51133398212635)) (node (lf 1144052860663447770) (lf 7305793435686459179020) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 128104447385737) (lf 8855148809891132719132) (lf 130849266352178) (lf 128104447385737)) (node (lf 116561924391109) (lf 7600878309163263246382) (lf 116561924391109) (lf 116561924391109)) (node (lf 14966972575) (lf 93463991631905) (lf 14966972575) (lf 14966972575)) (node (lf 3440927) (lf 78070828908558) (lf 3440927) (lf 3440927)))) (node (node (node (lf 26939175854093) (lf 3539327) (lf 7231862349700968775702) (lf 26939175854093)) (node (lf 8781442908838841073806) (lf 7379454321087469649950) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130306960629957) (lf 7896161336625625464904) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104396091565) (lf 675614716399370248) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 50031738740763) (lf 6715425569931664982032) (lf 9224119724561060380708) (lf 50031738740763)) (node (lf 3825541145) (lf 9371927861033094037534) (lf 3825541145) (lf 3825541145)) (node (lf 16174948497) (lf 1044923633632083980) (lf 16174948497) (lf 16174948497)) (node (lf 16711852213) (lf 6272559594774731063308) (lf 16711852213) (lf 16711852213))) (node (node (lf 1319057) (lf 7379481339386699038744) (lf 909820588183666730) (lf 1319057)) (node (lf 4228309039) (lf 6715425585324827770924) (lf 4228309039) (lf 4228309039)) (node (lf 122610245001371) (lf 88521021472794) (lf 122610245001371) (lf 122610245001371)) (node (lf 16980598973) (lf 9224281840953506480140) (lf 16980598973) (lf 16980598973))) (node (node (lf 128654538801323) (lf 7527046286976412385308) (lf 9224281871739832057924) (lf 128654538801323)) (node (lf 57729259987013) (lf 9371900848231422787630) (lf 57729259987013) (lf 57729259987013)) (node (lf 2105565) (lf 137447141163041) (lf 2105565) (lf 2105565)) (node (lf 3506487) (lf 1062927584633438222) (lf 3506487) (lf 3506487)))))) (node (node (node (node (node (lf 1613961) (lf 3506491) (lf 9224416950041839468558) (lf 1613961)) (node (lf 33538124898341) (lf 9371720694350722990108) (lf 8781695121958818873412) (lf 33538124898341)) (node (lf 57729259986953) (lf 7379517383576880857140) (lf 57729259986953) (lf 57729259986953)) (node (lf 1712289) (lf 909834887673495620) (lf 1712289) (lf 1712289))) (node (node (lf 82208726765350394861289480) (lf 6420151563962208682000) (lf 747680007018823702) (lf 82208726765350394861289480)) (node (lf 3288719401) (lf 6641602572536254922782) (lf 3288719401) (lf 3288719401)) (node (lf 8707800064226900869260) (lf 9371900864724097204300) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1080994218401956012) (lf 8559982879317617229832) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 102815008792731) (lf 9371756716550672252944) (lf 765702102109732900) (lf 102815008792731)) (node (lf 12416639129) (lf 6862963506918730334248) (lf 12416639129) (lf 12416639129)) (node (lf 49483795300435) (lf 725160913396727822) (lf 49483795300435) (lf 49483795300435)) (node (lf 16913170612) (lf 8559955859918876213260) (lf 16913170612) (lf 16913170612))) (node (node (lf 3489988645) (lf 8855220865286147522584) (lf 1125993373518676010) (lf 3489988645)) (node (lf 8523341855) (lf 8043591158634331406380) (lf 8523341855) (lf 8523341855)) (node (lf 1126021967399051418) (lf 1125988427864424474) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 2089087) (lf 8707908114877520871436) (lf 2089087) (lf 2089087)))) (node (node (node (lf 39585103151113) (lf 3424597) (lf 6272640663966070390804) (lf 39585103151113)) (node (lf 130303739125925) (lf 7379517370382741323804) (lf 1126010965704982602) (lf 130303739125925)) (node (lf 128107668906121) (lf 8043699249423435006004) (lf 128107668906121) (lf 128107668906121)) (node (lf 66528037642281) (lf 1126008769299300422) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 28589181566997) (lf 7895909104260166680592) (lf 1071939182068908054) (lf 28589181566997)) (node (lf 11879653521) (lf 6862999530218191224862) (lf 11879653521) (lf 11879653521)) (node (lf 61028197523471) (lf 88520216551438) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507192058063) (lf 8560036922513145774088) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 85837127537679366701088780) (lf 7600977371862391160848) (lf 8781532974780047196196) (lf 85837127537679366701088780)) (node (lf 67623924949019) (lf 7527082322370501181480) (lf 67623924949019) (lf 67623924949019)) (node (lf 14564384967) (lf 1125988427059118094) (lf 14564384967) (lf 14564384967)) (node (lf 2039929) (lf 738667308058443788) (lf 2039929) (lf 2039929))) (node (node (lf 127005875364007) (lf 8043681219631762702360) (lf 1044928579018309674) (lf 127005875364007)) (node (lf 466993) (lf 7600959372857044434988) (lf 466993) (lf 466993)) (node (lf 16980353243) (lf 90168611192868) (lf 16980353243) (lf 16980353243)) (node (lf 2105597) (lf 693632411296284686) (lf 2105597) (lf 2105597)))) (node (node (node (lf 41784394874893) (lf 3539297) (lf 1044916484390141972) (lf 41784394874893)) (node (lf 26941189349415) (lf 9371783744745506291740) (lf 26941189349415) (lf 26941189349415)) (node (lf 119860593524939) (lf 7896134305132256542774) (lf 119860593524939) (lf 119860593524939)) (node (lf 1117020816129196200) (lf 1126029660020228204) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 47282624118807) (lf 7379454313390888255504) (lf 84667898675226) (lf 47282624118807)) (node (lf 11363464596172608667668) (lf 8043618172535514284062) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 131405532684431) (lf 909815644542287880) (lf 131405532684431) (lf 131405532684431)) (node (lf 9372022478413690945710) (lf 1125974681821003784) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 52228882915351) (lf 7895909108658213191704) (lf 8781713118765142343716) (lf 52228882915351)) (node (lf 1126004372998013082) (lf 7896107275837910876200) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 14564384969) (lf 88520618819604) (lf 14564384969) (lf 14564384969)) (node (lf 8389615675) (lf 765688907970199564) (lf 8389615675) (lf 8389615675))) (node (node (lf 89462576903014139050622984) (lf 6346391615862070296604) (lf 1044943972181000242) (lf 89462576903014139050622984)) (node (lf 9445588753034933305504) (lf 8043735273822407524396) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8523604047) (lf 91270270304294) (lf 8523604047) (lf 8523604047)) (node (lf 3424537) (lf 747675608972312590) (lf 3424537) (lf 3424537)))) (node (node (node (lf 42884040622095) (lf 3416479) (lf 1044916484390404116) (lf 42884040622095)) (node (lf 105015105904807) (lf 8043744272225569259548) (lf 105015105904807) (lf 105015105904807)) (node (lf 100344827939109294114897932) (lf 7822347331036307374138) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68177238007884) (lf 6051198663690790535176) (lf 68177238007884) (lf 68177238007884))) (node (node (lf 119307280507029) (lf 8043555114444149587984) (lf 1125984577425915930) (lf 119307280507029)) (node (lf 105015642742935) (lf 7896161313535881281566) (lf 105015642742935) (lf 105015642742935)) (node (lf 5436416017) (lf 765700456734605324) (lf 5436416017) (lf 5436416017)) (node (lf 132507057660081) (lf 6051171644292049518604) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 8191210140627843104918) (lf 6715371531134182948888) (lf 882796791933206566) (lf 8191210140627843104918)) (node (lf 12685058205) (lf 9371909852132142661672) (lf 12685058205) (lf 12685058205)) (node (lf 67626072694859) (lf 1071945232067444758) (lf 67626072694859) (lf 67626072694859)) (node (lf 2072701) (lf 8781532961585907662860) (lf 2072701) (lf 2072701))) (node (node (lf 8560118005452542083208) (lf 6862945485923151052828) (lf 1071986461069115442) (lf 8560118005452542083208)) (node (lf 5771952199) (lf 7527172397661583638574) (lf 5771952199) (lf 5771952199)) (node (lf 761937) (lf 1071950180607967274) (lf 761937) (lf 761937)) (node (lf 3391789) (lf 7453367389375915655182) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1351829) (lf 3473729) (lf 8781325800401094754324) (lf 1351829)) (node (lf 26941055082509) (lf 7527055294175667142684) (lf 8560199086184591867974) (lf 26941055082509)) (node (lf 114912455614661) (lf 9371765743541136310324) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040927463) (lf 1044942876494856260) (lf 16040927463) (lf 16040927463))) (node (node (lf 79724190736521) (lf 7526956208386795044880) (lf 882787994900512790) (lf 79724190736521)) (node (lf 3288702993) (lf 8043555122140730982430) (lf 3288702993) (lf 3288702993)) (node (lf 1695823) (lf 9371900865823608832078) (lf 1695823) (lf 1695823)) (node (lf 69826572574799) (lf 7231862342004387381256) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 102265185861787) (lf 9297978747454954586128) (lf 882795691481907236) (lf 102265185861787)) (node (lf 12416524441) (lf 7822194198753371848744) (lf 12416524441) (lf 12416524441)) (node (lf 51132995510293) (lf 765700456868823054) (lf 51132995510293) (lf 51132995510293)) (node (lf 16711999703) (lf 7231799293808627335180) (lf 16711999703) (lf 16711999703))) (node (node (lf 12148121765) (lf 7527091320773662916632) (lf 8560172049193664806954) (lf 12148121765)) (node (lf 17114325179) (lf 7527091331768779194412) (lf 17114325179) (lf 17114325179)) (node (lf 6241869909) (lf 765702099425329185) (lf 6241869909) (lf 6241869909)) (node (lf 115457138711704186097745982) (lf 666610813532012558) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 13490135177) (lf 3424599) (lf 765693303869227028) (lf 13490135177)) (node (lf 130304007577765) (lf 8043600157037493141532) (lf 9224444004624952574026) (lf 130304007577765)) (node (lf 8560262138234951729288) (lf 9371900851529957670964) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 61579698176040) (lf 1062960573539254346) (lf 61579698176040) (lf 61579698176040))) (node (node (lf 12147990677) (lf 6346391609265000529936) (lf 738675004639838234) (lf 12147990677)) (node (lf 3691421747) (lf 6863008537417445982238) (lf 3691421747) (lf 3691421747)) (node (lf 114912858300615) (lf 137449759055994) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507191861423) (lf 7453250292487068925960) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 86322065875085) (lf 9371864802941729341456) (lf 8707755005684329529380) (lf 86322065875085)) (node (lf 103916399583387) (lf 7379517376979811090472) (lf 103916399583387) (lf 103916399583387)) (node (lf 122609976533143) (lf 747686058761961492) (lf 122609976533143) (lf 122609976533143)) (node (lf 2040041) (lf 738667310205927436) (lf 2040041) (lf 2040041))) (node (node (lf 126456052383911) (lf 8855364980474223640600) (lf 8707908131370195288106) (lf 126456052383911)) (node (lf 1564861) (lf 9371846803936382615596) (lf 1564861) (lf 1564861)) (node (lf 14832803997) (lf 1125990077601628196) (lf 14832803997) (lf 14832803997)) (node (lf 3449251) (lf 693632413443768334) (lf 3449251) (lf 3449251)))) (node (node (node (lf 112711552868493) (lf 3482023) (lf 7305793440084505690132) (lf 112711552868493)) (node (lf 61026049810471) (lf 7822338307344378200092) (lf 61026049810471) (lf 61026049810471)) (node (lf 1679437) (lf 9298113876334496874550) (lf 1679437) (lf 1679437)) (node (lf 15906726091) (lf 7453115184498247565320) (lf 15906726091) (lf 15906726091))) (node (node (lf 117658348617879) (lf 7895963147455695224848) (lf 1125984577425653786) (lf 117658348617879)) (node (lf 846777897163456660) (lf 9371783745845017919518) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 8781587041621250719886) (lf 1044923633363648520) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 62129856946225) (lf 891787498513547272) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 34636696838159) (lf 6420178589958019465240) (lf 7231889380094826070054) (lf 34636696838159)) (node (lf 8389107771) (lf 7822338313941447966760) (lf 8389107771) (lf 8389107771)) (node (lf 16711885013) (lf 1125988427461771284) (lf 16711885013) (lf 16711885013)) (node (lf 69827243499579) (lf 891789696731332620) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 92919941079177) (lf 6862900449926877265948) (lf 111056177938482) (lf 92919941079177)) (node (lf 46184589230149) (lf 7379508373079091216430) (lf 46184589230149) (lf 46184589230149)) (node (lf 14967070927) (lf 1125991177113255974) (lf 14967070927) (lf 14967070927)) (node (lf 3375389) (lf 7453250295785603809294) (lf 3375389) (lf 3375389)))) (node (node (node (lf 95668115996815) (lf 3539325) (lf 8707908119275567382548) (lf 95668115996815)) (node (lf 131404458746027) (lf 8855419025868775440412) (lf 131404458746027) (lf 131404458746027)) (node (lf 121509793849541) (lf 8855419042361449857082) (lf 121509793849541) (lf 121509793849541)) (node (lf 139104396091627) (lf 7231790284410349322248) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7969822190145161576596) (lf 6641611572038928285712) (lf 747687701452734500) (lf 7969822190145161576596)) (node (lf 855785096552431766) (lf 8043744273325080887326) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 16174948559) (lf 1157532865769537548) (lf 16174948559) (lf 16174948559)) (node (lf 9445818464106941382832) (lf 7305550241306580729868) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 270367) (lf 7895963151853741735960) (lf 909818389697478694) (lf 270367)) (node (lf 16980091037) (lf 6715398563727063498796) (lf 16980091037) (lf 16980091037)) (node (lf 104576584825608357357961290) (lf 765700457674129434) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 14020102025499227553884) (lf 8560181039900245147660) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 32438747504683) (lf 7895963154052764991516) (lf 891820483862380612) (lf 32438747504683)) (node (lf 117661570236615) (lf 7822338317239982850094) (lf 117661570236615) (lf 117661570236615)) (node (lf 106390194915959185433296928) (lf 111061479538738) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3359023) (lf 8781532962685419290638) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1122313) (lf 3457353) (lf 693635711978651668) (lf 1122313)) (node (lf 59926403915789) (lf 8043564128240474112028) (lf 1062958370959016006) (lf 59926403915789)) (node (lf 128107132035271) (lf 9371783757939645825076) (lf 128107132035271) (lf 128107132035271)) (node (lf 1958119) (lf 1126007669787672644) (lf 1958119) (lf 1958119))) (node (node (lf 7674638256168252850316) (lf 5829873768000938803216) (lf 1062931982679687190) (lf 7674638256168252850316)) (node (lf 7583703057) (lf 6715398556030482104350) (lf 7583703057) (lf 7583703057)) (node (lf 44535523106831) (lf 8855401042256591503444) (lf 44535523106831) (lf 44535523106831)) (node (lf 69276749652046) (lf 8560027915313891016712) (lf 69276749652046) (lf 69276749652046))) (node (node (lf 119859250970779) (lf 8043618164838932889616) (lf 1044925280483164196) (lf 119859250970779)) (node (lf 33539064487963) (lf 6715398561528040243240) (lf 33539064487963) (lf 33539064487963)) (node (lf 14564368581) (lf 891801246435426318) (lf 14564368581) (lf 14564368581)) (node (lf 17114652855) (lf 693631311784656908) (lf 17114652855) (lf 17114652855))) (node (node (lf 29689901285415) (lf 8855256894083166552088) (lf 891806190211219498) (lf 29689901285415)) (node (lf 12819226783) (lf 9371765739143089799212) (lf 12819226783) (lf 12819226783)) (node (lf 6241820749) (lf 90168610930724) (lf 6241820749) (lf 6241820749)) (node (lf 17114816703) (lf 9224038647673139658766) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 1155085) (lf 3490139) (lf 765693306016710676) (lf 1155085)) (node (lf 130304812884109) (lf 7527109337371195686940) (lf 1071986461069115474) (lf 130304812884109)) (node (lf 50033081294923) (lf 7527172402059630149686) (lf 50033081294923) (lf 50033081294923)) (node (lf 128108608430249) (lf 129753177489490) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1237015) (lf 7600770206279531741200) (lf 747682206042079258) (lf 1237015)) (node (lf 1482805) (lf 8043600158137004769310) (lf 1482805) (lf 1482805)) (node (lf 114912858267791) (lf 725164211529007112) (lf 114912858267791) (lf 114912858267791)) (node (lf 140203773452463) (lf 8781415865796572561416) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 121506572230797) (lf 5829873772398985314328) (lf 8560199067492894195748) (lf 121506572230797)) (node (lf 138001528610987) (lf 9297978760649094119464) (lf 138001528610987) (lf 138001528610987)) (node (lf 5973401673) (lf 88520618557460) (lf 5973401673) (lf 5973401673)) (node (lf 16712016057) (lf 747674507313201164) (lf 16712016057) (lf 16712016057))) (node (node (lf 31338833174565) (lf 9371900836136794882072) (lf 909834881834975282) (lf 31338833174565)) (node (lf 1548473) (lf 8043699245025388494892) (lf 1548473) (lf 1548473)) (node (lf 1826911) (lf 91262820859937) (lf 1826911) (lf 1826911)) (node (lf 3375377) (lf 6272631653468280750094) (lf 3375377) (lf 3375377)))) (node (node (node (lf 918828892453732493) (lf 3408249) (lf 7453376399873705295892) (lf 918828892453732493)) (node (lf 61026049777679) (lf 9371864809538799108124) (lf 61026049777679) (lf 61026049777679)) (node (lf 59929625469003) (lf 9372026953419035902006) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040943787) (lf 6051171642093026263048) (lf 16040943787) (lf 16040943787))) (node (node (lf 1253401) (lf 6641602564839673528336) (lf 8781532969282489057306) (lf 1253401)) (node (lf 34638307680295) (lf 7600977379558972555294) (lf 34638307680295) (lf 34638307680295)) (node (lf 1712209) (lf 725157614727577612) (lf 1712209) (lf 1712209)) (node (lf 132507192107241) (lf 9224281838754483224584) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 86441664369572614550765582) (lf 7600770210677578252312) (lf 882796790993535014) (lf 86441664369572614550765582)) (node (lf 4094009373) (lf 7822347321140702724136) (lf 4094009373) (lf 4094009373)) (node (lf 16711884953) (lf 88520752775190) (lf 16711884953) (lf 16711884953)) (node (lf 140204578791643) (lf 1062926485121548300) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 101716168335497) (lf 7822131141761518780444) (lf 1126010965704917042) (lf 101716168335497)) (node (lf 117111747322053) (lf 9371756733043346669614) (lf 117111747322053) (lf 117111747322053)) (node (lf 17114587351) (lf 882798996258062378) (lf 17114587351) (lf 17114587351)) (node (lf 3490077) (lf 882783596854001678) (lf 3490077) (lf 3490077)))) (node (node (node (lf 113261375897743) (lf 3441023) (lf 9224443974938138624020) (lf 113261375897743)) (node (lf 131403384938639) (lf 9372080982320913285148) (lf 131403384938639) (lf 131403384938639)) (node (lf 121509793849485) (lf 7822338331533634011208) (lf 121509793849485) (lf 121509793849485)) (node (lf 139104127639725) (lf 8781316786604770230280) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 32437673631771) (lf 7600842263873569800208) (lf 747687703600218148) (lf 32437673631771)) (node (lf 8120639543) (lf 8855419026968287068190) (lf 8120639543) (lf 8120639543)) (node (lf 14027432081) (lf 88520081948684) (lf 14027432081) (lf 14027432081)) (node (lf 679987) (lf 8707502790911056789516) (lf 679987) (lf 679987))) (node (node (lf 1319071) (lf 7379472332187444281368) (lf 1125991174495682598) (lf 1319071)) (node (lf 4228341807) (lf 7600842279266732589100) (lf 4228341807) (lf 4228341807)) (node (lf 121510733373595) (lf 882794047985975322) (lf 121510733373595) (lf 121510733373595)) (node (lf 14020102025498287898684) (lf 8560199054298754662412) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 3892690987) (lf 6641602571436743295004) (lf 909834882371895364) (lf 3892690987)) (node (lf 1646665) (lf 9371873826633658515502) (lf 1646665) (lf 1646665)) (node (lf 1826977) (lf 127554154201138) (lf 1826977) (lf 1826977)) (node (lf 3424565) (lf 8707773007988211138574) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 40134926082057) (lf 3359055) (lf 738671706104954900) (lf 40134926082057)) (node (lf 90673421238059478307602444) (lf 7527082315773431414812) (lf 8781713137456840015942) (lf 90673421238059478307602444)) (node (lf 128106595147913) (lf 7896107282434980642868) (lf 128106595147913) (lf 128106595147913)) (node (lf 1892519) (lf 108862456348742) (lf 1892519) (lf 1892519))) (node (node (lf 29139004497941) (lf 6641530507245635469328) (lf 8560199059796312801302) (lf 29139004497941)) (node (lf 16174686383) (lf 8855220868584682405918) (lf 16174686383) (lf 16174686383)) (node (lf 52232104534031) (lf 9372081013107238862932) (lf 52232104534031) (lf 52232104534031)) (node (lf 140203907735787) (lf 747672308289945608) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 51129237069845) (lf 7896107262643771342864) (lf 7453367401470543560740) (lf 51129237069845)) (node (lf 34638576050203) (lf 9297942731852075089960) (lf 34638576050203) (lf 34638576050203)) (node (lf 1761367) (lf 78073983287310) (lf 1761367) (lf 1761367)) (node (lf 139654621610166) (lf 8559982881516640485388) (lf 139654621610166) (lf 139654621610166))) (node (node (lf 3624255527) (lf 8043618169236979400728) (lf 909820588720734250) (lf 3624255527)) (node (lf 516145) (lf 7896044227642150830124) (lf 516145) (lf 516145)) (node (lf 6241755165) (lf 891802896977936420) (lf 6241755165) (lf 6241755165)) (node (lf 1056893) (lf 7453160223793056235534) (lf 1056893) (lf 1056893)))) (node (node (node (lf 42334217805837) (lf 3440993) (lf 882786895388885012) (lf 42334217805837)) (node (lf 8707709976289488486540) (lf 8043618171436002656284) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6040436811) (lf 9371846809433940754486) (lf 6040436811) (lf 6040436811)) (node (lf 136904835670185) (lf 137449758998610) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 47832447049751) (lf 9297870661063897497616) (lf 8781415875692177211418) (lf 47832447049751)) (node (lf 31339638464533) (lf 7527109338470707314718) (lf 31339638464533) (lf 31339638464533)) (node (lf 122609439694991) (lf 88519813251080) (lf 122609439694991) (lf 122609439694991)) (node (lf 9372026984762366017710) (lf 74772294025224) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 8117414157133615890572) (lf 6862891440528599253016) (lf 1062939679261343780) (lf 8117414157133615890572)) (node (lf 1126004373065261226) (lf 8043618178033072422952) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 8120901705) (lf 891801246838079508) (lf 8120901705) (lf 8120901705)) (node (lf 8523849851) (lf 765688905822715916) (lf 8523849851) (lf 8523849851))) (node (node (lf 31338833174537) (lf 9371927857734559154200) (lf 1071964470836232242) (lf 31338833174537)) (node (lf 1515697) (lf 7896134299634698403884) (lf 1515697) (lf 1515697)) (node (lf 6376087583) (lf 882796797234806822) (lf 6376087583) (lf 6376087583)) (node (lf 3490065) (lf 8707601871202370748430) (lf 3490065) (lf 3490065)))) (node (node (node (lf 43433863553039) (lf 3506553) (lf 909808494092828692) (lf 43433863553039)) (node (lf 97318524510351) (lf 9371873816738053865500) (lf 97318524510351) (lf 97318524510351)) (node (lf 51132458639373) (lf 7822338323837052616762) (lf 51132458639373) (lf 51132458639373)) (node (lf 1941613) (lf 639585919380340744) (lf 1941613) (lf 1941613))) (node (node (lf 84628054252200188107210772) (lf 7527046280379342618640) (lf 909811792627712026) (lf 84628054252200188107210772)) (node (lf 11437260579666835849238) (lf 8043708244528061857822) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 5436465169) (lf 738667307118895116) (lf 5436465169) (lf 5436465169)) (node (lf 132507192074417) (lf 1125974681821265928) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 105014032031887) (lf 8855148807692109463576) (lf 1044926379994791974) (lf 105014032031887)) (node (lf 12685107373) (lf 7896161319033439420456) (lf 12685107373) (lf 12685107373)) (node (lf 67626206978075) (lf 82472029798422) (lf 67626206978075) (lf 67626206978075)) (node (lf 1144052860663447738) (lf 7453367388276404027404) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 128105521160329) (lf 9150296715071022415900) (lf 137447141425202) (lf 128105521160329)) (node (lf 1630279) (lf 7822239238048180518958) (lf 1630279) (lf 1630279)) (node (lf 17114587295) (lf 93469293559850) (lf 17114587295) (lf 17114587295)) (node (lf 3490079) (lf 1044913185855258638) (lf 3490079) (lf 3490079)))) (node (node (node (lf 26939175854089) (lf 5756068777307456864272) (lf 7453223278585886048278) (lf 26939175854089)) (node (lf 8781505959783715651726) (lf 7822176178857304195102) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130305886822541) (lf 9371900862525073948744) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057627309) (lf 6272586614173472079880) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 31887850700827) (lf 7379508356586416799760) (lf 765702099962249252) (lf 31887850700827)) (node (lf 8120639529) (lf 9298239963929923944478) (lf 8120639529) (lf 8120639529)) (node (lf 50033618231379) (lf 1062926485121409036) (lf 50033618231379) (lf 50033618231379)) (node (lf 16980287669) (lf 666609714020384780) (lf 16980287669) (lf 16980287669))) (node (node (lf 1351717) (lf 7527055291976643887128) (lf 93463991697450) (lf 1351717)) (node (lf 4228309023) (lf 6862999537914772619308) (lf 4228309023) (lf 4228309023)) (node (lf 138003676356763) (lf 141297579606042) (lf 138003676356763) (lf 138003676356763)) (node (lf 139105067180221) (lf 1044912086343893004) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 128655344107691) (lf 7600833263271384809500) (lf 1044942872669470788) (lf 128655344107691)) (node (lf 40136939708425) (lf 9298122879135705120814) (lf 40136939708425) (lf 40136939708425)) (node (lf 1810593) (lf 137449758998578) (lf 1810593) (lf 1810593)) (node (lf 3522871) (lf 1071934784022396942) (lf 3522871) (lf 3522871)))))))
set_option maxRecDepth 524288 in
private def p37809 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cae3d0872a825705c4095412982e204a2093c171024d04b60b8812c8f1b1e743c6478f8f3a1e3a3c5c79d0f15021e0ba80868e531e8439447718f3e1dc2046c175011902260ba80888dab1e8c36a40e382e6038a06fc17301bd03860b980e08ee71e7c3b947778f3e1dda3b7c79f0edd1dd63cf87748da31e8c36847ed902a1fb23ecc8150fb120de42288368fbf21143ef4821909e208240dc84f10351fc642787f08fd3213c3f4482f90b620ba413c85b104d1fee42d87fa906b219c41a481990ce2062401c867100520ce43988328bdf211c2f7483d908217ba41dc83f0bdd204641e85ee901f20ec2f743ad90220eb23d3c80f0759054e0b7815282ab05bc0aa408b82ea022a0abc16f02ad0dbe3d3836ea56705d497b52af8f464b4a502c54d25651eae1858a048f4b13cc957409b82fa026a04ac17d012902660be8098827705e409d409782fa025a0b5c17702d5059e0bb81668ddf1eac37746ed8f561bb2375c7ab0dd51ba63d586e881e705ec07940ed82f603b2077c17b01dd05a60bb81688f371e943cd47858f4e1e12064c17b019104f61b5813c8fc7216c3f1529f8ece1d8a409c3ad0bde4a7c4094809875a0cac4008808a66b20241d65333875a205440944d582b201c2267c619098e0fd2141c4d50bea133a13ec27d07660a0a3f7c8730fdd4cc62398242a65f09a403b532d8ca208b40ff532b83d600a4037532984d24c5a993c26903614c960e0819ca64710a4990c00708614c7e2b6843ea63b14841f4531b82b2035298cc159022d4c5e0ac8076a62b123c21f53138a3e0fa239fc73f18e54c461068bb8a61f08340fa530d87fa0f42985c8f5124e018445a53098c3e0a02983c05d00be2a72982c14300d110be0b880a105fa038a216c42d0c0210ba1b7c36f0f094c0e27985a50c111b4e3d186d2a6030a2c368413f82f204fa2a5c35b0ee9032606483070a954bfe32586c6a5bf0f2c2708466a5b717bc96f8156881b14ec1e5840c8fc3054c2b892db0fc14bf60ba803b0b3e04b297dc17106ae00e409647bd8bde1ef406f454b8a9603ba17fc2690401072617f81c8a5f321443dfc8450f7d4bde14b84e901114bd62d092e125de1dda979c5a106b61ddc09492ef90da1f5e42287d698eb19743064a4798ea29d452380fd13c531d69778acf01f231d2978c3d709191ed63da87e0a4cb499436a52ef81f603dc57e52ed865207d2455d2ed115600fc47652ed807600f450352eb89a20fc2432c61d0c191eb61ad85a10ee61eb443252e98c2218323f2c84f0fc91f1e42d87c6901b20341d652e78c261832972c17301c60234971c7c710b61eea3ffc7b50ffd1fe643987f896732ce409547cb908a1f2a970c35b02594b7e3ed883aa5bb17bc3dec7c710b620fa3d8c7b10f794b6e3da88388fb721cc3ed52cda59a209a96cc50907a52166166800904711cb62f7872d253a20fa3e0c7b50f811f4e0b887d28f5f0eb440687af10b21ca23e8c7d110ce1f12426c7b110994b5e0008242902f213c40b52d583c600140f452d3852e13a436a52d186b61684396877710ae4b3e4338864a59b216c43447cd8f6a1f32362c18b03c51b0e362860b0d854b2e30b86bca59318641fa52c782b20442962c0d9004d4b0e3d285db0c112816150818b03c10d661ac834f069628121acc9f906b22912959c4f325654b0659c812c908717bc4218514a57f1e742c7874f257717bc95d878ca57b17bc93692bb90e220ea93dc60f24f54ae694c8790a56f05e41b08389078d4ad602f805d129d4ace1eb842aa5631bdc78246f18f5613e43784cef99d633bc1e352af87ae16ac24252ad8c6e1832955c7ab0de134b66968d2b078d4aa64ab805b1301202e40583aca54f1bdc78b52a58d961a6a951c0bf13214a863c69299a5320eb294fc7b5108d4a763d78858967317bc3e8886710792c5e59c8385162d1f9e43387e6827b05e42d980550279210e41e882590ce20923d9c7b3108617ba40ec84510394a6e17883ad24da4a66404887190e621c23fac3ad0fea219c40547ad8f5a215c39452978bf210ca94ac64d0d114a4e3268ce38c3e1832670cce319c20f1a6d8c2a106ca062c11c4daf9b5e36c41e347d3825a0b1c3e987f790b61fda948c65b0c194a3e30a860ca51b188430640eb82f603aa945c64d0c1934c624e83e49a5f34bc69883c6a513174c2c24db582ee05ec4a64db39b6636d41e3528787120cf2942c44f08794a0e227843a81e305ec0785281893a47ba0b2c177071a059293fc65324e949f630c860ca4f7195c306527986b649aa93bc65724eb185c30652738cba1132938c7930c2e1c92400c873100149be329860c8f231e742e38790a4db1e743c8526b8f3e16841d6812d101649a643387d0a4cf1e8c3699265875a2134427880e8cd31e7c3d18668a4c717bc4198873107520b6439882c903f2124439881ea4c309340cd47a98c3a1c8a301c001091917f612681f6877b1c7c168819e81671e9c3d487010e0602cc1de43c3840606221dec7a70f521c0c38083bd0c0617f41e1851d00260b3a92fc11b0205497612781f2a4b7095c0cf525987fa0f9292bc11b015549560478072a4a7114c21e5251893610fa927c20303e549361eb8482a497085c22d92498236011a923c45307a9491624d83e8a487093c0fb52418c3e1c7a91fc3130569) (ReplayFast.packedGroup 6 0x6b294bc4f3252e12329a5c61b269553167f18fd909363f6aa61c2270d0d53061848346a97f184494854bd853a01ac04b4225844a089c24654bb8cba0e641c782008d7b1af4363829f255552e632e844924e60fc41fa94878b9a521aa5bc6cb0cd552d622a83d0a96709140fe54b18cae07f2a57c45507a952b619d8114a95716cc09f54a988160f42a53c07b0049529627c86eea947186c13b81b0a9430e04409549fa38e0ffc8dd549d8a62034aa4dc1d1091718540d74487891617ec24345db8bb61e6a998c471266152661ff83d0a92f0c3c06654958c4206c2a49c63f03d552461fe83d2a8f709a432b861b28f60bfaa47c20106be07f2a46c25d055206b2a45c1db0359522632b861b0d8d521e2a392b6a90b128421f48498cb609ac424548384560cc619881fe827708b4996805706c2042c004813aa90311bc20883c6a8ff1974a3ec621040251ee0d681fd07120c14a375479840251bc0fe54778726032c2ec816aa8eb19740ff5473891e51c603c8072a8df0a841af8346a8db06b40d4860b07120802a35c17d02ee51a6134806ea8471874a115467801e14726ffcdff0de637caa32c1b90335518e0bb81790dee1bcc6b98dd31bfe518619d810ea8bf05f40bb817b135a225402e895aa8bb18142ff800700061472a2dd45909de1bbc265828305561774037545989de1abc14f86eea8af18841f854558c161a2434284f50ddd514e27c86e8a8a3185c3c9871ca6971afc363934b0359513e1f38027033a147c06b82d101a551361c685d3021a059aa25c2d90339512604d829d03f9511e32c844aa76f194c9d845eb8bca17a42f5874306f64edaa22c37505e2202aa21c5a1259e49a43f3877502560ca410e54418cba08040fe835f0546090aa1fc471278d155e2a3855501a503be2ab80eea87b19cc35186ec8c6b4aac37687850c6a49baa1dc003000204fa3e8c7d101bd50e61b494378c1a194c3c254358c1e1b5c36054338dae1a1a9adc1d9026f0b8c0d740b3816604da981c0b326b54ade05993028c1302cc95b43c7816618221a3c0b3078d0d161a283af068d50c637786e9053e50be11181fca85b502c57d542b81f22912a14c4bd0899509e17681aea84b12240068482a84714c41fa54218b960e1c95d541f801608faa0ec68f0875251e4ec80b9128d24f64e680bb1279506e438878ea813294c56c80f718c12a3ea0489fc9513271c54780fb1511506632d833b03fd1f5609592b30f621f5206dc0db1025505e229843aa82b03644cf541389360f92a08c20b0309503e53c8b350176259aa06c65b1091502e63980f714e5502607c8a8ca80f076c13d540588b62ee2a01d29d107550063d9885f0e514ffe1fb83d2a7fb2b1455780bd12a14fee3a08acea7f3013404d53f788e611229fac01b25c94fce29883f2a7e30e1c3c653efa6ae20429f6c7b3070a21ec3c653eb90e21e3259cc17106ae00fc59c53e9831608ea9f3c1bb03354f962ac843ea7c708b424253e186764cb29efc64b0c194f760dd819ca7b7095c0cd53d98ca218329ebc651045a07f29eac20303e94f4e967881090930cec100484190e249b23b6c28b10822124428885310e24ccc3d9876d0f1d4f46127819aa79f0bb40d853cd909a21e29e5c64f08f2112240cc8190f714f2632586bca78f193c22453c590da1dda0b4c06d02d14f0e14f86ec84fb09f413f829b035d05a61cb81689a2b344c68a8608a7830fdc32253bf80ee01c49dec29d01354eee24d843a9ac7358c6b083c6a773057c1398076a76f1dcc9dad2cf10154ece2508253271e07ca9d8c60f0c194ebe24786c6a75b059c03b53ab8c320fc267dccfb19ee0f1a6bfcd7f1afa0f1a40fc4ad103e1b4a9d4c6ff0ec54e9e27a92aaa74b116c2298f4ca7470a9437653978c2a4e5a9d0cfd707fe39629cfd2630ae14e76168819ca7370ffc743539989de0fc29cbc1d103594a6694c878ea72b102c9a953938232011a9c8c20d00894e3e21d86650d354e3630983f0a69b4d341e8538b8ab24a129c4c0fd00d14e1e24988108fc316fc3f053858a120f529a6c3f7269904d609a810ea70713bc37653818d9618ba9bfc61504ca4df60ea81ac826f04440bc81370c114dee96983f4a6f30c044095377881e0fc29bac61308260fc29b9c1b903094dc612981f2a6cf184c9b3536f8fbe0eb29b6c7df100d4dae126819ea6d306fc409536788260fca9b2c20b03114d8e12681f2a6c3101c1f3529f86264a7a741c40b1d054d7e24e843aa6bb0364062535b86660ce41e35359862607d29abd2cf0ee54d560e581aca6a7114c1e8535184164d029a7c3ff07cd4d2e277934aa69b4b4c1f8534b85524aaa9a4c453268f142c1ea53459b32204a9a1c1b303094d060e28184a67f147c24783f4a67b0a2c406533b84ee06b299cc1b1266f09140f95301848a1b2436052f780f6011297ac1f3036609140d652f38ca649f2970c7b310f5199e3b386c90ccd4b7e106845b0cd94b4e247843aa5a3116c21d52c18d8e156498a52bf893a0fa295ac6d12553213441e529b87024a6a3f0c16f0fc149e60b892c0a4d70dec95f47ad8f3e1eb2439c17125e91f4e1a987d290cf1e7c968485b82e249aa427c17125e5211e95a92a8908b05c493c442f8a7a10ba420c7a326011036270840c907f165c96f454b8f3e152a40ac17125c1)) (q (ReplayFast.packedGroup 6 0x5f40bb806e824f04a40a987db0f9d037630285f70c0e17fc68a850b1a3903160be817902f653fc0628009024e228c44680dd0142543448e40dd82fa049c0bd888d02f2228c06280010012002ca7f83c107760f141da8cb5195234ec696950d01ba24742cd853d033205f40bd888d02f2228c0b681a7141a0bf40e1835301be073e3e3880c83330e6c1ce87d1025903761e080c500120eec1da83c5001634b40008cb5024e53fc69d81cf037234bc0d981c51a9218540d68245038605f40bb88b302f6223406e8ca902f2228c0b6950d123a166c5068353030204b43eb83ad029e0de468381f128d234ca093c0c5001200040cc8cb5024e00641dd83c100160f141da8d2d29fe069c69d41cf87760f041e283b51a5a069e0be817907a2113c0e78184824f031400494ff033205e40bd8941034e166c0cc812702f605dc4a98179128203e407b899d134e20540628009033253fc69d817b02f225040bb8953024e03d407b899d13520eec1da817d068607e402b8aa9889e0f424d4c17b02ee254c0be806f12fa016c68348158eaa26a440a87d710da2aa20d3c3d31a75049e0bc8177018a00240cc8d29021e04440bd894129fe18142fb85ff0a3a268c2cd81270fae21b455481a70b052aa639e87551352289e1ad8772834f06640bc80c50012351c0bb8d29022216043798d4e83330314a7f81990016002400081a702f605e44a08a27014a0f4a513c3c1077605ec167898a941b05f40bc83d10312113c0e7c20300ad069e6608d9b034e0c4c01381b3037207146df8e0f0c2a06bc1688deb057a0ad20d3c17b02ee254c0bc8941021e267407b8d76833303140008009001653fc0cc8cc101b200646ac81cf0c0a0f040bc85ff078a07844f480a12a110666062800b001200040d381988f771cac94e87ba834f05f40bc83d1089e0f4c02b80a3078506661e0817d02ee05e41e2817b1972036400c8d51019a06644e889e903c2068403781a7141906660bd8177197203646a880cd00320f040be83c5013e06645928aa903c206840378bcf034f016c685419987820eec16740c5a9fe05dc0bc8ceb018a06644e8950702fa05dc0cc88b3018a069ca7f8ceb07820eec1e283b52a2a33620e7c17b02ee54720ccc0c529fe33ac1e0817d02f20eec1e283b52a0a0664a8b88a32a06069c65880052a310666a8280c502fa05e40cc81cf11450666062950b034e54046728199144e0b440cb5519aa363382a80c0c52a0a53fc675817d02f6546465880352a0e54040d08a26aa3354140629503039f073ca8c550599b2000c65895032a2e5412a8ec2ed01995456007951519c1541666c80031962540c0e79505056a33a2a82d4ff2a0a33aaa8cd51919d1546e1e980a3030d546604f82b4834f05f40bd81b3003200d465840c582fa05dc0bc817b111a25044a98199039e542c4c6897d034e0bb466d80c50a3e0fcc678852119ed545e0bb8179062603dc0878cdc839f066416881cf036629f630f81ae839f05ec0bb82d1019a336c53e81992a2e073c0078cb1258a3362a8bc17b29fe33ac1e083bb078a0ed467095171962000c66c95072a1a268c0528186aa2f53fc67583b5078a0f041dd8ce1002e0054a8ac1872a0b05ec0bc82b725b202d253ec17702f629f405c896883330f040be817707760f141da817b19ca066401a8cb12a0a33640078ce10372231c53e89692a16065c16880b9019a336aa89c509056e02d2a85c17d02ee542aa82c17d02f6066401a8cb119ca54144b481c119fa5446308950f8e5e191aa86c6050bfe1472a82c19902fa05ec01a8cb129fe027430285ff0142541400c95098a3a2d12a82c60502fa17fc28e891c833333940bb817b2a0a33640cc82d1019a336c16c8ce8833306cc0be817702f6542444689530332542e122805b00de335aa84d4ff19d6541e05083d2aa0b0f041e2800f00060782a81c17d02f205ec4518941003227a4a808245144e0b440d0819719c9289e0bd8179128205dc4e880cd144e02e466d550182f205dc4e8817d2a02228aa7fc3c102fa05dc0bc83c502f6004c003800d0022336465894ff114627444a080d90032336c4f480cd03c20684a80c06f2a062832a7fc007001a32c4a8081b329fd5406003800d1962004466c8013078205f40bb83bb078a05eca8080d9013e336c06682cf11fe2aa459281e1034201bc5e7950380b6335aa80c007001a009c65854ff801a004c00894ff2a0233641da83c507820eec670817b059e33a415e898aaa0333641e0817d0776027c00c82cf11fd53fe66c83c1077605ec4b4809f059e2c92a7ec40b07fa3312a7dc307035d52f627894bc81d3075c0748034a9f3168c2e685848b53043c2d4813e8483107c1f8423d847a0ee412054f7894e4962a7ac29709d21b4a971c3010a860384971808aa9e7016c1c18156a9e3138c2cb883aa9df0c1414d81a103d153b61808728a9d715342a283f2a9d317c42fd84d0a9cf08cc1178346a9cb193c30654e3897a1122a70c3f50e321b0aa6fd4a527321bba378c6f127324aaaa6ec62128ae0fd42a38432a9b70a7ca2c94a528ad4cee30d933aa9b31de43af54d78c2a1912a6ac65509821122a69c2e7036153460d98024a99f13d49e154cd89de1ba2a65c43307e55316a6294c9a992128425391c2a993475424e91caa98f169c3c2418d831a) (q (ReplayFast.packedGroup 6 0x5b40bc86070bfe4ccc1d6882b0fae4bf4a04812d15d20f3c1eb8e170866120c31b83178cb21832096c6070bfe166c0968037091a0f2428a42c7aa8a0f040be817702da05e41e2817b13b622a41bc831b14e60c5c37d86f9144602d4531834905f6028c29e8ca9039e27c4a9f8a6f052e20343e387f701c60b1c00b801b02fe524c52541cf80320a4c0e780e2862f17fc1dd8179063629cc3c2817713b60de4aa28607078a29c418085430f164aac537885d0ea624fc1a58349062e280c511860d18da27c43138df698db0f041dd83c5031608ec0f181a3040124fe0bc817d11520a5c2a183010f4205b4999886129d921760bc817d11520f14303831b14e6551453883010a861e2c9558a6f052e1e842ff83bb0f0a05dc4ed8379010a05b43b28a470cb6194c2e5883106324a82418cde71bc61b2c6f2478b82f229c43d085ff07761e140bb89db06f205f4454816d0c0e0f1431193b70e561bb44308a6f052e4ccc1a583491406288c21187650c16196c9f4864288471d4c974431b82ee05e44ed83792a8a0d3c18d8a710602150c211476b8a8653b2211c79f02f205f4454808502ee05b430384230c461cac42a886110e24ccc1478289052e280c50b8a6f27461ab4346878b148d108e3cf817902fa22a40b68607078a4aac42e8a6e86370d3c3cf876702ee05e44ed837902fa22a4aa2808502da181c1e2831b0ec2291c72384232556391453786cb052e1e2c43a887d259e4ccc3b982fb0b32288c301c6fd14c5108e0428e4702f205f445481770ed629bc33086632812280c0ee8cd500360064525863f13e1077630385ff03ba108c30141dd82fa0eec1e2817b006a077496b476b82f205f4454817b2a7e18e44f8873f806a006466a45658ca61d8a18dc34f0f3e1d9c0bb817913b60de40be88a92a8a02140b68607078a05ec386870b145e034405c82f51ad21e4c3b186ed0cb629bc6aa829706464cd43fc82dc810b05dc0bc817b0e7e0c6c386870b01a202142b283272a8a1dac07b8a67145e02fc6ab476b82ee05ec0688ab715de02f46ab456582ee05ec2ff83bb0e7a1e140be816d02f2181c1e28ac7122e31cc51f899f18da30cc3cf85a106b614e42e282f506fe1cbc9558c6f052e13a440940858e7a17dc1da879b0bfe0eec3c2817702da05ec2af856b0aca55343b4942b0f3e021407c893f27fa2b1429c8523907620bc29140858f3e05dc0bd80d102fa05b40bc89cf1142289451e80b905ea0dfc29c85231aca20c4416876b0f9a4cd4407808501c155360bb81792a9d0c6e39f85ff07761cf43c2817702f20c6caa6954f81fa03ec3a489e0aa9b1cf42fb83b50f3605f40bc8a432a9a24fc07c88a109d2137c52086ab147155363b48543060217fc1dd873d0f0a50ac3cf85650abe552e0b69400aa9305f40bb88b1052e2b22521c17702f22b2c07c8a42a85705dc0bc942a927f05f40bb88b109d2137c56486ab15811da60bb817902f624fc07c895086371cf42ff83bb0f0a05f40bb816d0c0e0f140bd87692556552418d8ac7122e31cc4cf8c7118de1e7c394c35b0602150c14b87290f821f349998149028a5506959811b01bd0c6e0be817702da0c6c190954501ee2be457d88bb2a822bdaaa4c17d02da05e40bd8a3f14e629c4454894914de0c6c19095418f3e0c042a1885d852e1eba394c8610e511da639e85f7076a1cfc3cd85ff07761e140bb81790c465504193831b06421da442e8a0994e203dc57c485daa8a05f40b681790f420c042a1872b10aa217443087f9109a4cccaa495432a9603dc2e485c5028e22a452d8a6705ba0a2435d87191411552e346817d02ee22eca7a828915ee1ab454e55498d1a05f40bb954901ee22eca7a84df15ee1aac56f55498d1a05f40bc88a929ea137c53786ab14b51da619485ff07761cf43c2817702f2551c539876924f63792aa3c0f70b422beaaa2c17702f205ec4ae80f71291550e3d0872d8602150c39655418d1a05f40bb816d02f205ec563891718e628fc4cf8c710f3e168418085430e56217442f884d29ea31bc3558c690b92137c3d9553f8c0e0f1431d92aa8e7f05dc0bc873f148d54f604587b10f4d1cfe2ff83bb0e7a1e14a9d95390e7d4dbe05c82f526de055aa9dc17702f21d3c3a1942caa7305dc0bc8741285750ac56655379af6337422d8d82a9d753ac1e35535814a0f52984c3990d6e4c22a99c299048554c61048184a997547ca65552f8b9a14caa96c269035954ae32b86c0aa53094c34d40cb819617640b355278cba112228cc2a30135145e28b8519078d5496238844aaa47195c1388200a5934b24a4393aaaa430bb4a51551f87e613b41fa551d889613ac22655198c9a1de43b155178d4e13bc3774415882a0fca136c26d04be0d1aa8ac65508995436a1f85cf0895542e32e833729761d929b6c379065a4db40aa55098c26104c32255058dee374aa81c6f71bdd540610b8184a9ff1bdc6f652cb82ee05ec29880ce9b371e4c9654d598de6341269dc0351a5f00140f14d158bfe181c2fb86051a2a00dc00084331966102c0624ceb82ee05ec4ab80bd15b928361fb81b30c8d26a60be817700e1269e66584071c692676302817d0c0e05ec01a8007085125060be8177114712f403848159af20ffc65b47d187fe03120fcc72f0e05070e16c8dc2834f37641ff8cbc8333) (ReplayFast.packedGroup 6 0x28dc9268a3a829305240be8179025a03e445086d3148213a40bb86b3148e1e742df8769010a05b4a1587610b26391c72486630cc21b2c4fc8a371c8a07743968a4283bb05f40bc88a103ba335400d8019146a18fc4f3414982fa05e409680f911421b4c52084e902ee1acc523879d029216fc3b4808502da0eec2ff868d0f1e21ec3f987852856164c3d985430e7e290a3f9c6530ec91cfe43a92cf10f605b40bc85930ee61ecc1aa853d143a1bf451d46d382ee05e43598a47029205f409680f9114216fc3b480850c0e0f140bd86ed25561a3431187e50f1e1d8443b929d0da6290ca9f86390e7e279a369c3010a861caa359c17d02f204b407c88a1010a05dc30383c50d66290437692ab14e21aac505807500b64edc69346b3829205e409680f90ed202140bb817b10ba1acc3698a430e1a1c2c51280d101721e4c6b446d38d1a05f40bc80f91142282c02d84e9052e1e8c2df876902da150c42a87b3101e1fcc42887db04b61b4ca7986270172067242ac17902fa05dc1dd85ff0b26156c52287850ea6183435a80751a391ace09680f902f22174505817d114216fc3b485f7076a1e6c3598a430a861ca42c98a450ea61834a7687150e2e215451e8a250fb602fca79485d829204b42df80f90ed217dc0bc83c5076a1a943cd86b31486150c3948593148a1d4c30694ed0e2a4c2438b8855147a016451287db017e055a394c12d0ed2150c180817d02f203e445084e90f4616fcaa546b3876a05e407c8769078205dc1dd83c502f61c343858a2501a202e46b28d670d961cbc6b146a58d660b1e35b860c829305f40bc812d01f222843b4808502ee0e7c1c38149028a0e0c1bf8a4714162894538870d1482290c27492e30032279c6aa81a1032e32a43c98dce825b05dc0bc812d158e1ca463782c7070e0e0c5238a7117c90b1e0bc812d147e05dc5638607078a1ca463786ed25561f94a05835b0b421a340bd899f058e31c42a183010d4a05f448b808502da217452385cb0f1e21ec43e87b32666137c1448c690d5e2f9242ec607078a1bb40be891702ee2b1c0b68a710d562f9463482890b92137c40947e5877617fc9db87848e5305ec096899f058e31c42a183010d4a05e451f817d122e05dc56383c102da0eec2ff83c5052e13a4394940b0f0a1f940a6835306ae04740908c1517424b9400b8019167e062c3d581eb0476185494847e582f6267c0be891702ee2b1c0bc8387029205141c1837f148e4b8c5f28c330846005c00c94ef167d05360a684e9052e204c1d6811f02461efc3e592b30286037a0a6c297029a052c0a383ad0f7e1f2caa042c78d4a04b40bd899f02f205f448b8177158e021442e82c705fa0bd417d8b3f18663054a9f870d18de291c27485cb02f6267c0bc8a3f02ee2b1c0b686fd0df631aca05859b0a7a4fba352c12d02ee2b1c04281790c0e0f143d1879d0f3e32bc6378a47281617a63a986ed0d4a1832163c12d127e2174163817b133e05e451f817d122e05dc563808502da0eb440587cb259e1f9459f8019085e17a463547e5825a24fc42e82c702fa245c042953f0fca13a4637493f82ee2b1c0bc838706fe291c3868c3290bb05e40968a3f02ee2b1c1a9835b182a1beca0547e582f6267c0bc8a3f02ee2b1c0b683ad10161f2c96785e918d6166c29e80a11026051c06f47bb8f961efc2a0878a8bd31be4a0585a10ee50b1e0be891705260a5c59f953f18dd04b6042817d02ee05b4aa282c701ee0d3445d812d0bd2179429e85410a862ba45698af903920c6c3d6933305260a5c541885d15ed1eb60bb82fb0dfa2ab218dc17710de1be449f41c982ee05e41ba837b156e1c34523412d82ee0b1c07b817d11760d34aa2808502da05e40968a8300320a4c17e831b148e1eb457b87a309d20f3c1ba8ab70e1a2be431381c90f7602320e4c2fd052600640bb817907760f1401b803902362a2407182430f9205fc3f281c8879f0bf41498019075a073c3df83ce8f5b05f40bb88bb02da181c1e286ed0d5629c456f8075153a137c9838377194e54f218dd54505fa05f40bb80f711760a4c00c834d02da181c1e2879d06f6073c99983ad023621f43df808d0bc613a43c78af70d1a1bb2096c177058e03dc0be88bb2a8a02140b68179063604b41ce82f506020bec55b8af9155a54fc57b84e90e1a291c3898aef0b861e3443d87b30df6551a096c2c701ee05dc0428179025a0dd41bd8ab7148e355457d81770e1a1eb457c4ca98bee0f141da8ca89aab0eec2ff87850ea61c5c3064ca98f3609ec636c65b0ec529c630383c50d5a1bb2096c2c701ee0c6c0be8177117602140b681790776181c2ff83c5025a0a3c144829715122a7457b943d0dda217434686af0d5a2b4c56f8a470eca139c2e387850f1e551c970412d858e03dc0bb812d155a55140be88bb02da0c6c1a6880d0f8e0eb43df878b0fae4ccc415886f14e21bfc574859b14e504b60b682c701ee0c6c1a6880d0f8e551404f812d01c529ce05092fd07a21452538c2c7069a03dc04281772a8e24fe3b98afa90bb181c1e2863d25551e2e00d84e70c6f038c1e7c11b01190c6e0bb87a30f422bdca9f8af8825b05dc16380f702fa22ecaa283bb0c0e17fc1e2801b15a604b43d1879f15ee18d457d412d858e05dc07b954502fa22ec00d8ad3002e027c1a680850c0a)))) (q (q (ReplayFast.packedGroup 6 0x178c95586ed0d662b1c3a08699159d1ace0bb87490e862bf434cc69f25d1178e5648af70e922bfa1f1c6990bc605dc359865307c61ad439f8ae08d6b05dc30383c525561aac3f28ae28d671a642f1808502ee05e40898d850f0e1a5a34cc5e3010a05dc0bc81130eca19646bd8d83087617ae2299537001a35da2f1c08502ee05e40898607078a0ed424785e30bd61fcc3b286ed1b0a196c5808695153e26a413f45eb8c0e0f142f586ed276e4aaa2f5c48f02fa05dc45e8aff0ea617ac54f81dd80ea07722f5c787048a1a641638d848bc7123c042817702f2044c3b383e31b0a1d8c32c85eb1af50f8e3b38564825b02140bb8179022605f430383c5139e276c44b812d13ba1bb495587e513c21d246c3876114e21aac1f1412d82ee05e44ed89cf022602146c1812d1b0a178c4f087490cc2361c3b186591af618d621d848f0bd712844d48d088bd3091403745e382ee05e408980851b0604b46c286cb1b0205f444b84e9052e05ec49b89db139e32ac0b683bb0bfe1e14211873d13c60dec2de814913961bec37f89df13ae150c935414986920bec1588808825b05e40be8177112e021408983bb0bfe04b44f087850fe6052435b86b507c7272403a89d503bb017c68441498bfe0eeca1b412d82ee05e44ed89cf022602143b387490aca361a042c17702f20eec2ff8085025a052407e80fb07c6178c34681dd148e1fcc1bd87850f1e278443a8593069e4d5a0eec12d029203f407d85e90bc60f8c0bc817d02ee225c0ee89dd09d21e8c042816d077617fc3c9878513c2164c1a793ee8bc705dc0bc812d029203f407d81dd13ba05ec49b85e30c1617ac38a92e90e2e03444ec89cd017a359c6b286cb1ac117ae2f1860b02f204b40a480fd02fa05dc07d889703ba277414b87a302f624dc042816d077617fc523876506f61e147238e4913c21b2c2c9834f0ee6391443786152666373c17e82f5033917a60bc817702f624dc29c854313b21c2c4ef45e387c605e4096814901fa05f40bb80fb112e07744ee84e9052e1e8c0bd8937010a05b42f189e10b260d3c3b9886d0f6614f429c854313ae27644ef86fd0e16272c52382fb0bd5178e1f18179025a052407e817d02ee03ec44b81dd13ba13a414b87a302f624dc0b683bb0bfe1e142f186fb0dfe277c4eb860d25220c042a1858f0ea620ec3d98a47253a0dec39583ad0c460c6441845e38bfe0eec3c283e302f204b40a480fd02fa05dc07d889703ba277414b87a302f624dc042816d0c0e0f141da89cb06920bec2f18a470eca0dec32c865b075a4ccc3df887d0f1e1a444e4827f00b24acc01b8489047e274c01e8a888bc717fc1dd87850ac31d4c30643e3825a052407e817902ee03ec2fb83b50b7216f42b1856113b2291c3948179025a052407d80fd02ee16ec4ea85bd148e17fc35a83e3069e0d244f0943913950f8e0a4812d01fa03ec0bb81790b7a291c2dd89d50d7627241bb868d02f624dc2dc89d90e16277c180817d112e07744ee84e9052e02140b692670c4a27441f5879307c6389a0eec12d029203ec07e817702f2181c1e286ed03ba16f42dd8a470d5627520eec12d029203f407d85e303ba05dc0bc8607078a1bb495587e513c20d3c2c9879f010a05b49f745e382ee05ec0bc89370a82150c4e886b313bd07760a48177025a03f407d81790c0e0f1437692ab0fca27841a7879f0d1a05f444b817b126e02140b685e309be139c4ea89d10da61abc3598a471392277c1bd828906024a620a4c12d010a05f40bb816d02f20eec30385ff078a1da40a489cf116217a40ee8a4306021cb42f184e909be139c5648ac1157a1bb436986af0c6a1a345238a9928560e14144835b25311cb60bb8149025a1da40bc89cf03ba290c2a185e90b2a05b43968a470b7a1e2e3d9885f29d91cb6096876903ba290c2a183010bd205dc0bc8149139e16540b6872d280118de3e687c10c6d1cb60968177029216e42b185610b762b14560872d0d631ac439fc6b50c191cb62fb83b50e531e6c38a83171c511b4e30383c50d561bb20eec5e902ee052409681790da61ca40ee85b90b7a2b143858a468bd305dc0a4808502f2181c1e287a30f3a1e7c6578ac9148e17a4566472982ee05240bc89cf025a1da429e85390a822b0c5628abd0e16291c35995490e521bf438986f9154e2abca158355013e0bec1c0885a8e5305dc0be88b102f2273c30385ff006e00ec9788abe8d67181c1e286b28da705dc0be88b10c0e0f1427484e715922af4359c63925550776096817702f205244e7859502fa22c43b4816d0c0e0f143d988110bde21b493488250f821f340ee8ac9255654fc31c8a7b157a0a4c17e878a83bb04b40bb81790292273c2ca817d11621da4042829702ee05f44588179139e289c56686f90df62b0c55382fb06a61e2c5394149825a1da40be817702da05e41dd85ff02f603e42df88a10d66291c3ce86d3148213a40a487850eca19640ee8a430df21bec51d8a1d016a163c29e80a31022350c41285690a2507762ff83bb02921e1435987650cb2182c0be8179025a03e445086d3148213a40bb8a470f3a16fc3b486070602150c396873f0c4a28d40ee8179025a03e4369872914811cfe0b68e2d0e561574a01472d8e4e05f40bc88a1148213a40b686070bfe188c320872b10be1ecc0eec5910b1e) (ReplayFast.packedGroup 6 0x267c972853d0a8631ac37e86fe90632e840428677182a05f448b817b133e0f041e280170032006c59f8c5b102b062c95681ea8fe71ddc27193d28fcb0a5c27492648fab05e40be88a9147e027c042828f052e280c33e87408f9f17dc1da87cd87c61e6a3a4c67b2a711cb627492a9255d020e0bb8179013e0214a8c87490ea603e43968a470b7a1e740be88b10b2a1da40b6817b0df21bec05a8ac3154e14f405082fb01051d4e04f87490ed20214a8c865f02fa05dc0b6817902f622844e7872d0b7e291c3ce87530df21bec05a8a3b143a163c29e82fb0146020e6a7856d0ad6350c289864f025a20ac4128cd90f9a204404180e28ea705dc0bc89cf070e16fca1595390b261d4c3b74749810a546404f865f02ee05e407d80fd0e5a291c3a785bd06f61d244f0834f0ee31dc43a9d3eb10c51d260bb817b02f224dc37c86fb016a275c4e587458146353a3a0c17702f229bc07b8af68e7f181c1e2872f07c61bba396c5f7076a1e6c38493de8dff027c37f8c708e53027c0bb817928591bfe0bb817914111b4e04f817702f230cc55780f914491b3e0bb817b019d1b369498084813f0214a8c809e8d73192c36b860f0d7d1ade32593b08d671304a8a46a9878a0ed413c861b04fd1a9630383c5076a1aa4377861504f5198614b86d087c7192c93a41dd852e13a495a41558a864de20a4c64f025b11e4225409f82ee05e408981dd1b0d02160bc809f025a05dc08980851b0605246b7820b001635aa096c14907760f14096823b0016027a096c09f006e0f8c042817702f2044c096817d00ae236c473889b089e0de42df86610b2a0d34095873d0f9e1f6c41981550ae61ad46c286638f261fca04fc3e3010a05dc0bc8113029235bc6c1817d0776181c2ff83c519ba08fc106809f091254dc46f409f82ee05e4089808507c605241e283bb047e360c6b78cdd041a05f446d88e70cc21cf444d834d0b2a04b42df817b110a10d432c857310721f64094809f0142235c9d488e28cc305f41dd85ff0f0a361c3a488ea87c705dc0bc8113010a360c0a48d6f07c6082c1068d6b001633722b2cd770c0a181c40a8423885603121f1c17702f2044c04281491ade0f8c68481f302fa05dc2f443e3810a05dc0bc8113029235bc096805b03e5052621183e302ee05e408980850292178c0be83bb0bfe080c02b8cdd0aca00e45298a370cc21cf43a4878514a919860bb8179022602141018d870cb607fa2b2c17702f2044c0428d8307c605f4101805719ba08640a485e303da04b42fb8607122624ac2df86611b0e4db42b28059099a4bcc268466182fa0eec2ff873d0e921e144964565825a05dc0bc8113010a05242f183e302fa24ac2df89131b06080c02b8cdd043207b41e28d8726da196c3b2805926164c2430641cf85fa073a211c17702f2044c04281490bc6108c6368d8707c615943a3874518c118d639786408bd71cbc3214565884631b4042817702f2044c6c383e30292178c63187511911108e0bb8179022602146c181490bc61d9c33643e38292181c2ff942483bb1bd46b9414982ee05e4089808524e6197422581490cba08042fb860703ba35b4134928d09a5077630383c5089e197410094750bfe0ed40c9828112820774009822483bb0eec1e28243001a00046bb881507a1052632e820124e61ae4306412d825a05240ee83e302ee05e408980851b0615946c286cb084636022f1cd7b0bd6360a2b2c6a503b904b609685e3069a07741f1817702f2044c0428d830aca36143b186590cb635ec6b786630d66198431a46b5894210ea359c5f702fa05dc1dd8607078a2bec45f8a910b2a08fc01b87d500b212842688ae28cc70d340be8177078a0ed433181ef041a2bec45f8aa30b2a1f5402c827e8acb15940ee46a58f2605222f1c1dd02921e4c0968177158e16540be88b1029207741f18179022602146c186070bfe36143658d8125d219643a98d7b159a0d6c3308abf0876122425080370fa905260ee83e3010a05dc0bc81130fe61d943b08d850cb2196c0a48acf0d221a9454c414982ee05e408980851b060f8c0ee87f31b0a1b2c6c083bb0eca196c32c87610e7a04b40be83c5076a0d342f1859502922304359827f00b21f5401b8039047e2a4a359cd6f02ee0eec1e28aa5049e07bc6b68a93272e08ea0a4c5951b06361436586cf0d9a32ac0bb816d02f60dec2de86910d4a253c0a48a950df6550c55046a5878a0ed413f89a9078a0ed413d8d831b0a1b2c6c08d6f0776182c36485f702ee181c26586a508265424320801103a21bec6948d6b047635cc15e820b150d1a966bd8d831aee114ca0e45e39b0a35ec0bb8afd0d1e10fa0eec08502ee05e408985f7076a361c2f181dd0f361a6634c87490e862bf234cd3fb158d07760bb8179022602146c385e303ba1a645638a990e821a94567469982ee1d243a18a9d0d4a2bf20eec17702f2044c0428d870bc605f434c87490e8622ec57e81dd0d622b7a34cc17702f2044c0428d870bc605f456388b10e82077456786b11581178e0bb8179022602146c385ff07761e1457d875115990776122817d02ee123c0ee43e3810a05dc0bc811302fa0eec30385ff078a0f8c3c28d870bc61bb434c8afb159a22fc3a78b0314e21aac35a81dd15451a661e2860702ee17fc1dd83e30f0a02140bc81131b0e)) (q (ReplayFast.packedGroup 6 0x342c17f8d90839305ec0bc80871292047c0e486ff06021e8451f817713b60de40b6880d253a05ec0bc8087129207243b586fe839305ec0bc808712920214a8c86fb0df2288c53180b50e8904760bc817d010e22a408e808b0f6e21c43df8a3f02ee276c1bc817b1292027c0e486ff25c602e405d8147145e299c3c68719148d072608f8179010e28fc0bb89db06f205b419083cf075a0d240e443cf82f2027c04281770f3a32bc523864d07531c24306432182f605e4043894905f6072637d8a2282ab0f5c70b411f82f2021c0bb89db013e0724523811f02aa178451f8729069e0de4042865f0ee107260bc8177010e276c0be88a90bee0ed40e48a5b0642016c50b86bb19521b343cd4321810e05e40e48a5b0e52047c2cc8a6302ee027c2ce94090bc228fc1a7879f023a276c1bc817b129205f4454816d26de28bc38686ff06021e9c1d687b10fbe022c0ab8017003602ec5258a6707d628120e4c179010e1ca408f859914c605dc04f859d2812178451f834f0f3e04744ed837902f625240be88a902da01749b78a2f0e1a1bfc18087a70f6220840458089002e006c01b8a4b0f4a281421a83df09550556394817702f2021c51f809f010a17dc1da873d0e861f34523411f82f2021c51f8729069e1e7c08e817713b60de40bd894902fa22a404f816d023e1d0c523814d14b601742e4936f02aa28bc38686fe829b1cf42fb83b502ee05e404f8729010e28fc3a18a470d621e6a08fc179010e28fc1a7879f023a05dc4ed837902f6252404f80850cbe05b43ba886d10de4ccc17a830105f628bc37f8a230e1a291c2e587b30a7a180a08ec179010e28fc0bb89db06f205ec4a4817d1152027c042865f02da0f142f685e709c613a426f94090e82296c33f86710cf61ca41ac811d0eea21bc99982fd060227c437f863b10b5047604f85f702ee05e41da873d0e86291c355879a810f027c042865f02fa05dc08e954501ee22ec0a683a9023e0e74190837703921bfc2a183cf0e52551c2a5886910d621bc3e387b108ce038c31b80e10236137c982808688cf027c08e80f702ee05f445d9545029a0ea408f839d010a197c19083cf2a8e1ca42a5886d0f762b4c435884d06ee2a741ba8ab7002e006454194ef0c4618f49578740879f027c08e954501ee05341d4811f03921bfc2a1817702f20dec5238377153a0dd455b831f02fa22ec1a680850cbe17dc0b68607079e1d04274846715121a0456c803b0b3e179442887bf103a1ecc0448465093e016421a8adf0d7613422f2c17d02ee22ec27485f7078a0ed436a86610c4e1a3454184a98f36068438b929104f5119e2748039043a1fac3f387bf1096023436a80170032188ca778a82879f05dc0be88bb0bee05e430383c5076a19ec356867d15b2015c377879b007618449488ce6875305f40bb809f023a03dc45d808502f21e8c3cf874115f619ec33e8ad900ae00ec652414d82fa05dc04f811d01ee22ec04285f702f20ed41478289052e2a2454e87410ce619f40a6831b8d5a1d8c3cd414d82fa05dc04f811d01ee22ec14b8741010a05e41478a890cfe2b6401d867d0e5219cc1448a9d0ec21a64682932d0d4a183208fc177013e047407b834d2a8a05b40bc811f0bca14e429e854315de2ba437f870b0f5a291c999831b0df254ea08fc177013e047407b9545010a197c0bc811f05ea0c0417d8ab70dfe2ab43868a470df61ca4aa3953b0a96218c438878d0b861c4c577411f82fa05dc04f811d01ee22ec1a69545010a197c302816d02f2181c3d3933310160eb440d884d10de49a43e587bb15a605341e783a908ce204caa3859f023e166ca0480e315d219ec00b83d70e8210cc31187e488cf027c08e80f702ee2a0c569817d11760d34042865f0c0e0f142f084a90da21d0431e86ef08ce1ca43ba86990d561ab49838ade88cf05f40bb809f023a03dc45d9545010a197c0bc867d0cf62a2456c803925f6541c23344a980b205dc04f811d01ee02142fb81790c0e0ed434684a915be134c1f583ed15de170c52386fda5161e6a1d4c16d023a0d34405814d266621bc3d3884d0f6205f40bb809f01ee22ec042865f0bee05e41da88390112178401c803b15125024340867f0e521d043ba86610e7a1a64346879a829b05f40bb809f023a03dc45d834d010a197c0bc84e309d250243a0867b0cfe1ca454480392885047604f808502fa05dc0b681790c0e0f140bd8ac7133e245c08e83a90dfa1bfc3d085432a321f3c5238387029a31bc39586230dde192c42a8c6910b7545c306485582da027c0bb8ac702fa245c0bd899f0dfa1bfc3d08543075204740bc80852a321f3c5238387029a31bc2e5865f09be017441c828f174219f439485a10f664f1241cc7a710261ec40918088906316843bb472b8f42197c433872b18e6218433e9333051e2e8237ec09f127e0ea408e817d122e05ec4cf8177158e021432f816d02f254643e78a470f3a1bf46378297029a4ccc2f2853d10de31ac3bb86f918e51bf639f8084875304740be891702f6267c0bb8ac7013e021432f816d02f20ea417a830105f61b4c37f8c150e1a291c2e586fb0dfa1ca463585a10a7a02843bb887310da00e401d87b317425024274867f18dd047604f808507420e8c1ab812106a604741ad8ba1182a31cc33e8c6f106205f448b84e902f6) (q (ReplayFast.packedGroup 6 0x7260bb81790b2616444f089d30cea0b1c2fb83b50f361c5c945412d82f205f40bb8897078a0ed40a686d1138a1a340d081ff04f5047e0bb8179013e0474523808300fe020407d817b01fa24dc180854302fa225c3d080850cbe18142fb816d0c0e0ed408f8853025a2a241a5828f0316179c2c985910b1e27844e989d70cf627743f286d10c46189434689d10f360f5c945861d0851062e437865f02ee05b40bc85ef0eea021c4f0412d82f205f40bb889702da04b42f784e309d2274c33f89dc825b05dc0bc818a823f020c04f807f010203ec0bb817b02f203f449b830102fa225c3d0808502da04b4544811f0317164c2c889e10d02274a08fc09f02f205dc03f808101fa05b404187a101f605f444b817b126e0c040968a890a86021432f83c1078a047c4f08087107a213433b867d13ba0a5c396814d1026188c4e283491396062c0d1c60d0c3e078a096c34b051e4cca08fc083013e01fc04080fb02ee05ec0bc80fd126e0c042a1817d112e1e84042865f02da0d3c3ba933310da0a5c14787b313ba2a24271867f13a50476041809f00fe020407d817702f605e407e89370602150c0be88970f42021432f816d0e9e16f41bd811d13c2164c1a7877510da21bc3d9933309c613a414789d313ba19fc544411d81020dec03f85bd0e9e020c04f80fb02ee05ec0bc80fd126e0c040be88970f4202140b6811d0b22274c33d868113ba2a2414b834b25410476042809f00fe020407d80fd010e0dec2de874f010605dc0bd8179126e150c3d0816d2575021e0bc817d02ee225c27184e913a619ec4ee408181061e8403f809f010a197c0be817702da05e43b485430602546404080f90b2a22c43e78a470b7a021c00d84e7023e04743d983a3051e21b43bb8a890cfa50aa043c07f02ee05e404f80852a32020407c87cf148e16f40be88b10b2a020c3b485430f4205b404384e30f15021e03f809f010203e40bb8abd02f20214a8c87cf148e16f42ca80830ed20c042a187a10cbe181430383c5157e021c09683c9023a19c433d942b10ce188c214927d0ddd04760bb817d116205b4564954909d20472096c17702f2027c042951900fe020407c87cf148e05f4458859501061da4180854307820eec1e283b501c62b0c1eb8e170ada54e470386750d0204b4544803919dd038e05080e30a2a055641287c4810f05dc55f8abd02fa22c42a187a10c0a181c00b801914f60f44043876b0866215c1eb88251586028428a4081810a546404f807f0ed205f40bc88a10102006c51a81a30b22163c2af8a3707a2055451d41a380fe027c0bb8179139e05f44508769010a54643e78a47070e16fc04183010a861e840b681a30ed6217c43087b32666138c2748a37148219fc33d8358834705e40be88a1013e01fc3b48081003628d400c89e7010a0a5c1478289148227e4505863d0ce6068a040c17702f2027c04295190f9e291c03f89cf0b7e05f445080830ed20c042a187a10cbe05b41498319148202041d1828f13f219fc33e8a370fe650aa040c17902da1da40be88a102ee273c2df831914820e1c04084e303921d2451b4319852e13a40404293813e0214a8c807f0abe156c71f41a387820f1400b81e903461832040c0810bde1f0404541c982fa05e4450865f02da179c2718a370cfe19ec1ac942b266621bc3ba414d8c4e4aba043c17702fa22c40b686230c7a021a08fc01b09ce047631b85ee810f1cb45644083823a01fc04f808701f205dc07d8acb0b2a021432f81790c0e0f14a8c87cf0106291ca1585bd2a720d6c3bb886310e2047c1cf95490f1e18ec34686ee823f021c04f807f01f603e40bb8acb010650ac1ad8595010a197c3bb886310e205e4a8c87cf148e54e42de811f073a1e3208fc087013e01fc07d80f902ee2b2c041942b06b61654042865f0eee21bc0bc95190f9e291c3ce811d02da4ccc08f83810da5047e3ce817702da0f141da9333070a2a640d0871107c64f6413d411d80fe027c04380f902ee03ec565817b12a205f44588595010a197c0bc8a7b003254643e78083148e50aca9c835b0eee335443487c7085e5174561408780fe027c3a9817702f2290c07e89de80ff027c042817d02f2021c51f88a9023a0a5c3a0807f0e7e1bfa03fc085010e047404f8179147e05f445482970e8201fc1478a030ce60e9c0bb89db02f625242a1811f01c202e405d8a2f14ce1c6c306411f810e04743ea872902f205f4454828f1406021404f8a3f052e1d0433f8a530b3a138c1d183ab02ee276c32f816d0f8a1f1c967883b0eea17240a68a5a8103050c0a592dd01c101fe0bc817d11520a4c4f88289142e0a3c501817b12920f0430383c5002e006c040807f149618f40f581e90dde08d413b8cd6823b05dc0bc808713b605ec4a4817d115228fc04f808507820f1408f811d028607241d0834b0692280c51186770df61bfc2a1831901c2005c00c801b13e220545254319810a05e4043811d00b205dc4ed817d1152016c50b805d14b60c8451f809f148e0c640a5837927d61f0a190c5f7078a0ed435d93090df907260e4831982f2021c0bb809f147e0c64042411d82f2021c51f809f02ee021408e83198e7a1f3c3a68a46823b047c0bc8087147e027c0bd894902fa22a4042811d002e00644f881c906960c641a48a03030a288c33b87ab0316) (ReplayFast.packedGroup 6 0x4a86247844f2a4d4a7637b90c2a5371bdc906527d84065062267c531099d1c660dd93da85c30b8438c526b864617f2439c1b3040621ca933c25700d149961fb92d8a49b09141689494a2ab0c8c0fb50ab88aa3e02842c20b03e53eb610593729f573d4c7d1c20914dd20ae20592c480c7080c01c81fd048a018a3ecc7d91055131626284b7078d3e6629684c507e93cd624792a49d2f071451d4409881214341e94e498b020522722d32d1e4d389e12693e69b37080c99b4d778a5a130c1fa4d698b02112a395c25d0e55358608c80b49aab1bdc88c4d4f8dee470a68ac6f723911cae133872a99df0a641d7828099ab1bcc8e64caf89421a6a654c20b26e1329e3bb857b0aea1e3a652c4c704ee4cec019894f929e01ca019c4c704ee4cec039803307e1322619192428eef11343bb844a98e7149c20e83f298e312f44a094b898df0b6492d4c69889a11042244c63a89a01da630c72318b70e542ed44418882515ca4380809867106c59fc52707e52ce610b92f695fb07040cd4afb88b6198257cc45326192bde3c993ae95df127442a4ae983760612570c49d087d100636583e5254a1a5c20093ec95bf0cdc1004ad9893a4c12569c6f723ed2b3e19281f6959b05c40b980a69597082c55b4827904e144a564c6f724412b1e3c98624958b1bdc89a4ac387865062560c20d008d2afe1048188957b082455bc189155f0ac40fa4aad8dea42a2553c5dd02cd2a862479312953f085c0c44a9d88c2085c0234a99837654c254ac24506612a4e1769338952311841ea4a8987fa216a543d08509823e62541c36b03fd29ee23083d094e70a949554a71a15613047d14a6fa5ea54c2533c461261929568aa82171e69292ea4c8ebe948f113c9c24a45848a123c9824a43894e095c9824a4184a607da51ec581089928ee15e8186946b1bd491d4a2f889e4c32513c20b03e9289615e8188943b445450bc6f52285282e8dc8a098dea4812502d1d90dea48d24f3c20b25ea06124efc20b26c5277625383e893b7091409649d18e4e18c24e7c1850cee4f9a4e5c2bd26c9271616c93dc92a30b44063494f854e22ea4a4c20b127f0c8c0fa492d85c606c2475c3e90a020f52473c6f71d81235e1fe8e969183154c39148bd84d204b245dc1ad03620c140f548b1a22e070487748a98dee3f62439c1ff035e0c4c16882b490df3f74436c6f5200121a637986f71fc9219e37b8fb890c31bdc888485f87fe1f3242ec3ff10b7142c1e94857880e0f9242ac569087d214e2f885fb099521461ff8ed8909f0ffc1f2484b8376071475248398a160b1a40ec407038a4b1240ac39702cd1fce2b485068fdb142c28347eb87fa061498687e58cca18ba3eac3fd261a113c22487cf891e0f923e6c52107cd1f2e29086a48f8b09ac0d847c18a8a14723ddc5f10bf214ca3d6c22103fd1eae30285328f4f0fdc24794568f1f180c1e384af08911e2e229934c8eef12e4301477586ca08ea37fc3fd0dfd1dc60ea83468ed70d941ae94748ed3114c330475387321c7a3a4c389068d180e23686028e8b0cf4943838b29291d0e2fd94e929b91d061709497035d1cb61c581b08e570d1c17187188e531e4c3ae471983ae06ba38bcfad1f66126c7d5429d872e05aa04cc29d01311c561cc879a8dff0ffc73046fd8976113496484488da7093c9f346d18652490a366c24f1fa11ac620d852907e51ab614c82808d57168c2d5844a8d4b0ff41f344b1896211b4224469981ae009a33bc203296519ce93881c929825142338c41f07e519862b4843c8c6f3f6c2298fe08c6b113c1ea462787fe0f4a0e4c2290391189612286c68c0711dc1e345ef8b0e01fa2f6d487089917ae22785e787ee0f422f2c22104c207f22f0c79d2535038e29e80e28b6b1e8c396459d82ea1f920eec17503b9073e0ba81ce8b2705bca10458d8b3e2ce204fc2f3013d162e0ba94f08abf003468a455b8c3253822a5c349288914562079480895751f4a4a44a986b621ca149c60f0525062e14b818a88cf11c4a86442f84ce51b21e7c51928910eaea3f9494874f1e7c42743a38c2218d21d0c6110bd50e7e2d08a2683cf193ca9241e583ce0efc0f2439d8ca6366a1cdc64b28690e1ea3d94a286ef0a64a1e436f8c224d6a1acc65b29050cc610681f2864309aca44431f8b42152a18dc65d089502161c7808481970e4c06542418c260902188c62107e503be18880ee8633197410043018b6a0dba163c40b07a50a4e36b8642843b0b2c0c841c98cb60cc20c5c4e901124be4330414d8b1a17c42c5412d8c3e4f3a08fc29904f104761df83b9059d027e1c28539017a021e0ca80e105be1fe43e140858eb2020e2e8879a810318741fa407f82ee05e404f811d148e01fc04080fd01f6021404380830b72276438a928b0f9d021e39e87ce810705dc0bc809f023a291c041807f010203ec0bd80fd126e150c0be88970f42021432f85f702da0ed408f839b06ea0ddc4e689c90392021c4f0877510da1ecc27184e913a62774338831a810f021404187a1013e01fc04080fb01fa05dc0bd8179126e150c08f839b023a291c1ba89cd06ee27240e4818b0fda0c7c1cf817d112e197c2fb816d078a0ed4043883d109a04b44e9821d151219f44ee81dd029a1a3425489c4843b00f410e412d810e197c0bb81790cf619d4340812d13b9))))) (q (q (q (ReplayFast.packedGroup 6 0x1854a7e83d0abe70eec1e282432be64f6430894a91b5157cea5495151b9257c61019372a5c3014c1e486070bfe19e411283bb078a090c340844f1972080c0c492e107a957be12292d6abdb05f40bb817b07a24dcc0c28d0d1aa6007400f8143110157ae156819eabd3332c37b8cbeabcf53fc70f53e38cf20f2430385ff27c6120aaf2c3bb076a0d026c5c1c50382362aaf1c5f70c0e184c30784d2abc301fcaefc1110679577668e92f719f551366738ce919b6337419194348cf30eec1e28053047e1a0433c85ff0c0e0f242428239031e003c1e4944cabb7007c44955d9867a01faaebc07f2bab0eec1da833ea9fb53f466783ff1c45574e2ac831300fd574630b86c0ab9f4d7c9dd8d2486870e3c1a155cd87ee191aae5d5c703620e5c1a355c98a9a10aaae3c1af053606c2ae2c1d304c606b26d5c2a701351fc637783e32555096e12d87f110f249b2256c3e1095933fe305868299bf337c6d5820919fd337e105820d19bd570e1808706ab8315a40804ddd85de187c0d64dd186d607ea3a4cddd0dee3742181c3030e9156fe30f935584c64d52adec7790c9a54643af85d10b46161213ac27529a509be15b80a884c309bc130548d8cae186ca4686bea9d753ac26955bb89de1abc9e155b98cba07f2adbc6172a552a0e541810e954f01bc5538072ab630d24ad855b58486194410055b389fa1bba2efc5df0f351ffe3ff887cab630be499a55af8372546c01355ad87220a7c1a3437783a206441bb93968153036405447298ca61ca22a2c5a30a8a17341e355ab88aa10f2ad4c4f90d050c2618183090e05569e8a695a58dee4542ad1c12f02214e6620b93990c81568637b914ca29f464c12b914eab3f09341299174ab3b15aca1a477785321ddaacdc21715d156661268257230919de0dc93730cee066aacbc20926c556562ee84d2ab2712f451e5591aa3a16cc246476b8c221daa395c61f0e5517862e185e0994b1864652542589da5092071c59b01c516d60ba85b483bb1e8c0ee459d8f4616722c9c79d0b2500ce30c80328abf188c2af44a98f3e12a2aa4c61f2a91469632c91a4a8d7187c4964c738c3a31ca3e2c61b0f8930ce3098c3288cf193c23346b18c261ac2258c655096119c63098670a7e718749f94387a8d60e1a3b6c79f0ed90526154830b03c104ee23c813b02911e3e18981168eef045c1cb82808afb1e3c2be8776ab1f01a42ac958d8626562e0a08116ab13156408b478f8eee15dc3c7558784d6186c0d6426184c20d1a378c2a90de1561601488baab07193494652e5a8d64b92ac0c245275d55fe1af833caafb1de43ae557b805201caabcc40b2aef0714a535575807a0092ab5c61f04d251ac496956aaae7107c32353a389f24e8a3b8c6152a5a51acaa481d90ee155c630a8316aadf18540ed81aeaaaf196c30a9556aadb1844120841f0ed555aea9682692a9251e2ab4c72f28a150de25e9436aacf12f41fa5369837a4da2ab2d4b327814a563bc9294aac71b5c3205561856e53a2aaec65b0ef25572aafd53723c555761168688a9d31964a74555b844e55663bc8684a7830f949e0819aaaaf51ac13482ff2a5a07f419b81d928dd35a632c8d68947b196451e55558f2e1d7aaa9c2b724ad554630f9290aa9f1de4344554d8dee471aaa5c5450e4555261748273036155161d1864709ea5512aa3c3a30c8e551615486ecaa871cbc380554185a254fe0d981a8aa7b17ec377553b8c9e195437655398caa49d2a9bc49b10a9549624d931caa2b184463a550f8ef21a0aa60c651298108ae328822b065e07faa86c20924b9541e2508854a9e706cca8754f1a9e2193432791d6a9e347a432c91d2a9df168c28e547f8c9e51fa62dc72f18b5515630581fd04be5152a76c6d70c8953a63bc944ca78306cc9e054e1845a4cb40a484790eaa1a22a26c7070e061aaca2652e18a124b82a60c22d08f21a1aa59c6c90d35329665286d70ab5525e3bc8706a927161403f54898dea489aa43c6f51c7d520e37a9238a9031bd476f4d778c3a35daa3fc4af09720f1c23a8577089551f610481f498b7187462d547b905a14922fec3250bf951b62d7851c8bdf0ed42ff83bb068217baa2ec4750aee0c6aa26c54f0a3951269f4917ea88b09149f349cf8376273aa21c24f2109510639793cf0e0616b428e543d8a6242a2a1cc143018d50de1f885ed07e950d60a1810498c3318438e542d856e06223b5c72f0746191c154938282731dac09c86ab016950ae3799164a84b17ec2fa84f30b0e111aa10d29122c9507637991d6a8171bdc8ad540984d6195c25554038dee5006379911ca7fb1bdc9fdc6f323d54fb693681570f6b1ed443e53eb8dee4fa63799186a79f1cbc38245ed928212f42f694e2a78b4a448be53af8cb608029d4c6f722354dee37b9112a6f31bcc8a5536fa5223ac2964c6f525914db629892e2a6b746b437a917ea6af191c1d084170dd94c4e1a3826d066a07ea984c603078e4c1e2bb8446a5fb0cbc11481faa5f31cbc38e52f5898e090262dc7230e3a316c1fa52f18b6212322adc4c704ee156ca5152e584d212aa653c659194d1bf632a86fca34b196c32991a4a5c7114c9bd52e1856e1c1a96eca3523b94b6612792d785b2067a964d291244d4aee22992b58c3a4d32959c61d25214abe37b9040a5531304138944100e5) (ReplayFast.packedGroup 6 0x35cc6f785f70c0e4b2c6f68ad71a22133424e80f900f632fc0018a9681f305f40bb8179114a22dc07c893295af01042fb817d02ee181c4d4806f04e2132a54bcdb31c6235cc03f83131a6e497c2b48df2925324a46c58dc8941f2c7c5ad8061150924a60dc81c11b510106020807f02ee05e41dd83b52bbd060e0dc818291cb05f40bb8a96914f229c472803f125127ee0be817702f2343498587d116ea00e450747d180b6017c56b46cf8ab210f421f848f1a1901066d980410eaa1b3c6f5801300821d546d986cf1bd6374c6ca800d1a2633a4189947c8eb7113c22d89fa8eab160470146cf9b66010433cc5ff0c0e19e41e48485023e33a46e9817702f2043cb0583130eaa1d6c98786891bf119e62ac817d02ee05e41dd83b5021e0cfc2c0811f1bde4a1402b40418ab236cc6f98041001a37ac36780090a3e1fb469b442b8c0a181c1ef842a808336cc6e98ce9008237ac9658ded0cf232fc1ff83e70a3e1b3a33ccdb31bda05f40bb817b019e147c00283e71b2a0fdc1048678808336cc6748d730bee17fc2c394931ba62e643e88ded1282001c6888cbf00f6010408d80111a6d2e6632c8203041a37e4238954e8fa336cc3e880131b291f466d98ce9292619641dd83b5067a0f140bf823900220f7c6d98d730c0a05f40bc860702f634dc08d889b1272001c65f801b00321f444f292ad086127ee94a8df88fa305dc0bc8b99151603dc4fd442b88561f42a0fc2bd24ad345e68b8dc30bee05f40bb8607078a0ed4712828109a6095c54b524f823e015a718c17702f204423adc3bb076a1d6c19f4e0f8372061a6ebcdd70bdd380e2f7817702f20eec1da833f021d375e30692910cb2524a2f7c5f70bdd36ce37b817702f6033406782d105da147c298871b1b8e36cc70f4dbf8022351a6d9c6f70dea38fc9488ddf07d24dac24789a91a39344e2fb817702f217fc03f810f0b09190630b871f0d3e1902686c17d02ee34346898db3007e22bc03088d49b6705f40bb8179113a018444b4d1382ee05e401e805d0076271a686c8e100763432470c17d02f2238401f88a499cb49fcb05411f823e187cb004cc19c6a38dca5b8e3a92a705dc0bd8c3b131a254c05f89a49877330461d80bb1561330605e80b915a1311e2fb8607099a05dc2f4945f188e02e456e48f791ee53f47014bed8c364f7a47bd4fd1c1e101c66045e98bd2386c6898e248bd312742538e30834f02ec1f4411f823e069c0be817702f20eec1da8071091e4f94af041a7823e05f40bb85e9249e376a08fc11f1a322fb46e2824d249d047e0d39603076a047c2fb8607099a2fb4b07820311ee12749b18dc291ef23dc21d8d0d0406002c01d936319c934360bb81791422016c4ea48f782fa23dc126843b0016339422a80131b7d2fb6b0185f70c0e13341da811f1a1a069c6ed8dd91a1e2fb4005817d02ee0eec1e2823f19ce36cc98584550026375a6d9c64b1b652fb65f6849d02ee05e41dd83c500b62754005823f19ce192c01d8db315ad2fb624e800b02fa23dc0bc8a1107760f1411f8ce70c9600ec5f68db38cfe5742686d603034e17dc1e0817d0776181c1e283b5099609ec4d4941f046a34346ed8de71b66343c6738d1304ae23dc03d8005197934360d3941f046a17dc3039603099626a41e283b504f6080c0be81792c22573c6868e251b9a3494681849d049a584a686d5cf078a0ed413d817d02f2344cafa8d0d19ae093cb09ca11007623daafad5f503e5507e1e281a70776507aae7d5cf1a2e1ad471256119b8a4d8c68c4bdd8c324f7a54bcbdd11e2017454b560f9a3a1bdc688560d82fa05dc2638070ac0358341dd83c5047e524c2fb817702f217fcb008110ac1b002c0d3560b8bee17fc2c195d6a9270ed42fb83bb0bfe524ab04cd0f1a1a34446448d08ac0f193443256038bee0eec2ff83b52c060cfcb02c58300fd580e30e81a707760f14306864d283d540ea818e28abff1564a4255f587820eec1e283b52be9069e1dd83c5047200340d355f584a6095c6d94e07828633ae0bb8ceb1565344e24d84a11a2d069e1e283bb0472000470395ff040608ec68980092bea1adc01b85f70bfe069c3099601a516160a0d3c6050bee05f40bb86070856132c062807107fe069c68b93711c4957fe1e283bb0476575cafec64d25d1381e1e283bb047200240008d13006e080c302860708660314703840b2beb32e465a8189057a32fa703c2031b5206246a482bd1bed378e6f1840b1979344e1e283bb0476080c6eb817702f2344c32695f52bf5344e6eb8d1326b201fa689ce070ab2344aafad359021d344e0be81772bea380c5708d13262a01c2afdc5f70bfe1624aeb55f59bae05f40bb83c5076a4a343068dbf0c324d8c13d806f1a25014e0298238abbb17dc0bb81790bfe0444087833b0b05524e19e9492a7c70f041dd83c5076a5772998c3bb078a4cc29a1c17d02ee05ec0a183d103120af40c28cb5003e007444052e182fa05ec1e883f70cf34d0c01a42258cf24f8c32e860d2bea4b841e486070bfe19e411283c1078a184430e81e3133957d61e486070bfe19e411295f525c157e66748d37249235caafbc17d02ee51a42fb860727b24a3430d84d2abeb0eec1e28001048657ce30f93d8a5c319e49f1865d0792181c2ff8225089e0eec1e2805304864b84af993d9251a)) (q (ReplayFast.packedGroup 6 0xc6410c845508c235ec71795dd023e4a5210cc0db063205f40bb821907da047c4578d6f1af610ec94a848f1b062a5403a48af87da05dc0bc88af0dee19e408848af9352123c21d8e2889bf137c457450d82f205ec28689428e37351c37b8d368433036c18c821912aa34a438d8d43023e28a469949558632036c10c8955023e4a5408f89791bb638bc10681f32722016c4574979823e25e46f28a29887610f4247855913f601fc4e9c245133b0c4c0fb4979823e0f141da934925a20f44247849d07ee27ec70f945704f1255618c80db07820eec1e283b50e3622de4ce8d728e3705dc0bc9460843305dc0bc8d0928c2346408f82191a1d14360be817b12f200e44474219887a4a542ac8d2300fe08349ac40db863227a40bb817902f622dc06d83ed0432255422a850d151e341c08d89d3128602ec05c929114a21c6c5144a8f88aa27a40bb81790286137c4e988af0236089c6a587691a8d25564f48d431a32046c07fc14301fe574c6c2450d8a1a342c6838d192496046c6918047116b080c94a450d93d205dc0bc814309be274c97b811b196a4b8469542198632036c10c88b689bf05f40bb817909be274c01c88b489bf05f40bb8179007e00f444b4219aa060fb401b84550432080c00783ed13d203d42fb85ff0b0a01fc18984df0dee15a4a1a8d1089bf36949f192e11995086622a817902f64a5400783d507a2142405a82b7043236b43b48da484330fdc4f4817d02ee05ec0c48187042e06cc6918035028633444aa801b1169036e45b831902ee05e408f929501b6003c10c8ddb1bca364422a8217151e10f210cc00f02ee05e410c84552b5615a454782091b4908660bc817b1c5e36845489513157d036e08f817901b608646a18e2f0236118410689fc843303d41dd83b52b5605162ac95d881b7047c4f4817702da05e40bd8cad1bb634cc6f2845502362a444fe89d30086250c286850f08760a3c10c8147028a137c06d48b782fa05e445b8cbf023e36cc02b8cf503ee09140be817900ae0c640bb8d2d19ae01d424794171b734a546804d2d9a5a27a265fc8b713d20c641f68cbf001636e265fc31907da22dc4f48cbf1b7333d466b8d2da86a15a467b4cbf863232fcaa88318997f00240be817900ae08b4000820307da27a41e0817707760f141da817b1b92050c6dc8cbf1b4232e4696845301b2255265fc9e91b8a331c65f84532685371602093732bda114c6e24dc9808234646858d231966114caf64db999a236b49b98dca916f0c4c45b807e8acb32dc2b294a9269a184c6c04db382fa05e49278ce69b53159c21e4a8d8ada50d24e3c17d02ee07dc122843f091e01d2457c17d02ee05e454689c7007622ba6cac06103ed249e0be8179124e2ec401c8a4c9b1705e40bd8939007625e26c3c6130d6e4baa6c2c1430201359e6b7824f1b090c66701831901ea35960f68d63a8c6355ea438df29a4f1bd437b8e3e8b1317dc2ff96048633355c1da83bb0682380c2fb85ff00fe162418c82452a4e123c4f4817d02ee05ec6938d73260a3444a3489411b7237b41f2819b07ee0ffc0d98035197d35764a08d109a4f0ed41dd83411c0617dc2ff807f0b120c6412286f513d2549c247817d02ee361c9828d2728d24b5c6e74d579c2e1bcc7054d538c9e1a226a8c26b296134ee10481f29a5f0b3428d80b49a1b184c63a4cdb8d962ee25ccc61925211d560bb81790eaa044258fc32303e12b5e310929093d301044f48d56933b1bdc6bf47ab87820f1496a43ed878205f40bb83c502f651a43d589a9297e4a444ce83ed1a7526760be81770f560f14a5f9469078234bc4ce4a978dee382a4f4c6f71ab9269e19d858100fd225632d92e68f57196c3d592e702fa05dc3d5806f048a01c4247960d28d222546e68dc9254a372c4a9c61d27b122560be817728d257a43d589412c1a01bc038848f112a24a4467c2450335225630383c50dde091432d889512a6233c6e68dc9254a372a4a9c00b0c0e17fc113868700261212467c24515fa067c16c8df6912b01041e083bb078a0ed46a98afd1ac51eaeaf4817d02ee51a432d8041078205e41dd8607078a0ed4af38a970f56354ca5f81e91ac649fc20381c11ace1bbc46389e916921b2c6b288951aa2002c1138cdb00722c2244ac3c5076a0f0402083bb0f5652fc6b1817d0cb605dca3489cf1aa51eaea5f95e92bce254c0be817728d20f041e281e9112a05f40bd87ab134e1484467801b12dd225602086050bee007400f853302fa05dc0bd888100820f041da8895017e0bbc44549538cb62a5c56b89530f5701042fb87aa95af05f40bb946900820f041da82ee952f181430392e908611fb637b8e1e884700dc3028607001a108a07cc79d102501066d992cb1bda1fb465f804101f2197456b8db30fda32fc02080f90cba05dc0bd8b1f0a3e034416882ed1b724c9454b4b1f9b664b2c1f38dec95af101c54bd2e91bed1fb60bb817b019a0bb40bd81771b660334168804101f219743f681fd048a067c6dc47ed9b661fb40028d948fdb36cc3f680071bd51fb607c80411b6605fc54b831b02f605dc067851f0ab236cc0018d370fda37ca54bc225266237aa07ccdb301f24b2c6f68ce90002003465f842b1bd503e66d9804101f257746b940f981f222de2fb85ff01ea1612312c7930c2e189207ccdb31c62) (q (ReplayFast.packedGroup 6 0x83e37b8def19d21d6c21e41c388260f7206dc0db09a1068e2fb85ff0b0601fc06e83bb076a577419f416d928e28b20a7c16d029e27a20ccc929199e32e40dd8cba82db27a40bb817b281d053e0a780bf017a36d20a7c9e902ee05ec4b780b91501050e10b934081ff11c4327868281bb01041e083b502860bbc4f486050bee181c1e285ef01ba49fc13d80ff07be14cc0cc814f09a605b470384a71c761bdc6fd40ff81ba03fc0a181a3128237b46ec8e251b8632246bc41a38286068c30e8dd6834701041e083b505de27a46f681c31a2d05b61e283b504f601041e082ef13d234246b68d731ace0b6447240dd81fe17bc32c8063001a0ed40a185f70776181c1e28c7524ee0fb4974861d09a61124140943f089e07f4121820301ba57e437b8cc081ff01041e083b502860bbc30285f70bde524c1f6929124ee187429980ff2c1d053eb048d248287187c6eb40ff8bd217dc30384d113d205ec6758c47017e02ec4c840dd80c605e40bd8d2e81b7185c93b860d0caa3392062c1ed01ea05dc0bc81110b02358a031c063044a03142c0822500c603d46b28754818b38c4031c2250346037432792e7029e089406280dd08f2068c4a0806319fa348407f811b1a92000c4f4814f044a068c4a080631a42031406e847919fa050c302817d02ee181c0bd8433199e01ec459888100ca007c24788ad28ae1eaa031c9e9029e036c062844f2952089406e864f08f2068c4a0817902f605b46588cb307aa050c07f8509023632d400780b519720adc0c48abf00c632f20b6c42307ee27a40a781a302fa05ec01a800503661eaca2b8311091e147c0b69305249a50e20b6c0c5044a037432784790346250466b8d0b2a6257dc687415199d21bdc67b414f81b6089406280dd08f233744f481a312823424655844f02fa05dc0b6817902f610ac65b85e3006a06cc00280031ad634a41e883d5030e4b8429d850f06a20afc0519535041e24dc43f8151029e139c409442b8346036c062844f29523604309822529ca037606280db089e181c2ff848d00120f5406e8d290a1635f206ec0db044a17fc30380c5091a00240d18941089e0f441fb83d513d210aca5480dd1a92341c309814307e2120c247801b00c903764f480d90906050c06e448387ee27a40be817702f6030c440851f003a0fcc1888db50c261eaa06ec22512820372215c0c5089e036c30385ff091a002400085648347031406d844f0c0e17fc0d1848d006e00240008483085615961ea8cb50a16332a241c0db018a113c69f83d50a16387a18cc0d9014d068e0d180c50906036c22780050cf1068e11284830c9e0f041e28d9f063215940d143198e7e178c24180db044a031423c8cf1089e05f40bd8035198a54c4a548dd90632388a39fc5e30906036c062844f02fa05ec0d980350cf33314a5485651c45178e06d85eb0189120e112855f09051596112855f8c9e4ba2241c0c501b6113c98683d101b6031422794fd07aa38d428580031a91108e06d8aa901890c66a8a8225844a17fc30380c5090a120c211817702f2043c189817d01b6157c01b844f0bee0c646638ddb085652a41e881f71c3638b41fb82450ac90c6611283190ab24a14062456580de361a211d5dd044b157c06280db0bfe181c2428483044a19442b2860d07da4f5c1e283b50c3a108ca7e86b70c2a0a022b2c5ff0c0e03142428225090657949964225abf6159428486070bfe0314241864d01b608943bc87010e7e1a122b2c0db0c6a03122afc5ff0c0e031400084848633031430285f702ee181c2ff80b30909086601f8884828b05f40bc817b0a1a24e401e887e81ff03fc4f440c5818a036e54b8dea818b0c644f483bb078a0ed406d8d69018a00dc0a282190abe050c26f8239067a01fc2ac8d850236003c38d455f8632036c6b483b507760f041e288b68433051418c80db0cb205f40bb83c5076a05ec224848f043234744a094d51c3e0f941fb83ff07fa332c71a8035280e01ba10cc0db0dee35744f486f7043214846f6421981b60c6432c8449091e0fa4a7f41458632036c6b4831b2a4e0fb42ac848f2c1e27a40a283b507760f041e28d7f03da518a062c31901b635a44f480c519ba086418d952707da1564247814519ad08664f483c107760f141da821919ae25044d48cf1091e4c7467d42199ad20104a2385592899031606d83190cb205f40bc80570012080c00084490432157c2b286050c0e10cc0628de329fa12ec9b88d4d1c86334c41c8e3a8acb016418c856501b5157e1e283190cb2112400083b50abe06644a094d504f6108cab888f68abf157c6908565abc60c5a10cc3ed0cb217dc3038865084623dc9db84d2828b50d498283132b01036e0be817901b6051410c8cdd1af6015c08f822d0002178c2b24219abba08640a28319078205f40bc83bb078a0ed408f805719ea336467d93491b7108660a295dd023e36cc0be817900ae0c641e0817707760f141da810f0626003c94a8ce1144e34020a2c1452bba036c18c814507da34246bd8455043219e410192f7196e003c9708d6a8cf327a418c83ed1a12115426f850d01764afc9598d78828b036c1dd83b5115e19e46bd8145087919e610c89e9023e137c457850d017205dc0bc817b07aa142405a82b71a26044491f8678915f047c18c845508c24a54717421981b6) (ReplayFast.packedGroup 6 0x196437e4107820e059216fc2f3032a0b7a4d4c4e713511ef60b9859b01421ef259ac4e709ca237c1558bb8952f1d3c94c4a958b96018434a93ec903f137440f4a8f86fe17240ab454180360bd42a080e0950718042a4831109a52a061a08345071607f22f4cf150bd23c8253cd32107b9298e2a3814483470e240d14a518de61bdc8674a4faa66503411e483186b620c2514c1710b424f4c18f49ff855218f4a5249fb8a760f2c42149e9aa721e6a4e3c739028926a602d8289011516562ca89a9149e163c52949a98b22165c53145958b36167c2ca8c84860f03cc0a283070baa03524d3c5c925b525e61c6816a92ab13dc061494d929a25544b780bf12cd255605c80bb16692536540894d017a29e2256c5c10959143e3d1933c824f171405f812689d313a4287494792aa251c8cd82171e8525568978f2b041a440a4a3c20b04123dc24a1c0a309ce0bec9fa4941830224e640589298fce087a493cfc72b3e454247bc35d0716047a472c6d72791238632e858106761d8a46bc4f11b55230630794ec916f3a34459c6f71d290fd629683f4916322c40dc81c522bd22be80e81c12041229e75c83fd1d7521fe0dd8ea107fa3a8a41dc1bb1cd1209e74888d71d1d20363f68eb91d760ff476047eda93e1f5e203840b23691ed61a6835706a62dfa3d5c1810fa51d6e5af859716a11d5618e85cb06460c940a987b50f1912d625a814483170934127818a8e7f4a6c8e1472ba046083477d471ba5de04a237ec57508951b3e37b90368d530d7c19e83b3047119e61048f3c8ce71bdc7aa46258dee4582303c6f71d51181687b86038dee43ba2ffc6f7235917de8de845523a517be2f48f5b06463c822f4c329064a3c5a196c6f7230504ae095832d041a08248a445e38dee3e022d3c3ad0fae04a22c4c5b909fe14d4413883a8afb1bdc7a84565a20e151637b90fe8a2f1bdc79f45158dee3d5a287c297011514360ac80ce898b0bb429884c489bf0cbc54144c58c3a0c440d780311182532c31f872281cb039406741d383a6075c08f44aba1ce0c9486342618cb250da020c04104c1122602095ac890701042a2430380820c0a220c04129d510ae02095ca884701042be43ed808250221e3c04128fd0f1602093088783010498943bb808211021dac04118d10eae020872a868f010426242ef8082329a15fc0410c0509e6020867284db010437e42258082145a10cc04129cd083e020826c834f0104a3c41a3808251ba0ccc0410a2905f602094b882f701041d54179808212aa0bbc0412605054602092b6829f0104961414580820f1a08fc041068d0376234844881b7010423883dd0826104420784670dfa079c1e385a70d061a2415294a4818b1e741c0880c8187013c28c407f82c24efa031c1592636033c18380f28083018c006807f0082036c22780dd02ee05e437b8def018a10f203fc04101b6113c061831300fe156421e8e288187010422780c301b617fc3038489023e05143268e291bbe4eec21d81f71c76123c312414581b6582a08fc0dd023e01fc2c4855907da38a468e849d0871036e06e80db062601fc2c081a281b7018c020847101ba054406d8145134e355a06dc1510186018c020847113d2037406d814f147a123c98e414f8de637a49878e4681b703744d380da828b38dc9878dde818703740bb8179018603162ac81108083031402040db8dee37fa062c0db0189047e19d8d5681b7037421a95dc818b03740d18d692a050106062960f02f627a40208cf119ee148406d92bf19e9036e06e8d691ab101060bd80c5008218142fb83bb078a047c06d85330ab2051411c801300c5051606189e909be051402e81a70331047e02086050bee181c08f84cd09be053c02e8533028b27a426f8145017605f40bc88a682f7031406e817702f20f7c061855902260c4c06d820f02f6086411281f72a0908961ef80c30ab2036c08f85f70c0e09144fd84d10dee374c0bb817901ba0f7c061855902260c4c0fa82091bde0f7c061806307820eec1e283b50ace004c93f8dae843305dc0bc80dd07be030c2ac8113062633d467385671a0a07dc129927f1a0505ee67b820f018a08920a2c17d02f6143410c8144844b0f7c061855901b6047c26f817702f20374089831300c6001c4f485f70c0e377c665807b1b2a053c0fb84d1048a093430c8dc7035a06cc01080d91b7d083e062960e81b703746b495d6818b03740bb81790222031408f855901b60c4cb05820f1c52271c6ef41998a1a00f46c5414f82f2249c470803d007627fa06dc0dd02ee05e408740c581ba05dc0bc810f01ba35a4aea40c3818603146f680c30fda03162fb8607018a036c0a7819919ca13420ccc51f0101053e13c80db818a018c003851f01b64d9c0a7865d2519036e28f85f70c0e036c040414f8a3e018c02083c1078a0ed417781e9029e004c0cc40c582fa05dc038848f12820892061c0c5018609e63aa80dc818b037406280c28347349c6ff40c38186068c32d88652bcd030e0be8177018601c42478225844a1bdc21f8e28844b10fc6f740c381861c6c00880628187068cb0780c31bb6521493f8de68187018c00380c30626003411240c393d257a406c80c32a06365421f422593d2018c003811f078a0ed403f95e901b24d74168820f1c5233dc367807b0d5209e401081b3035d)))) (q (q (ReplayFast.packedGroup 6 0x249448f835106fa02f406287fb05bd0d3600f882710fe3a9c7658195079623d216ec2dd11b223f44848181003e209a16ec53d00320b746038b8d17b230fc0518351070a1e740e742dd904e21fc76583cb181206045c740f985ba25ec4c4898f111625d44ca898d13360e1417c859709c205d41a8853501f10b7616e88851112221c446888f030206541e590f085bb0bcc0ba82dd131625f44d289ab12ee26841be85350f3a0d442cb82f589c6204a16ec01d104e21fc7538ecb032a0f2c4bf401b806a0d3400d896312e6259c4b2896f12d625a444183510f3a0e0417885350b2e13840ba8812803714f416e801b160a2cc45918b2f007a250a16ec53d02e6231446488d3118e028c2cb84e107961e74421401b85ea14f40b982dd09ce006c05e8b6716221d6c595879d07020d4440942dd85ea14f40b98b09164a2d0c5a583510b2e138c3ce94a08037139c00d8541104e1f0c3e487c70ff21ec404682dd162a00f45aa42dd85ea14f40b9879d070203142c582dd05762c9a1a6cb0f16be2ccc5b1896d168a233459480bd02e60bd42a083510f8e0312180c6170ef21ba20f7c1ef2bb624720f7c01d0032268a0d5c9351172224c486838501722a52095c1b903763aca07dc1b903763b8a01fd10f0dee448201cc0390ef249fc374403b8142339a01cc6fb0df21fc431d860d07660a141dc82a5053e0aac337867503221ba418094c70d1a1a7c93b95390d42015c0d5879d007600e45ba8b8113fa2c2c5d8838502e20d4c17c92b88073165401c833f007e04aa01cc59514a6309c5a98c85007224aa01fc0fb007d04ae6088b3b18be28dc01c891281f71e741bd874f0f2221d44389269100603ec4f58589143d00fe5a68a4d1846317417c837b069900ee02b859503220cfc01d87b5007e10dc09589151826319c51c87ab167904ae21b85bd0f3a0dec3a7926d10ea21c4934880301f607bc2c48a2081f70d2c07d812a807f24bc01f803d1142227c44c874f030244ea3dac7d30f6a0dec1c28be48f6b1e743c888750f6a49a451f8c1518d6245c05292fa8fa724cc52d8c2b16b232343d5c03d0f551ed643c87b110e213643e9858913e223443da8b1c8fa71364511890517aa1ed601f805f011116260c095b119be363a01dc79d0076280c5d08b8716262f040b8837b0b8e2104ad8403b8b7a00ec38987d30b121ed23e9c8db17362e2c5838b7100be0e0412dc19504b51ed62de837b0e9e49b443a8877106a1fec2b9843717062c345bb8b9105f2065415682da807716f43ce803b06f61d3c2c4926d10ea20d42b98571086e2efc27f8bbc80772e7c46d8b7f13f22e7429a84e30f6a00ec05292788b1316f43a780fb13ee279444d817516c107be4f8843713d906ae02b859503561c4c2c4833f03dd16265aa8a570fa630a20f7c8ab03de16245c441ef83de24bc52f843714ea326c3d58b68925f2cb47a241ef982e30c45eb8c2d03de31923e9c92f1776321c01cc2f90302029401c87d28b1323b45038bcd17962f245e1817509c6029427f84371c56162252fca5f191e2d743d5c0a505f21eaa596cf7904163cb20d5c1ab067e2cb402b8b41186a310c6298b9718962f8c0f788ab18cb10dc7a24b4180ae31945aa8b1516822c8445582ad03de3cfa632c0570b2a34846328bbb17e20ab40f7818121fd348617888ab1a46065479b8f231a420ab40c08ba09a472dec50d8bfd030202943e94d219e723c8c21b818117852cb602b8b2d185230c46078bd7185a22ac0ca84371e712d863ce837b283656c23c2c7850b22165c5b0478596a6163c5a746758b6219d43c24d1d80564fe227ec4fd05564aac30786ec9a3317d430085329a2f11a40a24d138c3a0982688c5cf0ba601da0f0c72f0c160e8c32382a903c1343e326957c9a17193c24648e58c1e239206ec4af01b934262338225096650fa08ec11d0605341e75a8d05889e4a521fac61d07e913b627684fb00e110c6974860d0c3a10c2681c4b3089134062ee806d053933f6963931906c204fa4e8c17102de5702261c9d10e4512d626184b4813313c404c4cfb8c2253ca67bc6f71d1933d630f95492b8e047a678c6f71d7533ae37b8eb08a57033429580f299d34c5c550931a80cb01ec032454b86920ab42a5880306550a3614683510759339e17a80bd01bd1dce3b992cd0a253396328942e86070d741814ce18b9e13ac0a24c618c264d5a0d3c29b077e0ecc32d81a687d71cbc3088c6107d61daa2d6c72f279e16b43814cdd8a9e552a66cc61125f1335e29784b907dd1afe30b86be99a71184106866c99a34f5ca6094592795333e08b811106c252aa665c4612931026603580988977186425d817c998f1284662c4550875329e653819a8dc318840d746bd8f26194c1ce86bd0dc24e9a660c041281932fea22940c87e7196494640e587e6039406780e70865155e2ab94ca872f01bc46b807685cf534c1738397019932f665e83fd273532f674190dc995b56ec3244979822225e408a433583fe07f419a832f195932ee19d9522997306ec0c34cb78b0252b2658c3fd196132d65338e5099674c341e88cb188163b3a656c25d023d32ae2e7857709660512653c05f004931a60ae8110988f4a047f44a978b861e3237ec2a9060a047a1a6c5bd0f3a05c41a68a968c770aa431d87f08d7f1e4c32986be82cb) (q (ReplayFast.packedGroup 6 0xee29a803a8a8319343bc82a502ee555408f44e7938e1bba272c64d0ef21d7c68785a50ba604342c244298aa610a2271c6f71f8112ee0d584bb15b6016c5f944bb80ba017c54d41ab926206ac47c4463908e22444408061110d11767cf8fa524a23e720b6c16d127a02fc05e89368883297453b89e1143228c41c08a94881b028405d438595662ac455c85c109b61e7c5144383a52a19343bc868509ea1c04a4b83830b4a10340a2857f0ba21d7c1ae928b0c6649fc1c2440d8ef21cc438043838c9a0e0a044c2f301110eb62cd859914d50e1637783b328620cf21c1c3a91a1d0dee3ca8d0e86af16643b942918522139436a4351813e3b2c0dd8ea0869b173c2ba84af02890c0610692f685f7550c33383a284b34fcc30982ed284e18fc12c42e985d20b8c08f42f59dce08347df42f189424e24a4242dd8c3a31d206dcc710c9e03740f38467287e036c25d85a308810b6e1ff941285870cdc08f42c1811e2a9a146c3fd270108a61db822906690a0e31081ac84b314c43d4421b8dee3f42109c6f31ea507be3798f5a82ab01c440a807281bf06e40e2902c8147028c17d851302aa037a05dc0bb017a2ad20e3c3330ebd05d61c4872c824b1bdc76441078dee47fa07cd1cd01e71bcc8e2403987062a5200dc01b0071031604f882708160ffc896409f9d1e448c0e090f0811b39cc41d8e6681131e7494c401b8e4e1b24384870f0c2e187c30e87110dde1ba414283b9077e0a9414f82ab0552197c33d83010df6064439886f90f024c8c53c81450b6e006c044808d01e6027c5848b25168a2d2c5978b47118e0bc41a885970f3a14d40ba82f4813f03cc04685b709c2027c5878b5f16662d8c58d88cd165214dc3ce817505e20d4440985e10f0a1a542e78b56813f03cc1e580c501f2027a079c0f3162d03e63ce8e051c222c544698407007a330c0008cec81e70e041be8b20818b05bc0ba8e13115a230c46986950bba232a04fc3cb0a76165c27085b713f6073c3d9883d1022027401b887b102e206c41280ef01e604fc2318511002e22ac21a840d257a1e3424d856728b6035458685d30fa502362db8b43169e23245938b1916aa2cc45a88b0b0a7605d427382f106a20df43ce88130bc21e1434a85cf169902262db819107720a1404f80f905e60224046879d070203145d28b8111be2ed459a8b750a7605d40ca81ef020e163c5db85d30b9e01d43e88bb107c23f12083c7b310261ff415d82da818b0e043ce85b70b2e031446e8bab16e605d42718535257a1ecc34a87fd174e0b7c2ee80bf151503162cb82f30a7613841e580c513f61ecc0e78813013a04943fe803701de04fc05b82df13e903160ba8dbd032a2352046c2f317962dec5d78bbb11da2e2429a837d032a13841e5859702ea07bc6e088430582204a044c5b7011a022463d8bf1018a30a2044c2f3020e0f2c0e3818117ae241c1be81951b8202220e3c3cb09c207bc6ce8d99032a073c01e88fa820f165c17989251842320c5f5817509c60d440c0853506fa06546c68812811b0bcc2db879d070202340838597038e23cc47f891f032a0d440c0853521e23624409880b08ba24a20e3c59705e614ec27083cb038e23bc0ca81ef1b7a073c1098812838f0d440c09344820f246448088f5018b06040ca81ee811b0e043ce82f30b6e05d404481c709ce00740628bd1032a07bc10d835704260d2c1038a1f011a30443db87ef0ff2096416f805900b602dc0838aaa8437139c29d81750b6e0eb440987bf0b1e26a461385d31555031600e84e702ea0e043ce82f306a2060414680c52666202c0f787bf0fee21f43f3808b05861e342fe821a838f0bcc60c8be706a206040ca80c521f243c43f194a9038d02260ba859709c600f40e780890a6a307c1a88940811300f42718175107a1ecc3d8881b051a02242328bcf00b2017c21a82831835073e2cb853b039d03e607c88fd181e2df46048c0d180e05d43ce859709c200f429a81cf907a206c41f40f985f203e45ca8b8f171a2e5c46c8b6f0a6a165c270801d0f3a05d41c2858b107a4af44fd88130fc61ec416081c724b6022a07cc2f906a206040e7879d01f22f6c5ec88f10b2e13841e5853b02ea204c89387892251073e4888c3f1886139c00e803d107e206404640f98f3a0e1407c8909121614ec2cb84e107964d1207cc3850f3a05d499a880b10e21f9c936821b043e093c01e81ef186d027e04f8c51172631045ef890d18161e741a88181007a0e140ba82f91271027e2db819105e6027c07c8b85184a30bc5e9890309c200f41c08195003a02343db88710ff21e3437a82da81f3027c17980f9178a2f245d98b7911c614dc2708175003a073c16e83532876280216ec3810f3a16dc40985e10b221a545e385cf177903e61a8818103de06545fe80f911f107be87890f907fa43ca07cc3810f3a0bcc0ba801d018a202c3f187e7038e087c0ca803d17dd027e1798ba918fe31dc48e8c1d06a21e741c0803d02ea250200dc035003603e40f782dd039e027c4d142dd972630e46058181104d027e0e78c7f18fa027c5f441cf904e21fc753819516f206045e940f981f20b741a68019039e209c43f8ea71d9606541e58b7503022f420e7c0190a7a0dec5e78b7317d6028c1a8879d0702073a1bdc1950c563a9a1a6c2fd02e60d3446e88f311fe) (ReplayFast.packedGroup 6 0xe0c00c949706ca1de4380830d054a047c2a0864d0c1a18cc37785fb0bea1e5c3af8d0f066e013c0c782ce80a7138c7e3404f86ca0b3411c93cb0b0900663bc9543003100ee3b185d10ebd00e62758ce1029e343a00fc8e71db100663bc864d0d06525c1c183650e020c3439881510216047c3cb875f1a1e0ce42d28585292e1de4380830d0706193467186830e62054408586c506ca047c3cb875f067204f468785a519c20e3447b8303066e0dcc32f873d0b6e173400c801f009e00e401d805b016e014a02dc535088205c42cd805b00ea2c0c6028ca300c21e8c26e89a680eb1e743c6887710f620bc3ef87b30a4a125c26e815715fd016e6248c9517ea1e343ff82de807714d41d2886310e21f6c3fc882d0f1a016c01d816f017e055c2ba852505be125c5fb403b8f3e278c580803b15c9016e3cf8c4b146600ec62b403986ca0c3408f837300b602dc01c83a510c621c43ed878d19262bd4600806102ad00e65ff8af3194200e4648405b86ca014e07782cd00a5013e1b2830d023e0dcc02d804f15ce326464b8c4d14c205bc3cf8831052a0bcc1ad93b480b7016c17980750f1a29945fe8c9f193a0d6c16f87fb02e2143a03ac87510ee4b3c3fd82df14260c7c5fd405b98a22ad45ef80391889013e1b2830d023e0dcc05b80ef013a0b3411c8037009e016c51584a9189d016e05f82f31172275c5768aeb052e211200fc05b16be2ccc53f80bf003d016e02d878d10ea21ec96787df074a2d9459b8a85141e2d6c05f8a8e80b72d9c5b68b5d16d627cc29a879f007713745144019a92e1de4380838306ca0c3432686830e620544085811f0f2e343c3af83390b9a16dc2fa8ce30d8a04f42d28ce1071a23dc18183730cbe1cf402d8019003e00ec3c68b6712e62db45ae8b6b0a7205cc05d403b90ea21dc96787c7074a2d94220897100762cda00fcb6314fe2c6c01c8b5680331cf403a8173010e005c00f80190862255448f891b1246248406f81aa810f0bf4044809701c21f0c438878d1576021c55240978a7214f4573408985fa022404b93f110ee1f1c07085390a7a322a04bc2fd19262fdc6258539010d022617e8089012e01840ab87dd0f8e1fec07082df0a7214f46264097943630145fe8c030f3e14f426e87bc81134fc401c88770f8e038429c853d17f101d603a89371276251401c894a80eb022403a8983136e00e44ac407582e2166c03a80b9012e14d44dd8039130902260b889b1136626044c889af06b61a441438088817313744e08039130d025e2ba8593138501d6071895a80b7525c3bc870107060d94186864d0d061cc40a8810b023e1e5c687875f067217342e9861d0b6e17d447b86bf027a1694670838d06060cdc1b98ce30cbe1cf40b6817100b6030c0278097002e36c42428059129a0f2403a80b901a20314071c96112be255c06fc4dd024d03464dd89b9132a26144d6828b0d26096a062c0bf0a6a26444cc8997017713742ba40b9932626d405f895880eb0bf407180bb15ce02e4626405b8706525c1b287790e020c3408f864d0ebe0e341818d0f0b4a338447b8337062601d402d8463031e08e40f1847f129a10a401a8c3b018a007c43f80de80b7525c3bc8701061a19343af88f707060d9408f838d067204f4687855906060cdc42c807501a20c4c101858900b607d47c6415188d611d40a2857b06f5042e1c1822307661de438087310c9a1a0c085847d08f605143ca875f1a1e15fcabf40a183763e4a02dc07502a6117423184bb00b602840a8822e82a701d40b6828502a61c5c08d8ef91de249447774285850a26b49518956850b10340508c8a80b7118c25d80a113aa229402d8a10845f272402e889c82a7118c05084ba82a3118c25d806100be028444b40df9d663b8c5208e60811b023406f88ae82171de4380864d02160ea43af41278a6a15d2085c64d0c1a0544093838305420a6411782310ef21c04398864d0d06525c1b2830d0cbe1cf4384861d0e221c3c68784290c5615e40858ce101ea121416784d7013a054c64c8c8119420eb429d859282a705bc1d389ef149229645168a6114d2285453682f30a7617241bf86930ed90546093838304621de438087310c9a1a0c32f873d25161c2430e870f1a1e10a43158579021a042c670848515e22b744ec8af515a22bcc57384d70f46171c29d8a28824f1de4380864d0c560ea4a4b838306ca1de4380830d045e0b3c04e80f505460a8414c82850e621934341865f0e7a343c27285790afe042c0a28ce102a2135c09387110c19049e31f8535024e16640a9838507022a5c43a8879259e20841d28ad515462b8c45f805f0d2a12b22ccc53502de171405f8575187a2cdc6248be118aa243c62c83e10d2a016c314881e824f14d4093838502de17142ba8c4917c200e462c4385870a2732093c12702a60e0454b85c30a6a21d443b92cf105e14941d28ad507c22b8a1d2c5990edd054e58183a713c5049e29a816f0b8a0dfc2ba815308821f6c2cd8127074a203a31fc63f0b8a199c05f837f02a61f743ef87fb10f62a5c5b182df17f9199e51583a7189d18fe4eb83a715d915d63cf85990ae918ae1c18223076655fa2f0c5f90c0212122e9c30d023e0c0c1c787248b7b0a943774429885213ccad445958dee3d322c5c6f7218116261b28235059d15d640892cf0edd))) (q (ReplayFast.packedGroup 6 0x42ca21bc50b07aa141421b480b87fe56ba3ffc50107cd1ff62ac87288ff7006468794f919b11fe637b90b88fef06ec344c689030d1fc624d92588fdf1e4c36b88e50d72123c12293c08fcf0adc0fc46dd85a21b723f1c01924ca0c0a3f0d0e321ca510c85d47df84161f7622986efa70a1bba3edc49b049e55923a6c24f0936490c3a6869c8ee7080c2f5c8c10bd6175a3a9c0750aa91c56229935e8d5f439c37a90c68d471bdc85a469988aa4c32323c4530ee510de21b83e88c83113c45a44e781a606cc34c42df8c3e1c7c16f8715036111f6397861f26ce11f49cc836f0a5a07542b0822505e511f69ba93670baa104c31082832a12191c14f95bb0d5e13bc273822508fa0f722b0c61f05d2047c3a9949486170a0c1d0872f25ce0a7c3518c6083c3184439792e903c2191c1d8830506160b7c38f864103f215843cd47d788264fca3e9d0df0dee43122d8cc33288112162d884848fa314243e4c36f05e60b3c9e746dd87ce28340ce4649884a1b7432445498a92551a137c50904dd1f1e0d693c307411e5e176956e8607184418b87790e5e0e8c1d681f90c8e1b94181835d06161c7c3cb811e896b051425a841927551d3e247874e8f87078c85943cd87ce14041e647bf8896547497847bd87fa34c23d7c6f71fe517362e68a628f431e8415d87ae8f7717540a247b7841608247ab47b58ace15b486347b394a2431a3d5c49d27c91ea6106818489ef53e42d1928901a9103e20784af09ed1e967528ed903763a523cfc53101a91e661dc82808d9b13bca1f45c989661722026c68d009913de224860b07e1013649382570d9900a615384f7009a00a404d4795849e0cc23c8d4bb13d11e063c08f81041244fa3c0c20d0eb63cba2f6c2a913fe4e0c9c686ea81bb196406e9429097a538c2f685cd0b024fdc3c080070f19038629680e08f1b055404d93bd07664eb21a6c46f1a2d0c6ea93834d06351e2632783c708911a9e34186a70c191e16a7185a528510d1e9ba86b1068d1e0625e8cd708d20fbc29481448ee710f4281924686a315dc226409f813e0d423b7c6f70e471bcc8e0409f813e1c8c0e291688de30ca4ace463d8c7a1bc23b6c6f51ea51d8e91c86f523b51d6e10b820b1e8d1d3e57e930102ad11d6106893e88d711d423581448e5b1954306472b8dee46f2393c2650e82047a392c6f71f4d1c8e0dc809e8e3745e47eb824d22ad055e0e0862e82a3055c77481511f6d1c5e15e8abe8e231cdc0ef82928e1f093457e470987220e241d983af2b6a07ea380c1cb039a047a37dc41306711be631093d88ddf50b49e7455588a619b2219c77d0e05058ea6a86b30982169498b807702c6161a017c02f0aaa10ca36ad15715fa3ae2362cac522251af68e986f724451a8625393048d3f339408f44c38a3e130a34ac501058d1a26157819c8d0316443f0417183724f420b7c521018d04060b78171020119ee24e884e8633113c0c480a90632080c1e58119052e01e402b4675848a34ea333c20926e518fe0dc92608c570d7494346298a7614d44d243d78b561e941eb8d0b08990d0e1b686812a65021604287592b6e0d0a09ac12d08ba056409a45ef8a8e14ca2f4c707148e1a222f2c39b0bae123c94145b7876616da2ebc64b2865174e23c94d48ba3074c0d645cb8816529a08dc45b02362b022e4c4bf0289171e0e093d08b8b0c3c07545c388e653522dbc2a7154d10462088b3e861f0c3ca7d45a18ad6477c2b691ce8ad715a42b591d68b33094c8aa45898dee465a2c2c3b103d515d6a2994cd07e1154e0dd8a3a8a971bdc8c645418dee47ba29cc20b2379149611e84870d964e945dc450f8af21ca2272c6f720a5138e1c6806e89bb1bdc8dd44d783824f6a077c4d701de3f0a26bd14f049a094c8b544bb950207fa256c453248e12a61e8850907ee0bea1cac5090031020e3978cd90e460e54041448384ae32ba193c5ef0bd23cfc1938f4a88c73bcc1048fbc88bb098c1748cf488834ebc0e4820e88630bb406a442988aa52a2206c1c5030d0eb6ade8018814714f405143a98c2e1af21d3c55315050e963eb88a680ff17d403f43858c9a556a13cc2fd04f10e0e2798d1c8703172c9f8437b8ca2530a1b9c25d29190da6307956283470c140d14339898e4eaa18fc615291509d630d8274861b18747cc42fd8cae179217ac20b26710bce397870106d24f3a16fc7230bae1c7a166c32305690aae12e8ce48547536c141429781b2008a14ac6f722f10a1e68c8482850b1c9438f87bb1a3217642a4814484b71bdc81f42398dee455a117c6f321f9078e37b90ae83bb085c9b941ab88b636a20b6c1eb03ca0c14a4a415785ea08241058ef682a717542eb86c682a3082410b8fd4829f13bc363413d89de1342093c217041246ca077c0ef1fdd042e2a384fb0289016e3bc805a81df093c7e540e38dee4502070c5270289037e00c848c81a31df40e340c58efe1d7a061c2ab2b6502fe2a987048177130451e40b99e92082c7c540978e5608241058f0881131bdc76c407586b601d2043c3750a9501d61cf85a10e350186a3d880e809f19940ee40198ef21934380838300320a94027860d0c66545a027c7790c9a525c1c183650e020c3400c82a5023e013c02dc39907161d7a027c3830032525c1b287790e020c34152811f009e1e6430b92fe809f) (q (ReplayFast.packedGroup 6 0x2a647764785914a06643c288ad049a565c9f38f7e911b1fdc8c74785914a1e14126959727ce19ca3c2c199003e229444687850a2d223614a8595049a389c1048b1f23751e1693f8007025622343c28eb7119301ec2038024917339640ee8fe0824f460c59c8ea8803f196445c8127139e19dc452801e918f3bcc2308ffc918b06e442783ff194d22e632c8127114a273c45c8f7f23b22304461c00320cd230615e818924ae085c2848019246122e600188b8917f0f8c1d448b98cb2273c37b88af87923d54823850b1522495cab091e0912f142c5484127824e22944578199108e22e4644889724fe48ca45ccffb15323bca457c8a5024e0664456cfd1234e225e0dd8719108a222e30b863082a3412c35b9048824f19644528127112e06ec0a84127914a049c93081bb24fe093444582091f1232247aa4127914a066445681270c2e18c40dd88aa824f049c45548ad914a066400c850907a60ff4455c6f72301229e79f8a912305229632c92e891430e541ea4549883a180430985490ce1227e4e786771cc1227637b8eea91371bdc7eb44dd939e137244cc9cf112f1bdc7ef48938c3a50da448c61d062d223e30983168f0b1c6444643ef8da6093c77a833120050bf67559193107e3f2a0ccc3170c3a0bf207dc0fb27a254c47c440dd8cb250a42bd8785097a538c06e819907dd03ee0dc80fb2a1a394a446ceb31fa620fc8d8412783761c647a48127030905460c382b7030a080c0a885e98ef217a2445d37103e20c8c8f148898cb25382443d4d509820ea2442c6f722f5220e22794d490fb1bdc43cd1c922f6082c43b42fd8cb20bf43064877a2f64d8c7ec42fd90f20bf430888770c2e196435348778c22185c8ce8f7315324872353c9cf24390bf643c86a705fa1bdc3088f4f238e566c8e442fd8c2221f443b82fd0d1a1964441943f096650c43bc80fe910719644e791f090fb21dc17e887910fa251c308925d15d2466243ec61110fa4624684801890ff1bdc7a748778d4e21dc43f48818a16507a43fc8790c2221fc4a3887d1e86466c421919890ff196443e9199197206ec3bc82b7030a080c2f442fd85fa1a9a43ec24f1a761b4c7b7487990f21a9a43dc5090032487a43cc879001a21ec30886f7238e472c8da94d5089e00041d283d090f7184437b8877238e1b4c8bd487990ee1844258c6f7238e3f64713917a85fb184437b91c70e323f62042c4b105fa1304359952304e24aac04286c290ef19643088875939e553242cc6f723691a9e18b861d0d4d211e8ec8fdd1c4e45fa422d1ab1c4e3ffa373c4b90af649ca353d1c5062e21147b68611242a1a9c8f780110aa64162353c8470c22485432c844910b2118490b8779252a33fc35385bd0dce545a422c317108e19642248611242a218c422921690e306ec4e79261232d21160dd884490c71de494a8cff0462545a423c44f108e3db4308921510b247bc2389217042e4dcc0038ece90b306ec51d9059000632ca423c611242a06ec23c9217108b19640c2820b139e465a01cc0390919210e23094b69083085ca5b483f83724f6a41ec271296120d630e830a8b1b0c2c2c688350dee185c86648358c2e43922c6c7d30616163441a87c3216620f430f90b6907b43843f890d1218e00442a99016906b0c2c41a883b8dee187486148358616187486d48318a360062417d0b70c3643923fcc77928a91ece3d98e848b1b184418540ab89360f9421f93bb03120fa41fd83f90b720f2c2c680aa8f87126c21f850507d11ece0008f1c8d5f11549dd430b8d464a4418541d384ce074a16fc72f05bd0c2e18586a38d5e1eca185c30b0dee0c2c3e190bb25162b2c87143738022003480b87171e390c2e3e9830b0f860dcc35190c7217241e43fc90c30a4249bc92290cc8ff34a2c865847d21924d440038e8086e71a8c1b987f9105e1abe37b86ae905f1ecc3fcc12d048a4a2c3e187f90dee207e84290e28ff3432c3cfc20b15250dce3fc90ba82d304b417694230f3e17740b4430b903e0dcc2c541d586161cbc0ea84330ac10dce1b98a51103d1ef62b3843e86e720c41ef881f0d4620bc32d956b106a1ef43c9826b06420dcc35f84ef099a17542e792710eba198c1b182e88f7b1f4c41d86f71f4e1ef4864483b8fa61cbc41d82db0dee3a047d381db2b9a34c241dc64721d520d69ec882f905e207c351928b0dee42e44f390ca9063207c528881f10624a743e986f70f16432a418c6a3103e560c94e482f83c6207a416c26326f918f60ed831f083e0904add86448ab70ce42ad863d2675209e10192f6903f1a8c3e990d12166207c8708827105a436c1fe8d311f5e55ac32d86ae905b1abc86887d325161e2c87148278d46209c85d433d8c9a0eb43bc833d2afe0d742f44827a16620864f390e325161aba3a8d4850ea2290240fc6af0fa6207c32d95571f5e4b9c86d928b0e2a438a40fc7d321761f7c94590e28fc310943e342a7a8d209a4a9682a72b09021e1568d751ae2021a3d0c1db2ae51a8e3d087e10d45206628192528f431f8485b46318f26194c0ce819b05a20914938854395421b1a145c1bb080e103401381570c62150c14587a0902b101ca0947e18fc220545284817a1963eb47404815a52249fc94581e30dee432c85c944321991f863f086ae83c3001c20981e08fc34a4493f928b0fc2) (ReplayFast.packedGroup 6 0x1e3e10480df24ba3f8a06fc24d07de05043c781f0807335a42278a3d09d616041ea8509007225e42d980de807313ac2f885f30071229e2e588a7218609b478b82092b2e49747d948a78b96430c2e5826d1f4e172c32c88a7139e4b9c86448a78cb242fc38c92e72179056e37b815a87df0934034415b82b60fba38dc1b927b646fa356d0c1068645e21f7c65907de1ab4136871b11e205c472c471b8e363d6441f8e4c8e37082438d93731d891c6e71393d1037222fa356cebb0cce3d3a1f7c5cb07de28f424783431d5245ec7e48f3f00f609b4acc806686870d0c6b443ef9f4e430c740826d03724f6c866415b8b96000c0ad86ad0e3635a42c08ccf02ba113c0018659114e11ac3db936311e24ba41f748a7a68e22ba38dcfa72b2e3c5a356c5cb114e23bc86189532171056e0c9815b03da3d3438d8d3a82b743046b48581199e46d48bc815b04da50343569418914f196447985810f7e2384817850b114d23ce80a850b1e2e2a4486548f19fb209b47f148afa0823e3c35888ae91df35a422788a086875034a0c834311c11fae2038156841f0d6408f820f19c9172e37b808c833307042e5408d803e02340cc865911de443c3f5801f0cb2064c97491171162101c42b8afd004a123c122947091df4ba43ea911691b7184ca1b419991b6066400f88ef003e196446280011d19236e00f8fb90332007c888888f11b523be006910e91b709b488d819300023a3445893da8333007c7dc8199114a007c887911711b6239693f911a91b7135c3f5c0071d190666452808d003e445c7dc8f2707fa29ec1f29119094e0f8c88d408d803e2244888401f803e02340cc8659139e19dc45288de8333007c3f5808d03321964974800d11ca000446288da91db093c95248e5a31a47fc0dd819b049e0614901820b0ba64802462c84f091e11242bdc44f29310afead7904482cb19640b28449089a15ec15f4165897e172415f81648fd7007c00488a5003e23143f5808d0cb2273c83382bd1c1e237e0008ed8918b066400f808d0fd6229446288d98fee3fea462c8a511ca196446288df231a469c46c93f7091e215a462c8c50faa220a472c8a511ca49ac81b88e78aa6469a472cf910aa63fea46ed3b723551fae46e808d0fd5238e97491d891bf18fc713888291bb007c0cc808d114a237446f88e3001a3fa2471c24d28ca49840c980010f49237e006918c91bb19643ea91d891b71f5476c48d980063ac2465d27f237d22fe9748ec0811b1bdc00f808d114a19644e786770141218e23c93cb10c64a2a046c6f7003e0024046409fa7ce42148f0408d803e003400f8199013e229404688cb003e45e445f91bf0da646ea45fc5d3110d0236452809f003e064c000808d205e4f4445f904a87530ea4224409f914a066400f809f11963f5c8bc824d11a74f9c8dd48cb8a16232a468c1bb1fbd232e31383d307fa02860008ec0813f22940cc809f0c2e40bc31888af0141027e04f88af1f261b4c7ca48af849a4f9c823409f9f1a40e438c903c803f027c00f88af0cb2229446948b580063932457c6f7013e007c46840b9a5d23d5200fc01f013e02e432c89cf114a19dc441c0031db11fae32c89cf114a476205cc09f003e19644e788a523b22304833401f813e007c05c8659139e229437b87eb23c2077446547eb8cb211c493f8d032862543a05cc659139e02e445286f70cee03ee0018ec0817319644e788a50dee22bc8dd409f813e004407d80b9114a3c147a985531efd02e607d809f003e066445280b886fb1bdc15ccf550da63d6205cc517017211c4a1f848f07ca0fdc68483dc8173221c15c81bb0da602e40c242b99f12510c7c3428baa1a41aa07dc09f003e0a2c1048a9924ba229407d9249089e511ca6a855923c60c8c92f40fb83320a2c452820924ba2a64003801101f50a2e0cc88a5000e04ac0cd819d00220a2c15c818508e222d2145c37d0e9240bc81c8e6b05a60a2a15cc2b90376154c3c2d50123050ae68c091af057a2a7a07dc193011a222c838409f813e03ec7b0801f013e03ec0cc8f470cb20ae49748f7e85731b4c98688831f0503ee04f85950332145c07d8003114a1bdc7268f5503720ffca3287eb031718bc0c5802481f7196437b8eff25d2142ca488f54813f066404f80fb05721e1410488cd127e3afa3c2c8cd1d6103ee07d82b9a31a082449f91b881f703ec1048a9924ba24fc45691d881f7000c3c2409f803e06640c988d901f6229404f819b033a0df4a9887491d56463c8bc840d05720a2a07dc8d90cb24ba446d8a9901f622fea6a84c1117d236e466812b1d660614a80930d0406341a46cc8d9114a236c1048a9924ba49fc90348dba31e45e42a980032061236632c800325d2236455f8a99056e22bca7489490e2e41ba46cc8d50a160f4c92b83fd057a460246ac6f7205d23360dc83ff26e655d4a4c4785a06e23343c291a8919b11843ad92488f0b53a41ca9552803f1e14466801e91a7273c7bf48d1914a19644e78f54919b229432c89cf119a3fec93a9233107e001c76c48cd914a1bdc32c89cf1fbe233493a91e2919b20fc465c0071d8122b69db91dc803f007c3c288a50cb2273c08391ba8f0b007c4528785115a232c44e8ef29197232c32c82091532497493a900491973f247748fd30376154c7c6950110623f52456cfeb1f96)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16747b08471210a3e022cec03901de044c1a195970b2b35a47a3918d08e2162e8d481dd000e3ac2077c03901de044c6b48343089e162c28b8595261a16744528ffa8b3b093496b95971e21165601c80ef02260d0c2c581831fe6118c136925d1ffd060e51e8581091e060a2c5d17f211a0b649ee81f081df00e407781131ad20d0c227930d293207c428b88a50a933dfc76c87171185145e452884683e322948d34113803e00e4089801f0072196485d8119939e4ba487040ef879200e40778a3d1ad216041a184eb0232145c3c0848d0b66045418981f1144e3ff20f8c24d03e1145e01c80ef0686046451e85171fe609b41e38fff0d621b4c7fd4517807203bc1a18119147a145c13683c70d62152438c88448a93565c7bf4517807203bc1a181191c4e229490a41198cb23f448cb826d23561c6497391a682273ebcacb8f1c81df00e400f865921b63ebc13690e504ae4f9c97390e080b320fc74240398072016451e8d690b02113c23980ef0226145c05d816f00aa0464880910f224e4b6483e451781de00e402c8d6908e619640c981e30a2e44047dd824d00023a3c57e92e92245145e01c8059022603bc6b4844f0233000437b94991d19044e0778059147a162c37b80ef00b2064c01c81e30a8a3ee4888824d0002223c7468afd222d03be01c80591ad211cc51e848f0b02392432c80ef023202ec28b8055052a1bdc8de91bf049e4a9497491ba80ab0ceca06941900da015408945179ad2113c32c9499261a000437b88be86fb4c7484741198326078c6b484731c92000408c82950dee0bbe7eb89df237904666b4844f2932181c6b4844f0dee526472c89df1d8503be01c805901de28f425e80bb0002046444286f71d7605c48e5416f80a24b1a077c03900b235a42398e490326078c0b7837d10b209b417780ef0a2e1bdc7eb871b1d71145e2a486f711a50df60c981e31c92196443e826d00020024973837d0dee06e49308f8f06ff20e47ef437d8dee396476087191d8905be0c9803900b2078c6b4847302de0a520f1c581147a196419d940d2a161eb43b286bb050105be02c8d69089e00e432c8119110a000430392e7295222aa08ccd69196e0154a0c40df8d620bba02cc5cb03c600e400685cb0072016406f800102321bdc40b85d3219904660b8816e80b304642e5803900b20df47d4824d24c2056c0dd90d7210a434c86a860f27961b5c24793c086fb04642e5803900b21c9432c824d0faa4214452886321d1056e9b184a70416021e127936307de498438c925b040e0dfc0db95290b3a019a02cc6591076183201cc0390a2e0df402c815b010e28f46b480bb0b021e3c238846f0b2a123c43b887f1e664b64785487f891e0fa42908a870f2a420a43bd31d20f51e3e01c8517010e35a437b844f221e4c3445291168ce718449ec451786fa00e428b8a3d0b1712f4430451786fa00e42e58659112642c21bec15b0072021c51e85810dee123c7dc8183849a07dcac683ee82b700e404383430a89021e2e581e3007300e402c808702b628f46b480bb0b0211bc0c185950a2e19642c592e906f9162e247865904120fa42908a9924ba4ba4538451782b60d0c2c585168b2b004467e458b810e056c6b4847106861964974832d0dee566c8c0418382b635a4043803908e20d0c06e8947030602ec06e865925d22ba492e921c830700e404380dd02b60d0c442415b82b60044043415b810e172c0ad8007114a4a9c1048a992192406474382bd0305056e2e5808702b6001c32c867702df1bdc740415b800e404c85c8e7f024f06e451d40878072021c51e8d69017616041a1848f089e049c0ad816f0b161654104867327264b1a2c5c00322f23aac0dc858b022216cc2e486ad2896422a356c0e7273a03320b7c44f11d5056e01c8087024e28f41a18581017635a40ad8295091e333c0a081590ce63d340b78f0e8ce708241f4852124ba42722c5c14102b2422c0b7c2d902dd056e09380871ad2113c51e848f0686160401c80bb261a333c0ac815b0b162294339458b84120f541f4850b0a424974807415b914a22aa093c087007228f425e887f0072021c1a18127000628f425e815b04124dcc678415b947a12f444241278072021c51e84bd068602ec09391892a1a47d2093c0871ad2113c01c8a3d097a0d0c05d888504120f54285925d20b9021e01c85cb0cb2021c78c88931e36196445287d51e3d021e01c85cb010e0464093858b04121964001937302b61f54743415b8cb2231492e93b71d11049e1048abf056e4974a748127276e221a093d01b0e2e433208cc5cb01bf196445286f702b642e2043c0390b961964449929c8073196401c80870686145c37b8eeb24c206ec05c40878b964a9c01cc6f7010e28f46b48581091e0d0c01c84710232082400380df117104666b48471089e001c09388b88073021c1a180390b961ab41048d69089e011c08c858126b20452356c6590d5a1f549749180810f172c32c80870f1e273c0dad2e92191021e1048a9924ba021c7d993b71f61021e104873d049a49849b581f1036a021c55f478f8b9642e201cc6f70072229c51e8d690b02123c2278471068621dc136878f1dd63cfc7ac87b726e11e3e3c78fc9000e049a43bc94710ed056e4e790c880731bdc0ad88a7007222ba470c20924ba46fa457c8912369) (ReplayFast.packedGroup 6 0x20fc0038ecc8517484c57d921e80c3018402a960705150c6e0c981b90f490a2e7b691c50032142428d941f20b1018600f80610516581c777428bac0e3daca83927f1ee50186b0388a900aa007cb038060813b1c6441f80071da50186030856901ea00641d6851b0626497c9574061abfa483c38c927f2425015600f805500c202747b091f724020774764924b0297000c829409d813a3d7c7ae8eed1eca15a421f89df091e12847a08f670cb618640f18f63158e4f9a04ec09d1fce2bec7f6409d813a052c57d872a83c74b9c9db865b2325052e8fd950113be06ec8c5889523f102768f68afb23e5018602a806123de193497391ff0fee46e2030c0552c0e216202ac055003e0184b03809d1de63dd47c0845307a20fdc21d848f09424eac7c1409d803e027477887691ded02762be87692a0e4bcc7c5406180c201540a5818303c602747fe821726e606660018e5e813b078c22a83d52b2e0a2c32d809d0e7a4b9c18d92310006066476d431b88aa0f4429d82170aaa06241aa8356851746a400181dd1d61078e22a866083071154450414b80c2015400f81832c0e052a0c1c18303ba277ca8081bb00063abc44a8ed28307581c35e4165907e47520a5cff703ba000c72e4101ac0e3ff2030c055003e01840808f051ea63dd42a98f7f0c26048e3c58121a5163e02080c01f0e7a040422a83d507a214ec0a592d12496085c54e843d0cd2136c2dd8d450aaa048c09093ee8297007c080845507aa14240a59249041200648ed91a90aa62254460414b803241a2080d1cf20be154c38b88c1112a467a030c01f00aa018408095ab0296521444e414b8dee49fc7ac41018afa0404081c6f71fb504060808103042e1184a8089df249206ec81a889520c1040e831888123a5040607a83ad0626497c046c6f72085021632692e680c3007c2b4857d0ad2140c1ea8a912c0e418ca0f85f680ab015400f808500c23db4ad5920c80c3040407a808d1ed633cc77787691ee20eb400c83130a1250d4082810307aa0f4c283814b0b3e0182046d5ab1a9d021600f809d010a3db47f9920d08aa158c2ae83d507a214ec2848e1d1c4200642899217104a4e1c96840858ad2353a030c4e10a6e018202ac01f00aa021415e8189011a037e37b8f6c811b495c10b85090a16006490b4085a0ae4164780876908aa228482d4055a3863d3c026d1c5208200e622a9346803f00e400f88a5227a021474a8055009a1964449912b10ae1f542e3848f22424504a1f83a8810b00e400f88a5227a015432c889322561f54046405580aa007c01c8fbd009a02140c190b2811b001c8904085a4d63ef202ac01f00724452026c01f007219640c99107009a0724444913f011a01540b2860101be44ac452913d010a4504a1886cb00023a540f2840703822d24006842c81bf344c046c039003e441c02680ef003e00e406f912b011a44f41fe81e30f9e549a0f1c039003e037c895808d145e44f2077c00d2241037e01c801f011a44f40268fbd04da450412b800101bb2bf474a408d8072007c0c9804d03c642cc04686591f7a003489080dd225623140008e9481bb007c01c826d01be45046379080809b007c01c88a5227a013489080ef01ba44ac1459527091e001c42b8e94851703bc00f8039009a448423892a90072007c452913d009a4484238913f01de037489591410d96001c3f58e9481df007c01c804d2242229489e80ef24fe4502077cfbd04ae2bf405dc0071d29013601c801f114a44f405d801f007201346898fbc809b00e400f8f2f114a44f40cc8e95009a02ee895805987fa4c3495083e4809b007c01c826d0c3a1b9c6399141063611ac0be82571e6a44fa00fc039009a007c51e8d690176123c25e844f01de01642398e49114a0a2c901920111da47fa145c28b261a526446f428ba42a485c0f8c1bb28210166077801f0b0228f4026848f017600e40f888a50686079c02c8f831efe23b47c040598072007c452804d017603bc0f8834300b200441454343a4061b4c8ff428b8e2e0a2a0f8c0ef003e28f46b4844f009a12f405d8059007222940f8930d293215220f8d2150da64862077c01f147a35a4227804d097a015401c919701de11cc8c694990233000475840ef809a007c02a858100723d1c077918d03ce162a077c04d003e28f425e80551ad200e48cb844f261a07c200fc059003e00e408c90d101de0dcc85d411980b2013400f80390cb203bc85d8abd1e3a046486d88c500023a1208cc26d11b6439487085c70f6503be00f803902310166026803900b235a405d91dd00aa45fc1278343237211cc0774343947a35a425e91c5089e196498688e281df34ec7a940558b0235a451e80550685016600f8039218d0136077801f007219640c980591f5e35a40f1844f08e63fa40268ff3261a4ba47fd404d832609b47ff8001009a519472f40598072007c077819300b235a472481e308e6165490089df2319165601c801f01de01640c18d69089e28f4247819303c6392432c8595232e4c340894595a352064c13691ab009a4a94089d2e9234d016632c811921761654089826d0002016487241198cb204622cac00d21a1145e4ef91da8227436c126815b0faa439487086b7103d03be01c80ef02260d0c28b85950b3a118c7798aaf157d167601c80ef02260d0c2ca8d69049a)) (q (ReplayFast.packedGroup 6 0x1e4ca6c4165810e007c7ed91d108ae19344e74087a76e57f40b2801f00aa16340c982ef07be5314043940d2832091414c8398810f021c7f18fc91fc2093c21d946508a639640038fd6810f120c4ef808723cd120e30895992aca4612177c165003e01542c6819305de196c303855925ce1652177d5fd05de3f8c7e494431fc10bbe0b295fd032621e431686c909060784ab682ef24c21f7c318448389064612316c6390c5a0e8231cd1852ada20fc754463183723b0a316c1b324c1181e19d940d0eee50622e9d40d28320a641dec28100b7193402d4165803e3f6c0b2801f00aa16342e9865b06765034a0c8245077a519475e87930cc61d7c2bc836d19821cbc66c81df0c921734a8843bda81a506414c824503260e6614083990c220ef22e9d17d0ba6277c8e9860f2515174e8be815b23a90e069e6838082cb007c0b28fda8b97093c0cf4165803e05948e1821123a9059600f91c30c264f1412b868d1a7605942ddc0011ea116d63698fe28b671fdc37b8ffa8b3f49fc8e5459d8dee3fd22cad4c5087d164e44d8fe88b1749fc9014549a97e465a29fc1b90d1105960b28ebc829f194c3c98617029e1afa28dd27f2439145e9db91d48927128404343bd8e5e0ef204ed1ab0c220272239ceb9055f00047a6425580822b7c08f42118ca64b9a0e7c6f7236d040e9078e272329015600f80550206073c7fa8fdd04223ffc32986170c6206ec9d88ffa8423346c68f849b277649141f2843f0a6e0fdc27085630aba148c4e2944b19f63fea0e7c055003e040c0e7849d07be4afc108851f0926095432d82af0c2e1e4c938945105a2067c12286bf0d8e13bc00d84cd0b9e1ca2157cd31257e14dc24e8473139e48cc28b825724b64e3c15781888a2f48cc12b94850d36019c2b1855d0b6911ce8ee871923b1095639e91a708e60952249c493039d127e25692368927127410894bf257e147c39e956904ab34c495f8537093a46ac570935f04ae01a434e84e10aba164a108c24d087e0fbc07e81f6839f095491081bb0422196c0e7888b093d09563088255244a0dcc67d8630868706cc3b9410380aa007c1a181030926137637b87c31fbe11cc7f144938206215424d86f7276e3f8a110c221023d0d0e02a834315de124a258d1bf08e646ea249c01f039e1bdc249449f939e48aa249d1d123aa11ce0dd888a839f129c12b8a430e32496c1f48069039e427a22bd1d1073b389c8be4343803e0154577834286e70fdc1f283e7091e147c1ce863928a10d0e308872f04aa0d0c3c994510e3e147c36e43438dee475212ac6110201073e168851f02820352095c4e1039d0406253809d84ae559202ac09d00aa3fcc0958ffb02023f440f1c65b139d040602a809d1fe63f7419181f504160402095c12b112a3f42095c0851ffa082c49f8fdc80ab027402a812b03c6095432d89cf05ef4acc90a425584aa0bda04fc24d013d0bde8bf828b8fee469a0f1d4bf03c5085632d92e72419078e0f1824d22aa145a0f1c8dd107e0462095c09d00aa04ac0f1821500020c6c32693db139e2f749194215842a095612691551c4e476210ad1a70e322f748d54211a442389c8cf41e38c9a21c490a412b8c9a4b9c095955d0032113c23f850907aa47ba095d197049a45548e2409d80aa027409581e30422000432d889e84230dcc108820b129223440c242119fa61fdc7e441e38256027402a801f03c622a444a800d11364edc2b4843f0cc2123c22982410515078e7f888951fee3f3c105893f1fb504ae04e864d0256226400f809d01ea078c2b496071f9a0eb4189843d0c8207d20f1c01f013a040a095c0851151027602a801f013a078c239812b0cb6273c00083430422003432d89cf042a1da426e4215973248f2108c6f723a104ae00f84b113a2541c28d854913be2154249849f0cc2115c003812b030a084410a866511564f9c3fb862d0c5e067412a8dd50a7e0bdc40945498a924bcc8d9451b803e12c428d876913be22348bc451b8a36152612693e722aa478228dd1af0fee460a258c4b113be46843fb917c8963468c713922888e711cca83887d0cb649d43534473a422483c4ef8719232a46944e741e3803e11cc258800d112a541c0f195070a3609348aa93b723cd078e3b489df03c5146e9db91b28963007c44a84db13be474c64484b089b71bdc8be44b1a76e48b2239c4732a0e52fc9db921f13be4672239d21113be52fc8ca43a9a36a1da48e4409dabfa581c3268875096101861fb830280ab0154030809d07523ff423980071cbd11ce0ee8ef2875302740308055075211cc26d851b1ea61fdc7bf451b83ba001c76c87f71d7d136e918871925e648da239c0070c2611cc26d8e51107e4edc7c144db83ba565c9b744739f02565c94891a887533db490b8217238a062415e801120b10276030801f013a040c1b98afb11390dce37b8fe08517398c80481711fa902760308055003e0a2c1b983a9013a541c9798f890fee3d6204ec09d25e63dea1d4c3a925e62beca8386f723cd0ea604e92f3245a566c9154373800e0d0c1b992e70cb6194c7a48f8b12923d621b9c00706e64b9cacb8afb0cb6194c8d94373a4fe48b40ee8ed48687541c41f86f71d790a2e0308055003e0a2c1a18f4f0fee3dba1a1c34315f634521a1d2112b36483a145d3b706860a2c7b94343aa0e) (q (ReplayFast.packedGroup 6 0x8402a809d02b6004415d8895236a54dc08242bb8cb615a415d81070c8e142433b801900063b0a15dc0110cb615a497383a903e310f422784552aba3d3a0adc5690332056c8bd81070c8e142400c918282b70664309928b26da460a081d3b71d6d015600f858d00aa040c0ad94bf0331041632d91bf10aa09c43078af681ab00643bc83ad0a120c4c19b8507020a083c28f8141061203520e4d5370ad2497c57d83132a460eb48f34199a2f2003479f8afb032f4ba4326918282b715a42858769020e056c32d843d08aa113c9738f4f2aba47220add183010a45ea083c43f0a0e0f841e94103803e0276a5f917c810f0724161844080fb0f4c75e83f70b762a4418191d280ab52fc8174021810e01542d9802100aa021c00f86f700fa3fd437b861124fe1f6c7ff407da97e3f42010c02100aa021c1b988d88043008402a808706e63fcc00384131cbe4fcc0dc944b1f410156043801f00aa1cf403e809d032e1bdc081824d020d040e0ad89df25d249fc326922c813b007c02a858d013a0dcc0f8819324fe040c65f86072bfe48ca081d1a70e3246aa04ec08700fa1bdc081849d0c2249fc948809c8207007c3089291233d01f60108087003e066403e81030dee09349f389df0517581c9184103849a07b49f381030516146a03ec01f0dee0aec003824d26c607dc105807d1c1e581c76d42bba5364d8c145820b0c2249fc945921e8517277c2494199810e007c02a858d03320dcc1458cbf05ed0666010808703261bdc0f085488043021c01082bb0332007c04380210b3a16cc37b86110fbe4a2c7fe409f8e2e1bdc04f43bd88aa4d321abc1b307390b5e3bc81f8833300840cc42bb8dee3fa20ccc087003e01542c6837305763f44a06824528ca066215dcfd12832080c111ca251f21065e126849d0dee4b5c9b582d7087e0fbc340843a8043065c0104107833606ec9104021803e01542c68021010e041c111941904061bdc0048a2520a5088e08383732319041e00f80550b1a0084043873d020e0ef437b822328324f8465f82032462114c0c483d107aa0af415d853b06ae1552111c6f711ce1bdc11143bd8dee07c68cf8cbf2441041e0108087020e07c400f80550b1a5064101802127c2021c0c482bd0dee00243ee906883e307c415e8e0f0dee04621cec3f72a2107c600481f08447002481b41f180024edc735883f2079041e00f80550b1a021c08382bd1586025a083c021003e0dcc021c00920bd00860438129010e00840838553057a007c02a858d03e2088c0c482fd0406506402142239586463a0f8c08700420af400f80550b1a07c4561804283e3021c0108107057a007c02a858d03260bf41b9839d23de1274968918d24025034a0c822303e10e7615e861303124a2c1018217283246421b9c6f7010d0d4e0a0958885fb11540c483d50406085c2859419055b0e548d44107810e008415e801f00aa163408395971ebe32e40c481871eee080c59681b30c9a17ac9738f7b02b63daa083c2bd020e0ab465c818924fa4682156c2bd0312080c10b94192bfa468a010c021032f021c094c24d03ee0acc9b5407d83020ab40cb402180fa021c00f80550b1a0084094804285331bdc7bf4129a81a0914a3286f700063942083c6f71ee9010e37b8f46804301f4043801f00aa163439e81290086008465f8165297e041c22a83d50006142400c8ee083e31adc1de4021803e01542c68087025200840f8918f232206ec38c919311162f748c441f18e7a11541e883d507ee0a6437b91a7232e27149f9908c804300848c880852312000c75582fd00eb06e4445404388b6085c3368075008d008600f80550b1a021c094873d08aa331c1e883d50a120a640f881b900f6383c0108043056e035c6b042998e9214ec24e92bf07f210e42dc84ff0b1e15c46f0926283e3000c75b82111d5904a604b865b197e059497480031da5025e37b919e80fb01f40948efd003e3c0c12681f726c60c4c1018399012d04a600f80550b1a506465f82031e0e4dcc0c48e4b056e06140d99511279e16b4213851c80fb007c02a858d2b2e01f40ee816520622334abc812920710596af8941882530594819409f84121154ad58189008e0f541e8858f057604a429d87d90a2501f600f80550b1a027c03e8e6f1cd61154a0c8cbf04061bbc739407d810e007c02a858d00fa1b3c65f81b78dee419a03ec087003e01542c681b700fa1274367865b0676503412280690282137c2d48116836f090424792d1112a0596309928b207501f6819904f1a7a3504a06941908aa09141018047008a0f540cd819f03120d4c2cd807d036e0b5c2d3409fa06a32fc830940d28320a64101865b03120adc0c292e70366415c1d0951103f219f427c83730dd9021e00f80550b1a021c04f8fdf02ca32fc7e44165810e059404f8fe103e23f7a177c6530c2e1e4c9608662813f059400f80550b1a027c65f839d0376498465f918324fe56648c284a12549027e0438165003e474402a858d0326027c8c0927f23c657fc3034165810e007c02a858d02ca0bbc7ee8fdf197e3f7c7e485b517ba13747ec44578c9a52ccaac4399aa324e2c94a42ef8c9a0bbc4e783e307310bbe0b2864d010e007c02a858d0326115c8c0833b05de174a22bc4570f262f7468787ab238d115e32f849323c50e66acc93e685df) (ReplayFast.packedGroup 6 0x3b446668e71057a0624055820b1dba0d0c76d42f7803e14fc7588ed11d9e184c94587df1db50a4e083806123720a4c75f83ff057d0a4e75f917f26e6082c8ed80852389041e37b8061020e3ae40dc917927a24edc8df410780c20a4c08382f685fb222c8c242f78dee007c821880b055f007c75e429380c20a4c15786f700420bdc30982fd0a160d540dc93492b5e4f441fb8339073b4a2c8f34355810a491c76142fd8c2639b49b9934d0406082c227929520910bde820850b1d764dcc9a483d5040634148e442af8dee0a4c817850b2bfa491c8c1429380c2007c1aa86f7003e3af4afe8fad23a505462998cd882431f748ed408d8afe0584088406180060154046812105fa018421c808d00aa048417e80610dee0aba030c055011a048417e80f500c2041c0a8868903660a4c15e89cb000233e47c080ab05ed0a4e30887df0fb61cbc834829320d505461f781078dee1f0c323810702a1018602a808d02420bf403086f700aa023409083e105fb0e74241843701ea027c81b82bd05f9120e8dc86af115911062d5851c873b1bdc16b9179041234ec122824f03ea46fc177c31305dd0b5e22a83d50a0656aa090c08d00420b5c1ce812100c110e60008f60824300040108f6d0c264bd47c1824f210a04821f7c0011ea50e7601b83ef073a10de8c6871720a50e7601b839d0e2e082482c92f524ba41aa1ced1970c260e721f7d1b9238a0aee120848f05750b5e046802105ae1bdc15783ef26920004212cf4f010a3d5a1f7c0011dfd0f860008f3e85af0b5c1f786f7006e46d497a83e087df115437b93470412410497a925d20950b5e14a8455268e2352046c01f06aa02341fd801f06aa0fbc046c08d20be1c5c8e7408d811a414438b91b6811b023438b850b157e2a4415b82d723a50fee0008f7487df00042be4355812e45f217bc2f71f05041e2858437020d01860008f4680ab52fc0308055003e163400383cb06aa060445643cba2fe14fc7584355a7a232240dc8ebe80fb0064523929480eb34ec7a8406180ea015400f806123ee46e43978689036654441fb83e707ca147c24d945124050186010806100ea015400f83550796196c33b807d095a3b6a1e5c01f0042015403a806106aa007c010865b00aa01f41e583ef0cb64ec424f43ef89361a241ab83e48797476c229843b2776123c8ee860f04e207f4a4786c124aa1b7c121407d80fa006415b850907de06221aac65b06aa19dc7684355a39e1f8c32d86110e5e0d5491282710f26150ca2843558d1a1a240d99511074210949d193c303f906561ff935280c3015400f858d00c246340c091b880c3007c2c6805500ea0f2c39e8061087206041aa91da83034554344893f032a0604166435588a625241059365282e0f4421e8df51be215541aa849909220fec2ae93ee887312b48d4406180c2109e1d68019062614240fa83ef8c820f52030c3432356126c03083e4879747dc8cf91cf19122524912922306871b5c10842f783120d0c0c342118c9a00643bc85090c6a1a0a03ac211112a084400f858d00ea015417b918d23724ba48aa8653049e480a17bc055003e16349db861325161e2c8d492371912476a108c21100ea01548f78ecf05ee0c2632d867685ef015400f858d05ee4712108c07500aa084418482410002123c1e543e1a2f223847a643cb8c263d8421d845b25164802184c21100aa47ba108d4bf00ea015410883090482000424780850876114c855439d877a3d1a184c01f0b1a015417bd197191248643c987df0ff6485a108c07504220904247800100aa0aee6628f52842b1e2c8d4421180aa471203ac211003e01542c68215241a184c8cf8c8912924edc03a421180aa007c8e740558dee01520ffc209127d041618981ff275e080c12295eb031101f63bc83ad0e060cdc39d820e80eb4a2c9164055803e163402a810500ea01f4a9b800702b74edc762861125163eb48f3407d842249fc8ea407582b608448ea807d00ea3af203ec15b000601f2108c24f03ee510c18983ad23a5056e2b4843f0cc254dc043848f089e46fc0ad86530c1e1e4c8de86c7034f082c99b407da08646dc285862700f9041600f858d00aa008415d801f0b1a015417b8105042215a48da843d08a6069c8e44105803e00842c68055020a0bdc184800906e63d643338ec486e715a40b88eb92b563932184c055003e00842c6800302090bde28b81711d7a0004a868f50820b041415dc2bb276e15a4003830906e605c417b4373801a3932184c5692a1a0bde8e5931526e90aee8e1800708263af419c817123a9041615d810505ee08448da42f7820a194c3b481a725ce4722082c10505ee3ae40b891be85ef15a417b8ec526e61da421e82031a0a479a17bc1711d76184c94587691d85041608291bf0002093c69d8f4c820b15a400095ab02090b0e285904a820b3bfc7a7850b02090aee39e9043236e470c28b82bb02e23af215dc50b00023d4454894f125cd077e30787ee834f15a421f8661091e113c0ad40878ad2021a0ccc39d0f99056e1cd8d9b0bad0416338851f0fe5027661982b72881021e083866107961ffa02ac01f0b1a008402a8087297e06642b487692306193400c92e70a12041c8bd4087a2fa22548e1865b21221f3433b83f71d7a0c0ca8886bd0366069c0ef9501010e3d4202ac01f0b1a)))) (q (q (ReplayFast.packedGroup 6 0x46e41fe935323b6023c0434165805e015454c91d881f700bc02a81e323b10396072802f238a4bcc8ee40e581aa1b4c06a802f03c645fa06ac055005e4762043c33d075a0e2c271402f8dee021c01780070cb603544e78055010e196c33b80a081ab196c02a801f03e2273c760816503ba16348f0960707c6557c8e3402f810e196c4e7802f00aa007c8e891bb01aa03948e38521269e0282072d2b3010d035639e845507aa1424285801923c2085c57d8753153902860508f54810f021c0178055003e039406a86d315322ba4105800d1eae0f8c7ac40d5803e015406a800d1eaa082469d925d03ea091417791e281cb46048be81bb01f645ec29083e909360bf2043c055010e03943698ae90416065c8df91bd17ba12c48da4197805e4f7416a81bb030e2ba49f3824b0416081c1028a990da600843e5819703be00240e441df8f96142c41c83d307ee000475d83391d8907261628d391a6a1fd20cbcf4f1eae2f747ac40e5810e00bc8bc87cb22f6039479f81df001220e481740e595d2085cb039182810f021c017805523760b5c7aa80e5238e14849a780a081cb3d54004861d208e4d2494591e0810f015400f91b722fa474454c8f5102b6002441c9042805f083c0cb802101ca021c003802f003e00340088cbf0612163472681c91cd9083e0728087000e07c20cbc02101ca021c003802f00aa007c8e88ec1001a00440dc8f55208e066c122940d03921632072c20f032e03940dd802f010e1b4c006888b1eb1083e0cb8a9901c9065e07281bb005e021c84480071d52101ca2740e5805e021c07280550042007c8c09095001a3d540cb858d000e3b040dc8d3b048a0bda0cbcafb1a76478412783e323c503960438055003e45f406ad1d1001a2a647a84087805e035404380550f8612c2043c0e5037603540178021003e1fc4043858d0d4a4f7428f82d12636222c84c40e581aa00bc02a91bb05ae3d5400080931d8103560178055003e42448e891b703760ff406a8f510002513c75e40d5a36e0f441e98461072a17da017c0e5005e001c00680d50612393206ac0e5005e001c0cb80d503760c24a8096071d8503560728021005e001c0f88055003e425476081b902ca54042c691e10ad203520f8c01f06123af20cbc3091d7500be07281f1032e00bc7868309068500be010865b00aa096c18484730c3a14c49f994232a3e00bca4e80cf05ca0bac036820f25c607f4a4782211ead096e02a801f23a246dc0ad8f51001220e412d4197803e065c848908f08aa0c2473d8003268e40320cbc0210cb6015400f81970376187429893f32846547c01780cf00da07f41018184832f47448dd8953032e20648f041f18042039402a801f236a471c8e181bb03e23d3c1498ebb197e163415c83e307510ae68e3939523924a4411687f8852700047a741f183e254048e441f1a38607c43bc85590ad231b419d858c81cb0154010801f01ca0a4c16183472c0e003415c90951e1a425c0dd87a8857318742989423099e105424782b906aa1b4c8f38373a6a23b121aad2d123c10d1e8e386d30b3d0b0e84891c323a214c4b03861d082a474c9a88ebc8527039402a917b230203ee006960703761e1479f40e580aa008407d80e500aa007c2858293295e0b0c0cb90951e1a20e41a1c0011cf50b0e28594af00aa471c7a7883900023aea149d0912386065e9ff93f281cb015401080e501f746ec8bc91b5211e133c36991be81cb065c02a8021003e0a4c16180fb002e06e41a180090c3a54c47868531099e547c7ac80e506e605642c640fb8586015400480fb037654c445a4343a38e2a640048f4e858742248bd93f300120fdca5a8f3e8527411c820902f201a133c369904a83bf0f847544197832e007c0ef825b803e410a0cbc01f2086000c75e415b8b763af2093c49b2776491421f83e509c216e42ae85370a461e8c3ce8696820f096c82941058cb6041415a4103aa224e8c1d040ab8c225592030c2c323b90156a5f8061002202ac010805500c2001c08381270206056c0dc944b28ca0914127819d05a233a49db90a682b739c44e5861125163b6a081c53f000e3b3c37d81031dba4b6473e4127820e018400383ca820f1bdc0554103801a104c0ac83470af2333c96385af07b902ae03080ab0206001c75f937328ca082c12791db0d6e4772081c0070206041c3e1815a820f003400381070cce4dcc1058424820f064c0f08eba8207007c003800d024e393c9db820924ba3b52055d17f00c2003479f8107000e02ac0cb87c30205041e00380ab001a3cfc083819783ba065a083cead26ea021424792d11d6902ae00f917c80c3015400f80610156041c29f829285ef06741688ce88527049407a812f0dee3ac404f80091ca104be37b8ed0820f0184083801f1d7246dc8bc9373025e14e2046c8cf011904be9b994650406091412785e5237d041e0558061020e3afc0dc917f001254c47a94107820e0a4c17b809387fe0f9c2808626811b04bc046815900de044404985790d5a051217bc2f706864dcc00487b6868719347079373056e080c2f442f7a2f6002479f82af88aa184c9a64293820e007c0efd17d0012049e3338f50820f0abc08387c30c8e3b140ef8ec2820f3aa475d80850fbe3b0a055c06100aa03d408382930156414c0938ec88157007c17b853f1d62) (q (ReplayFast.packedGroup 6 0x1bcc01084ae820b56ac79b40cb8c4254b499382a70062032c18840a1890a028409382408143121407283190142446c8b1802127f5028607282c1090a0c641f080010ad2005c050861d0ad21bcc08240a1ab560282082c49321de041488e449389264a2c25744938aea1edc369852522c10f8687f914d00424fa218cc0e503be0b0424280010ad21884ae294df07c20c64ad58f588633039400085690962124c18c44b18de6560c257d5ab1eb5124e11e84870926446479384530d964c42249c2eb2b563d5a1f0c5692b560f82242c0e5090a45fc249849f8c26107c12093d90ed5124e072848522fe44540ef91d9093245740dd861d27b2124c8ed44998c421be4a9691db0366124ea8083ee890b039488a81df090a0904247803522ba008498f91de890b03948ee911523b2120c369915c890718740008faa882354c40d9867505050b0600280e52372077c88782c1082246e4972865b0e450b06072910f23720b04208d157075f008439142c183be00d40ef86212b8a03948bc910f237e46e407a91bb29be55240b486f32382560c8de820b0d9607fc99b82c083ff4e9411e84871771039637b8005075e077c000848312a61bd407286132516450c7c281ff2359039637a80e50822450a072c6f501ca12140ff849180424d6a072cf3b1efe03947c24485a1ee07fc8a8448380020b0c37a8425086e07fc21cd583228510de9498f84884b560c9ad40358ce2107c12080352add0ebe00281df084a10e430c92f5075e1bd43c58436887310941d7956d0dea4aec21bd1732462027c91c43af875e2822212c1df01ea1884019825b0aea0c34aa4816902ce109400082a7090e10dc21c848305b224fa241c23d220e46a422986cb0eb62ee221cd13d24620bac8d34437a28248dc17591aa884b448490086f5240a55444a4918c881f232c39141df800a077c20784250b4210e4379843688d34f7c8b044379fca1da4a83843688733f7430e843f0f1612848ed93df23b910de8f583e323d1109620781df084a1bdc37a861d200245dc93591ad0f164f6491c4425881e077c37b86210dea4d3422a841580023e12207c1df073b1dbc50541df8c3a077c1ce840f08221bdc94587692231104630e90f7013e44f494593b72ad9103e30e8021081e1bdc945878b22c1103e010861d25161e2c8b9439d83be18741ce840f0dee4a2c3c59118881f18741eed28b07971e2c89f439d8c3a0f0c0ef83cb24fe15a437b839d0dee3f8c7ef928b1fc2114c365866b0002085c44e439da90a1e2c1ce43cb8796077a1ebc45507dd0f2e30e928b0c3a1e2c9a680012155077e01f802103be08e41d741df87961bdc2b48fd724fe077a1e5c61d1fd24a2c900858b0c3a0f0c8ff84a1254a09141418001036654047b043c3a516096a1d7d16700424482162c20b25d9032613182c5050500d60ed831f0006032401a43a9841a085c87643a788aa273c305934c86ab193ca1b4319a3c20bac88b406b86324d3201ac06b00690c3e32e95b928ea0e2c3cc8a8081e30c3c0784347890a1a121a1c32914810cf6257841728ad0c6e310817d148a05ea184c325148109f6ae386e10b0a09f20b5c16b28ee0ebc21540ed81da033a183c4a124cd099608f82650ba10bf60e2882a85ef4b4422d833100be4e420ead58303a90bbe30d87268107184404142eb8c42279a16cc1ed0f010b5627983d6858b0a6c2db42c38ca255aa0f0c47d03c10afe30a928a8573184c9cc42938be60e9a145c6210ab5096e30a863c8443168c3e0420f88e2354a103c53d0c51081630e841083fb11a420741f18c3e509a010c17f004103b618380ec8097195c025413d827a4dd20f1c6130f41077ea4291be839327fc151419786522a32082c021020a49fc88d824f0b8e3a34000861d1e4e062e1988181a5164462082c09f004204143e19110824f123c42a41058042239207dc49b10ed037622a83cc81770704205939503162bf204fc09f004202ec95991068177027c30e8021222a49fc8a0824f25b242042989423091e02ec890843b08a64a2c89f40bb8c3a008420a80dc80971864263833904e254ac03981fd09f200ac0258518816f131c30c865300421e4c26786c72bde420204fc021013e44ac89083fd07a2114c1e98395227d027e010912b24fe450401088150175023625b9376810f0704a254055a4fe3e0a010c0e500aa007c010802f244100860108087013e03940178055234e503412281050335021e00f858d004203ec072802f00aa38cc04380b7024e48cc001808c810f0154017808701ca0084851944b020b000c18d402181f6027c0728087005e0154010801f20ce469c15e810502cb2b0c2c641059c660414093923304e20f0ca58410585b2041207dc09f01ca00bc02a92152566469a04fc0e5005e015400f9221010e03ec0c08055005e03940b2831b000e47fc04f80011efd05969e8888b246503ee07d80e5005e015444180090cce3dfa07dc0e5010e00bc02a921520ce272c14540e58fee021a06ac0192351023618d888a810f0354043802f03c645fc0dd8a9907de3d4c75f8009001a411441591b8810f039401780550042476484981bb01f645fc0b28f53001a46e41fe80870002023415f8ebe810f015401791d9004203ec8bf81651ea600348dc83fd003e06ec043944f1d7d021e8e791d9001a) (ReplayFast.packedGroup 6 0x188421a81790dea0a2c4f38eda842b10d40bc8eb126b610948d48215231a11f48d381c52a0200347a34215a35210d40bc8eb10c42114ca5491a7276e096439787dd211a0ae4aa3875b0f8e0fdc00481b3258a40da032c065016f0d4c21f408d886a20d4046821521ee441c93591551f7a093c37a9141016e450a10ac08d086a20d40bc820506461bd41ee853f22ee1874945821487bb3a940108ede85f30af48154215944e45ca102c49122a1023621a88350c42085437a82f9220e450c191928b24de0784102913f228215d489e86cb0b323ef4046830d044a05143bd800d0e0e08f416c8ba306ba1d1217cc215086a05e417c86f50c4210d40bc83dd0cbe4a2c14581e104b728140e29531001a096a1eec435106a24fc1d3c00d05b10d264a48eda85f33ac40f091a7081a0af40089036842b188437a821522420f748a142158dea10d441a8193020a1044175821504b645541228283036628ec00482cfab0641b215dd58321510a2e9458ede842b0bac2088435106a3e048aa8245050606cc51d800920d10476619836f18b61cbca20924105720b3c1b3811d01c20bcc2d18114820b1bd4082821505164acc8bb42b3ab0644fa145c6210dea1e2c9ec8621252248e210ad1510c42109410a4105a2ce463456b83ae81433294145402f800a041409391cf222600bc0828127014245f488991cf22b6188437991d72b0607be4f391d2814304140939113239e0284017915a8143028409387d3000e04148e786f323ae196c0724127800e0014093415ba5a6508a093c1050066056c09381ef04a3115495a42498de647920ffc6f3209907be00081ef1e4d056e00091b9222a3d4c0ad917f15320aec8ec415b8002056c15991d882b744547a981bb0c3a00d6a8093d923b500ce0038005074e04141248003006a186401991572052142c9238468806b0924001815b00020e9c082803522ae40a428586f3248e4594b039160806b07b40828621006a5714a6f84730de6104488d9117223a4a2c88c86cb041a07fa124c15b014200041d3810507f612146dd8db71f8243bc79b82092a62062469d81f505f209241288349266a2004379832a890b18640008485077a3c9c17583e31ead12167a68fd705ee0f8c8de43fb82b600041d3810507f6455c7e08f37198e458a1fdc10507f60f0c23944838c424d32239cf2705d61bcc7ab92931eb50fee8878f4d1fae0eac8df415b814216341d3810502b60fea207c6f31fc9056e001800102b6455c79b80392051056e001801702b6039432d840f0de647a420fd3492099103e23991bd035647021fdc001020a45e48a68f3f078718841de43a7820a45748dc8005020a0fbc0829115074e3f7424c848322fd0e9e22a8105222a0e9c8bf82eb0d6a476c5ee91dc874f115408291150142431c1f691dd03be056c8ec884123b50416002800702090ace4a992772ad904160bc82b30dee041489a42b38dee02840bc87d322de47dc89a82b3233e0e9c91286f5244e31cc6bb84b50ef6143a1d3c0011eea082431083c31fea00d491086f50c1a489c32683a687873dd41d5c20926e10e9e4219222856718849644179800e1bdc002817884830acc0fb4179874e0eac0bc800107860f8422a83fb081e44f49698240881f281420f9511036654c21fdca99142d0f8637a8f848787008404f8f2f0482115496943a78dee00141e183a707c22814120895324ee0faa1d3c3ab00020f0c0bc83e10dea3e141d3914287c34d6c1e1c1790dee0014010809f112a441a1d5c3ab075f1bd437b9204875705e437b8021000a44820bcc17907561bdc14e861d0c1a19348b98003205600144e590f6875705e437b861d22a20c66948829d8dea45da0f1c6f722cd05e637b817881cb4b9407241798c4200140bc800103be1bd494681e31e5e44f48a184552aa249fc3269107228244fc2ba82d9090e08f466d41e38c421bd400081e305d63e8c12dc4371f01078e0bc86210dea00041de8f472aa23e120efc6712ade1c4c0f141798c42001437a928d240a194c32d83c30c9a480c8ff92010aea1b2c0009121231a48041058f61090e08f4a02415b845619441d5817881cb05e426283ab09be0a7468083f48143001c05080e503be056c30e86f32522475a0adc1df0142096c8ad801701ca056c8be941d0c3a4a2c8e992f30f2a4752017c17f005e507212dc0a103be096c1d740cb806a032a12dc0a103be46dc18c80011ea2254c8e9825b042e1184a8091d1296e06ccac391d48633077c0508319075f0014889431983be02848be80f502d2424430e80e5236e005c18c8fdb006600d40ad91d523a2082437991d72b06210c8e94319a2fa03d44f391d3084e1bc48eb42c1a20a322489c41df8dee039600380a1239e039437a927f244d0416010948881cb02848fb91cf244a04141fb80e522de1bd4913861d252232248cf40e58142473c37a928d244e19340729222820b02848e7922523ee1bd4913861d25220fc4945919f0ed6488c2ba92210d96001400082d91eea08f424384611771039653d83fa8143001c050409f813e008489e40a181ca028408281df000215a4ad586f325e63d6a0f7c02103dd077e346840e824f0ebc8874105814203948dc83ef2b564bcc2d040a1800a0b0407281df090a028424f800101ea032c2b481052b563c9a082c569020a))) (q (ReplayFast.packedGroup 6 0x14bc1ec9307028901260ac804909da15dc2e6432fa2220b9e37b912a85831bd4888429b8a9e1c720ebc46d1a05038e134932f28d20e5c27881ad0c160f3a056c0ad01c5066632e956a815b02b488a80ad015610940cc87c32225066e32d956a8333007caa890ee82bb197467140fb8c3e0a9c993814112a1033e1348771065e374408a40cd8c221cd4aa240ad88e602ac242865b25d21bdc89a809f19c643da024c15926324b1c0248361067e00541c480ad019902beac580688093056498c92c706c2012419f838b00dd02ae07180af033602ac06791072242420488a80fb25b243da07dc0fb093649641f2913d07ee04d60ed951081f744d488a849f0961033e05580cf08d21bdc07d40cf815e02ac0cd803f019e076c37b819920f5033e37b907b0f96445a055c19b019e44848839115026a42cc0ae91350156441c859812d031709148aa415d8646057492190f682bb187c37a8317228504d60cd80cf2242441c0ae9135026a02ae87b824f09364964055913c826b033c0ae9135015e066c24d9115224204b40f8879703ae0a6c89e83fd0dea34c421d91431f7a11540bb81351e5d05760679115220e057487b801f049e2b3c8a1415d805a02ba067c7c30a8a4dec05780010dee3c9c379911d003e43bc096861f048a062a016c2ed025a07c430f80cf2b8e00b4173815904fd033e17681f1005a0332057c19b015e449c8a080931d3102be2b280af019e0b6c45b40af833602bc160803f02ba44d4749885f20fd05760ae8e9521660ffc21c83e51f7a123c25a90f7003e1b448a144b58c3e44548aa824500e606b403c94d0858302bc0cd84b5223e3a4c2c683ff07ce147c22c90f50582444a25ac4b5216644548aa8c89048a04b487b44b5807e33dc25a86f7215e43bc00f86d1223912d69a7851f07fe116617684e703e102be362819b015e116401f44b1a1ee007c50b44698dee11a2248c57b1ad111660ae91151d2a0ffc1f2848f147a12120aeccf707fe1f3437b907a81630e5c0d640af833602bc05840cf833600fa058c3df019e057424780b11ad21604236805118d2134a058c0b1109e3a6c72b83091d19057651e80e6819f0f7c00a8459147a35a42c084eb09a605742ea8111015a033a22cc0b1090a3a347dc83cb87fe10e2058d10f22520c247dd40af833602bc0588a1d015e02c4a01416f803e1212073d403143902c66b4858102dd02be00a80af091e0fa428f850d015a039c65592c6815f056451e807700fe135412293bd03ee17ec30083130796043c05880af2b8511461228ace8337038c0cd91150f86066c2489112862b01ec033419b800e1bdc88384b121ee124489a8e95049e126c6d18da7001a10ec21f83e907ca07dc0cd8f2f08b211442dc8537063a0c549b444b189624a4c24244b189221bdc89f913509364b440068f2e81c7038c88d44af85da4c6a248c49108e711cc24fc493090b1bd424244218c02108439c954689231244239449985da0b7a248c491223a124e32c8ce289231bcc88a44738c0a10d4234801f08e6121637b914288e710d437a846888cf129ca94404180821a7a0f3c47103ce119c2c385f90bf61aac53c446b880e1d3c1f24469886e444a21cc4a707c910de877801f084b500488a43fb803e0f76379910c8797193c2e4846b089107060e0840707ca066c3498156868f1a541f343358e261cc4a6542b38c3a4fcc29882ed0aad0a2e37b808d811a0784077828b05650c66197813f02210ace07790f700d61bd4aa89142811b03bc035808d0516184c37a929122850a2e04f8a1684b744fc9eb8f2e840b1944116836f066903be10281e101dd085636b83470bad0816077806b0c264f6437a9291075e05e6256923881df03bc29f843502f2064c10a40ef81de01ac30e831881df03bc046806b040a1bd40088e972aa241b2102c61d25222812082c65b25c903be21a81790c3a01ac37a92911dbd023603581ed020901ae21a817900d63a5488380ef011a4484102913d04b61f5c840425b80d6441c07792d90dea450493f9142840b070438785c728963ef48a084cf21010236035808d1e5e115421d848f040a508c840420580d603bc883843502f23a540468f2f08aa52a41e5913c81df01ac87b80ef040a4dd4247808d1e5e1bd421d914308b60aca102c06b0dea450c0359107011a44f47979607227e0b6422d92df296e10f43b387fd228103be035820521ed023603580ef00d610d40bc8e95220e00dc12d90f7017644f4309808d0f1644fc1458fbd00120f2c84086b10a62018a1e5d2d90dea45049db9142851717f4afe914284b70034102c20500d61bd421c420580d6448431083ca80d7096c102806b086a05e41ee828b042a199c3fb81e11efd0a2e79d828b04121c5c81581f5064a20c48bb428b886a05e4752871700220a2a1eec00d04b50b3e565917284b701ac167825b0dea14fcb039176859f01ac102825b0a7e459c8b987df08a652a48b8428ba0563eb4834425b886a05e410ac6f507b90816102806b8c42085414586f500d60b3c32f928b08fa096a167c06b001a0b6455b42bb93ce41a2035c6f507f601ac208843680d7002426282bb059e188415e929300d648121fdc3fb08220bac7c043fb8c4200241fd82bd13ce188490084c500d642921fdc2eb20d10d4ea4284a104a6563c520428b842a) (q (ReplayFast.packedGroup 6 0xb7c2b68329068a1bd41a88f53212600042e294151d7d051e83691df057a0b32095c14702550b7e37a9044828f0bd42b686f524a24772095d23b244e477c191947d1f0a003490282db00023b7a048d3eb00ea00c430f830b28060b7ca51933b2a420b440d986f301221bdc7008dfd213614843f987cd018e051c33089e72a6204aa16fc03100ea187c18586f3027f024437b953723d5024637b91d680ef4fac9ad407580ea4d6c9f5807581ce01d413b933b036601dc003831f2a4204fc16f95310dea0fba03bc07501ce00c4a90807701210b7e8368a3b23bd024630d89e701221bd41f191da81230f8c91c4077a9460b4430d8277125a0b7c006833f074e1484063814100ee01bc2478091068e10fa16fd4a305a24cec13b83a70a420b7a1d3c6f30dee426a16fc0c702820e5a03ac0e7006201d416f800705ea0e9c37a91dd09361bd421d83d723710e9e83691df0e2e105216fc02d00ea00c407382f505be10721bad23b240a0b6c76f42dfaa920e9c37a91dd208a3afc40e849b23b20a141b7843f07d2156428f82df19b2177c1ba43a7a47641b48ef8edf09360af442b80a90fa248d217ad22702c31bd48e740758062039c03a802d027e003417a86f323ae419438b8f7c80eb00c40738161063e1e5c122800105ea1bdc03a41618062058217ac6f70de60bd20b0c16105a20b7a19fc6f3067d05861e78160868f15641ba433f9dae47f442e906482c31bcc0b086f705eb47aca92909a82c33b5c85083a720c900c60188161022d079e37a91c482c30334018c2f526b600c402880ad05ea112430f81e70d462814a728161068e000437a833e83cf001c0f381611409112617a935b0062014417a80ad0c3e1a8c2af83470dea110e4f391da868f48e44a491de85eb4fac17a803100a202b4379861f0dee4794221813f23820bb41fe9339068e0824763844580023d6a221d1e5000e079c763935123d110868df800d1eb10bd69f58051015a187c37b86f30abe01fc8268ec723d20bd416882ed21360e9e290935c86a3082497641e78c9e079a1a6c3a70eb646a2142c615105900c601880518c360142018c03125ba4fec01881758dee4b72028c4c104ee00a4a6a403182a2187c0188001079e00340328051027e28149ad94e502c3020c37a842081073b7c9a8923880a300c4006868d0abe1f240288221010504463e4822119b10146018800d00020f3c346805109661f24ae4876a80a3187caa4844d088e0144236847700520444131816102ea1e6c0d08284806300c40a8c0cd022f471437a921a819b1bdc66a40318062338a036c351091a1122018c44b00ca1a34305864f047a01b400395c5019a1bac0a89549140a4d6c505834d07fa0b64122946b0362377408b80310bb62ebc3488bac869b4d6c1a691db06623d4a19fd1d92372476c5338f5282a301b4003844b019a04fe37b86f32382426c3e591e4822f5524a3581b12af63772066c64f0c161a3403fc1db0fc25442036c60b002a01fcaa480cd09661114221811700da22ec1dc833f022a04fc2d785f914f10336225807f0c9e182c03280cd048a0544502935b069a10868ed83d9a6a23afa1a6c6f51a763e120a8c44b0c1601fc066824500ca1bdc3798f5b1a76461a066d54928d606c44a78ddc80ff0054327860b08961a34aa4842100fe12fc2ed815080ff182c327842100fe1e6c06684472a5e3362066c64f07b203341a6444b8d1a00b601683ce886317ec429809b00e51076556909286c30b2c3834175aa76051439a8642805301cc01481ac822f045c667811108960d843058175067d0dd608b8609022101963468064865f197444942c1897a001c006878c854707f41ec930701c1067e05682c0830317d40b34065865e019401780e7003e18141f9802e80cb039c1978181033e445480f8e8d1f720a8c887850b06ea43fc20e91132a0e12849a490af22320cec0328e44883b142c163888f222d0dd61639117111e444ca838353215d0a8e0c0819f1f72445419780e705520a8c8899507290a128485785590676503412280ae8547196c15142a99f723a3487f82530552128418a800d1e4d0aa688986590547007c94690ee837b188415182a929bd067e19780e7037a188418b826e83030cbc07381810cb6067c88a901f1d1a0dd488792e71072445a1bac0e70cb64b94877801f2226407c88a8895222e00347938afd048a4ebca0683130b1a15a492f419f865e0604073865b25ca06f20c0c32f01ce067c0c08375222a407c74690af21fe43bc00f911327a22154458848f0c264dd4945910f269244621bac181065e039c0dec6f7078e007c87b419f81ce1cf407a8181083a365c6c98e8d21fe43bc12781f727a2067c92e81bd037e0dd41a58808883b039c197959304dd060619780e70c42098420e9115203e43fc8898181221e142c2399247221d060619780e708620602239d5832231060688b862104c2444c0068f2703021b2c234c20d08b619aa218c62104c2444c9ba800d091e3c9c96892932231107619780e70c420984137c6f7078d07561b787c904de0752197c0ad065d0f3e30f815905da10c43a0852a878f023489a43b5a8ae5094a6e40e9845619740bd83b50556099ca5e83c7023e107407440e382b2038a18cc319022d0e26122848f06290b061609132810307f404094570a52) (ReplayFast.packedGroup 6 0x71a060c4930051023e0c482091efe10347284063841e16f407f40518c9e338a019c065228100ae30f830a805300ac014803300a20024310806301ce032c2c6808f01360ca40b0808d28fa3d4a04dd17f011a467a047d227011a477a031c0510c4200ac004802901c10146014802b00a20024031932701f654b2028c0e7005200cc028858d00560024047935b06a21db2047c08f23590146019802900560144058819900060044004809b1416079c30f86f529ca3d4c75f8ccb23b5026e00491ad21ce023e7c28209127e477a019c029011e00cc310802b001200bc04d80c08197032c04dd32701ee54b2019c08f0c4200ac0048033079200a425e809b2acd023e066803301c600aca9086f70006023a07dc00301ef1c2445e8269154e235c6d58181265d038e06686f301c600a409f858c81c700ac001800900661bcc066861f0dee53947ad8ec7199647a2070c4bd2ace004404dc00328ae0ed4a1282850136228c03985d904e613140b34033806600aa05ac9db03e500ce008876e805300ac019802904d2002405a86f9050605ec0d9804901063d4ca8091da816b187c0198029070e02c40158009058654b405a91db036654047a940b5816a00cc01580030012004450583e10dea486c91380cf1dbd02d60cc8029806600ac05a800900520124041917f019310447a94083811a5222024c3c7222900a601580b500060284310800900660d5425e95670092515c1fa852701e200a42bb85cd0216105c03982450192020c048917e81074d6c37a8083246903268838f2f066244fa05ac02b000600cc064802b002202d48e291cf1d7e46e41ff8009237252d47a940cf88aa526205ac0cf006602d2067c033142d0326019802b0022002400180c9238a3afc8dc8f530c3e332ca7291da819300cc02880b1016b00ac00486f5235a2af47c240b1815a44aa019c02b002200cc00180090c42032437c8c712a5a06cc05886f7016a033ca0e86f31d8e3d6c21491e4819f3d34a8091bc816b443c7468f27222610a488b40b1861a1884001800904d202c463880e3019e1dc46198583021a042407885a303f60d9405a40c9805600cc00480c18dee015e379911d230e10447ad4029a772004422382d5252e00a4a67828506de015c05a88f7022900ce0158003019a1bdc015801100661c8c047c6f32136217c76340338c3e0564096874100661174098810f06ba0d8c0fc408180620a1c66c4057826604c4246811f09e60764a6b40338c3e04b40f8874104c607aa018d549050a0dbc179811e805700ac0188057006609a40bd802f0c42032445d86f9070e0c34aa483eb02ce4cba019c02b006209a40bd802f0df20e1c0198081011e47548f5904b1d8a479c8ee91e3107206ac210408f810200ac134803102f60e1c37b808d2449020601580310c4200cc1538269050605ec017816d054207ec086838700ae5524186879b0b8a1be42f68081011e424c8ec91df208a476c75f86cb01b227043a589bc811f02040ff808100ca00ac018803304d20a0c0bd802f03661be437991e51d8e47a441c9501238200347ad4081805600c4134817b00eb0a2c037c6f7291100ce0158031061a09a40bd802f0ee2033c97e8583002a16942d181c2806300ac1c3819f00620664037858d00c64b74019952d0366045c51d91cf0b424942031c2690c16185417f948f00c5015e45e802a806301bc019806f005600c41c3819f00ea0204ab5861f00ae1944a9681b3083a1bd48e291d923b62074a8083ef1d7d020690d90a92ad6187c02b86512a5a48d491c81b3103a540420a8ede80eb0664015406f80560e1c03793fc806300ac0cc803080df00ac06686f70de655ac45e909b0cba14848eb95370b1a015c07d406386820ec41d9842f071a4caa02bc61f2a5a09a41c38771050a076c06792fd1a2210c42c1403184d20e1c994815910a601bc27884cb0be6173c2ea8319011e018a016c0d9018100ae03a803300ea4d6c0168345006201d43108169005600bc41a814d0b8a0bd404691df1d7e1ed48498329282900aeaa48169061a059c050879b097a228c0649457005613ec1c182c1088e04441da402d80ea00b4019c2df20d900b603a935b006201d4050819300ae10d40468033222a3afc0169093010247649a082fd0412282c053c00d1ea5020601880a12a920c343cd847d0239015e03a82f5006201d43108355097a559ca2b852705460c34505808129de0eec2bb80e1021610642768073002a042413180570eea08ec1b687068123476c1ec91d881030fdc554844680eb01d40188081012205340959549061a05a40b38621005e17141a2858d01421bdc9f5856b2a920c343cd802f283a1bcc31091eb1d8e426c06c89e710aa267c4df895d23d2123c34780f70c1a515c4de80a70cde1f9c0e44091812204ae37b81fe81234fac01880a12a920c343cd8081005e01d437b80910de647047638839023a4792048c02f001a1bcc7638f5b04124d0423e91e4810300c431084bd2ace515c2a38081284a05a418680c902aa0b041c1802b088e0ed4a7787c8810300c437980810dee4132040c6f30c42559c25e945705460fdc37b885b238101d601880a100ca4de2024c4bd28ae1884ab38081009100c60188117019a00c6048935b0062024403a861f0616053450e812b29465484168814705ea))))) (q (q (q (ReplayFast.packedGroup 6 0x30404a803101c21bdc9ad86f50c4205f424781df02f6026412280151f0a04448739305020a42a200ac06b03be18840be817b01320964078813302220052078c62102fa12e40bd825d04ce197419e825918660dbc07881450272047a088c17b04ba099c310817d0cba09b41148423023e17e420d829303b204ec65640e180620384074c6f726b5038613680950062038437b8a3500020f8400186f502220004310817d091e05ec122923901d2439c98284c521510446310817d091e05ec1228217254a289483340e18dee5204070806b07c23344a4140e184da28d4310817d091e05ec12292a5140901ae310806a812b0254060c03100e9025623e86210062539437b9483000e07f4006826d0c420254a4080c1235601ac7c140c18c4209b40de94e5001a03047a3875b047a469c03d86cb11d10306006862102f605f4122848f062a0f82035c17b071205f2018c11d00d600c48888fb90182443c070811102ee57f488c4177a226114c2419112822344440708473005e3a34887911708164d4c88940e184da446c03280091e4e09b488d816d08e50306018806b222211cc018806b023a07b488880c122263ee417b8f2701c2042c88d40e180120192060c00704da0aa488d40afa5164722018c03100d60304018806b1fb2047410593710216472a018c06b023a560c01882eb1fc100c6ac1806b023a00c4ab893b701c218840f782eb23ce094ca83858d14820c4c0574031ab0601ac08e803101c30bac8ed4031ab0601ac088811d0c4205dc21a802f01c2279c01891e11d8620e4004904882ef1cf409ec2eb29e2338a088c1e102160474ac1806b0222476c65491dc822304740f68007021604f4168958300d6188418b811105da05dc76191e7212e5214070850500124d748244177841605dc9b891e282ef082c9b883728223474c65491d481c310d401786210f6e279c088406b80d6038417341698942094c22b820326e1038603587af02d21bdc30a806b023a4a2c30a80e082d3042c0c086f702d2124c035811d000200340cc8ecf02ee0064284835323ea0b1c90e41998b1a3b3c2cc893f23ea4874105887b058d060637b849300d64832065c64d019505de1a9921f26a248720b6c253066105a637b806b1eda1bdc035811d02160eac90c416188e235a2035c621023a07b41f986f700d60124ac189e72445056622a84531e61055679482f72249053632c85811ad2564408a41478dca09fa09ec62104fa525208ec11d027a55448bd413d823a188409e8ad722f20fcc8be95830f16460a09ec13d0c4249ba09ec11d15ae0fcc006814708264d9c9ba85d5027a0e8a0a3cf3f000e3aa487f9181038a5404ac19182815f52142508559015d04fe0329024823b554409f811d0b1104feaa883f30b1104ce742831b1cf904c637b905e82571bdc82c411d8dee026a08cc4612951042637b8e84820b096415940a180ca44c2018d1bd1d724d448dd4029805200c4ac180a1005200c43108261020a488c04691da820b00c4014862104c20284024810513ce026a07dd1f7011a46e2050c109005200c4082832d0062042407d84110142002428a40a1806200a431082610232042401780a10dee3b0c84b9049107207548f040a181421cac084c0fb006200a431081090f160414310826105d6136a084c109023a00c4014810501420a2c8bc411d806218844f380fa8213028401880290c4209840e740fb9aaa03ec0848453090600c208cc1690a6212ba084c0a1007d03ee01880290c4209849bd40a1805200c4082862104c2028408480fb011a110c04d40fb8212028401480310c420984082919f244600bc76880fb26a24882084c0a1005200c43108261009102860148031020a02843108261001a1bdc01780fb0212460479f918302863aa2084c02900621884130802f0f6e0424088d1e126823b0a084c2eb006103ee23e803081431bdc05040e380220192050c03101420044032911a806300a40cd8030818b082c33640c1a5264722040c0ad220500ee32680190ef200ec1124031806200a4040803101820312018c0fb018200a430f80312516038a018c0fb016200c48cb861f00524a2c070c9e7242d00c607d80c101c246ac8cf849b021246340188f4707ca0ffc08c403188aa52bc98685090062469a084c61f005200349458f4725a246a2070c0c101f602c407081090221045e30f8203046208dc17493388223043c08b861f0221045e07b92010936187c92c82db246201fc76d411193ce48da087c0f72445038630f802901f602c4060800d25160d340588029021e044430f928b001a3e0400380e11ca24d447bf410f8162043c0144111927e1632087c61f2516004438b82ba821b3324666880e81c747748e291cf23b6126c9688f53001a505c8dc40c584ee4ceca518029018a038a085c61b24dd03ee07d8109a52600a207dc02901f60206329933b294609dcaa495210d7e1e4c37e934b01021df43ae40fb8dee042407d917b01ee472207dc6f70212030407d810b0f864612085c7c301ee479a084c0ad222103ee889917d23a603de30f89e681cf06cc0f840e3875a1de431586bf0e061b6431d40c58c3609dc496933b29461934aa486bf0f260312070c00700220f3c6719549050a0dbc397811f02ee10cc1b381150eae0202062c6db0dfa05dc06240cb8efe) (ReplayFast.packedGroup 6 0x29041d5811080eb55c40068f1700ea4322084c0e100460054084813b1fb63f74a9b8fe30c36042c9ef8fe5058a3f8209dc02302123f74249840e826746fc38a91d48213005407080230266042208fd1b715de46e2084c13b0b422b8475e91d702124bb430f91d504164f7c08f413b821604ec8ea8aef23b904ee1298a41210a0c4c1d6811e8267038401184930c3e53940998139a3d21bcc8ed4133841632a4976953923d5047e8e98aef23b5044600683268213129c129843906864dc42338857210a1a7403483810521038601180e10056057485c41058faa06d2070c023002a03847e4815d1fb63f74a9b80b31fc503860118015020a03848be8aef22fd006e135861b0cb61e4c35f832109de13342e781530e52336400d871c81c3042424e80e10222215c08f8aef23bd047e32d810b251e557c8ec41119d7e3b1ca9b810b1d8904261ef8ebd021249dca644109a39e215c8e8955124ee126498e9090820b008c0ae80a3a2fe338c32c93ea80eb101cabb4023804604140118075002a086c035894901f6028c37b8fe9127e003423140f18caa4ba2051c6270a12006437b8ffc8047005403a80230056028c4a483230b3203c408481f7093a0384577893f048a48e476f923b0406179442b9234821325242cc86f7244a0f8c91140f192921664078849d08762bbc49f844f04064a54085923681e3166437b810b2449028e01580f10056028c04b86f71d620ffc31393530559028e05180f1812e03842ff40a3812e028c0858aef2355028e3a4843913ba54dca4286b50a6e13846f0918d0ac615740088811206e209400682bd0a22495c7a34023802a01d407880230dee434485d8e8503260f2c417882080470054078843500ea042437b81110b320c8c4a4811f07fe189ca4c884f07ce165c25284970a6a04cc15e8513104620a4419881b08ca01ec37a80230ade50d40514133831604ca08fd539240504468c683ff087200d48d5410980ea1bdc75881090b322fb476e40f18022005403a80f102221bdc80b82bd081a438437a957121cd0476253825314824c7434e875500d1044608e86f70dea04448aa8245023e04ce1669541030d047e15e906d021641aa088d0371d2e044208ec4a70b32215c37b8111a34e1bd4ab891ac82130d2475840f1821200d407841098212166467540f18dee3b7206dcce30cb601aa03ac0db002a01d401580f1020b1bdc7d740f1816603c437b90e481e3004437a8109094e0f9442b83ff21b255c486940758dea03c4aa8807481f71bdc72f40f182ba036c00a955101e2004407d849d01663b94427920a81f71bdc91340f188721a3400880f12a6e0dd2078ced707fe47f2072c8570faa3b2206dc6f501b5038624e931e81b70054aa880db1f2e39e40599077094e215c839906d263a126480840db81b6561c0d98a3a81b70af4aa8801501c239947da900b081a401c30a80db1ff254dc80040e1aaa2005430f80db06160af451d81b3035a06bc12282d1056a0bb40708ad905e242b2070d22f0d42428206dc2bd0cba036a018d06b1ce200c483340db831221cc0c34031894e215a00ac0150062109400a8031090900d630d872c802b00c400a803501f102ce32b826b2b0e1f146a881a30401026e1928a268123085c230804480af1bd4066921a806b1bd401a80150062486a01ac0150062033200ac015006a3f74018840e806b00d400a80310122026c02b80b3001a03248e782eb23b6477c310934d089e096408b90930bae065c8ee83530b1902ce37980910062005401a809b00ae475c17591e90c421adc12c8c3306de1cbc62d91eb057214b4a83948502d616342ac80b28193470437991b880af00d400a8031019207b402b40c18de63b1a04dc091006a0054018809b018209b48ee91df0c42279c52091db065212ac23c8c330f11030613691dd07563d4a04dc035002a1bcc21a813c812300d400a809b0182024401780db23b23afc00691b908160714013951b00124112048c6210de60004a7280908183005401a80c10135036e379809a8183030401786f323b23d4c75f81c52a610306310826d0de64774a728253210a476a04dc035002a00c48f2809b1eb600348e091df0002002476388392099026e8f28621013609b48f5816d29ca47a204dc209005e4d047634035802a00c401a80999fca1bcc7ee4035802a00c4a24809b006a026400a80db239e030400680fb07da47743109485269a1ed4229820523b5030600a91cf0c423d4c0f083bd01f5026e01a801501b654548bf40358132005406080db0136473c01a83ed037a4774250800d01f610ec227845323b619441168686806b00bc00a8ebf1ea647640e286210069036e379809881831bcc0ae917e8133005401891df230e026468691d703c247040608f5b00120fb482691eb2692541c8f482050b1903061e191d6813300c400a91df23ca02648eb802f1d8e03047ad83ed23d6521428182c7001a4702060c62102864f648f44099a3ca1884136817b02fa47ac122848f0182334404c40c18cba47947ad80c1238255e476380e5098a433c18d909a818318840be848f02f6091413691eb01b6026695291e8802b1bd400a803100eb1bdc8004015806201d400a803101321bd413686f72475026637a862104a61bdca728095a10a48e200ac031002a01ae37b886c802b)) (q (ReplayFast.packedGroup 6 0xac00d801d002a1bdc7fe95711ff6000401ac3fd14f63bca015c01b006a164a00dc02b17da006a015c0a3002a0184015801b006a007406080c907be531407283e50c2a076cab7831f07ee0e440a38644819308ac06440c1818246da015c0a30036005401a801d00c200ac1ef94c501b603940ed956f063e18541c883e507ee535c37293d904fd03961f283fd23a247643e191e281b746dc8dc9537237d0326155807f8c3e01fa051c01b17da028a05cc5092921028e030801b002a007405c86f70dea028c0648d3107ee0ff409a9233234e05a491a40c9a44a467c91384670d92084203fc2e900fd02e6030801b006a028c37b83af0a9647dc0b49202814757cc00d407f835e074c0d8406180a2006a011c49d25a1006e01a801d002a008c00d806100fe008c00d8015003a018405180b923a6031624e843f0a0a4afa05cc64701ee45f2051c0230036005400e803500c246dc8de80c9023e12743e1802b01ca46fa030c00100c2460c7ab87b70c3e29ba030c61f13ce028a00dc0350046005400e8061003601fe8dc91db0e2a473a00dc01501721bcc1ef807f23a647a43e1801b23cd01fe1ef8647012a187c00d807f23aa53dc8e840b987be46dc064801b016f1f0c8df406180c246e432e87d523b2185463a40618166197437980b70002000c03091e90faa55c48f040618faa02e4548850113ba018205bc0b3237a46fc25380011e9a4c74a8080e7211d008e00a8035003a031401186f70c3e02dc074810f233d008e37a86f701b6187c01180fb0cb21604076872900021efa07dd35b13ce48e2076c65901d9008e37b80fb0caa00040118189056207d48d4811314ce3d1a07dc6f70dea03b432c86a326b6166491d40ed8dee00040118189056207d408994f72355036e900918d1396052a062c035003a00540ae86f50dee0314074861f01b503a6698935f07ee0ff422981352461036e1ef9227003601fc91294f71591031637a86f707be48047048e0d23ee311c1d792bf1a624d7c21f861f003601fc29b85910b72480c20091fe816f48044f3918c8137185403f4043a63a3e6a01ac0070039008e3ad82d92351007600e80351fba010c00e80351fba008c01a801d1fc61f0c00a4023803a00d47ee8fdb0046010e08588688047005400e803500463f7402193a11fae03144344043803a00d47ee802310d200541ef86590b0228f46b4951d091e134c23785f30bba175498e8f9b002203b201ac015013600d400e80430cf6025a021c035008602dc00a809b093a0074011884f1092186c24e8ebf1d524c7473d8a93040601f201ac0b7002a026c24e8043006a007401191b901d2005424e87930196186c98e908f04ea0bb409682ef0e3e1ccc21540b7802a007401a809b016e127442780c1818246fa062caa91ad1010e01a8015003a008c02180c5093a036c07d884f237903ee24e871523720394074c7bd2381039630d884922f2082c549837c81b73ae438a8ec2818b03148f387c323b5031621a8715026603063e191b8811f4ff48ee4035802a007404d803517da4a4c30f93d9011e47748bf875123bd00d600a809b093a007401a861b021649dc060849d0de64fac98e91e90f3e426a01ac0150136127400e8ce3006a196c04780c1a3b64b44053408f8f864ff201ac015003a026c047861f093a1f0c98e803523cd02de75f87c31d89026e00e80430cbe187c67194e529e21bcc8e74043803a010c04d95390129026e67180950cba023c9f593fd0de632a48f4409781823afa04ad41d239d023e8ed91dd195245fa021c01d2aa2042c39e861f19c60c5ca7891d5195245f201ad1850f3e426200ec043003a005401a80fb0dee3fa430f808f1ffe4f7c37b81951ff9023e37b82db1fd100d600e806b006a1bdc9498ffd0022082c1114043812e00742ce801d0dee397c43692932ae23ff49a88ffa806b036c10d401d802a008c00e80350dee127407a8104806b005401180b7003a1cf437b849d01ea10ec21f844f0ab200c401a849d087610fc2c892bf1a6216e429b84e10ae220cc086884f156e082c9004035893a10ec227843f0ab200c439e810b002200d483593b320d100d624e843b087e164415e89cb159a48dc76d8e39021100c6a8c929506264f5200ec0b7002a008c01886f7006a007402180512911010e04a80430caa1bd41d788c51dbd010e91d809b246d00d6949803523ee488c7688ccb1396010c7ba4035aae2160451e8d690cb2123c22780e52462082c062929f03e900c600a80b70dee00c401a801d17da28d200ec4a704a6290418483e500ce0ac476f801d030d00d637b8031011e4b7401a8095a446026c913408f84a60c2404a4031821603a4418928b0c2a003401882bd011d03a607492251dba48dcab89351246503a612990850926488a05bc015004603d404b80b701d21d2424e873d0dee3ac46f0843f08761644084810b235504269228d310b721014201939e816f005424e802301ea02dc37b8105887e10ec2c886f5257e34c476f8e411c7a16e420284e1273d02de24e940d0676091405b8068812f025c037815d01d1038637b9480812f008c2498097281a09aca0c8203030a06cc097934115920afc08140758dee469a011c0e1004604247d3801500563a0403a90c10796433432a810480eb3a047d38075022200d4866411183da) (q (ReplayFast.packedGroup 6 0xc400b8013274a049c0d59349008a45e2093d3491e9904968ed8013274a001452591b88247116c02240fb81f646d2051d1c501463afa08fc24923b10116106936302360cc40fa824b25be19ac023804506b613a419588030f71045e65983d110a24852089cf4708aa467a088c45b296d0416002803081db3ddc7ba8a891e05037607f9294806300c406e80ed00263ae2076c0dd0062004c09240dd81ba00c400980ed236a0e7493f810481db45e41ce91b90222232c32c87c3236d037600986f700620374505918d1ec24bccb0392030f2a480206ec6f70062463401880ed2a720372076c00f006203b406ec6f701ba480a076c6f50dee044c0768653276e185c8f7846b23fd03b68fe92091ed2386470a845b25be0834987833101da011c1a7839f063a091c9da4113875e033e00c8779019d044646592e90b8e46ea084d2e923e104160c98f4d22f246fc12786d5066246ec04291bc81db0b4c0df819c81a30cc422d92d1048a51cc9c840cf8c2e1ca43c985a304420a6c28e404d8c9a18343bc92950196063c31987028063003c0678105006201347368ebb1d7e2244b0380ed26923b0a026c6f71d9e3ac472892f311223b7476892d908aa056c73e4031820a033c0078031009a03448bf889102110346448800f01a23bfc7a98f510a16491cb038f5681a3003cb03927f01a20b5c821889723a503468ed879523b901368bd8f4f01a23d3c8e1800f0099043e9a391c48063041437b8031021e3d1c4489607233e46a422a94a9095a469a087c031020a224401886f7020a043c7ba861d0245043e37b861d2c0e49fc1de92230f2a4892018c6f7020a033c8cb80310cb21bdca9c92e92432171c90a40318dee3db400786f7241a00c422a94a9095a4852086c0e1012d0416067800f020a054403b861d02160944037826d29ca043437980db112e4132086d2dd0f2a476a085c2131eb50346a9c91cb049e0cc48e4855f01a1041637b86f500ae01dc7c2861d025221bc1de806f04da559c96e92d9287900c61e4920d242e56ac00c8559006203fe2f0844081bb093c12085ca819f003c06780dd01fe04147288ed108aa52bc98683d10a123b641fb801905f63b6a082c3ff020a3dd4a4c83d308a6142400c8f80820b0ffca4c845508c20f4c1ca922281ff003c06780dd07be196407f81051d7e33246668e511ce24ba4a9c8ed91dba32c41f2840919661a9496c84950946117c29141058cb2231207fcf471d620ffc07f40dd8dee041406e83ff1c9a39b401c8ebc81bb216c37b904301ba3bfa084d02f1e7e00e48be41058dee0f7c1e486590c1a024c736850b0c223b041d283d281ff0f4c1e8850908c20352067c00f00ee03fc0828f531d7e042406791ce821354e48ee824f0662476c2af8afd23b1041607f80e10dea3e144279499091e113c22a846100de4f1c91c40ff8de61bdc826885d1d8d03ee75d82c7238d03de2b395aa81df09142f240ed805e3af2074c33b0299039e35f814f14e502562038d3080df01bc04a40e58ec6036e37986f723d103468e38ebb0b8e472a065c64d2a1d028605680a0819305fc14540c182fe03ba05ac02921ed028e21a8126802b05fc00a40298052005204dc09b1f7a219c04dc09b014644ac00a90f7016a007c02440b5943a028e00a86030136218406080a300ca4ea2051d403003e0304051865b25ce00bc9d480b50b1a541c06440b58012254c05a40a3803e00bc00880cb003e4dec12b801f0942541c2c6843f0ab21a7418386b50f0e050468795a30145032e00f910b2272449c74c824d03ee4d8c189820315fa0e648a284ad228d032674984d7226d030697994028147028c0ac9100816b0054a0c940d19de293a051c15902a9026e00a809b21ee2874056801f226a4edc04f409ba80649fc056407f803e4dea035c6b7013d018e93b80ac80c3196c12a40438a9e0da201ac779003703fc3668062802b006c01a9115002a500201ac01b090a005600a801b021602b2015c1ff2089007637b83e08037006c0358fdd10d2006c0358fdd006a00ac00e80150086194c030956f26fe1e4c06882e880c3006c0358035003a00540158fdd0086186c3298fdf07fa1f347cd827505c209943c980d080870f7c0308fdb298a01fc7ef8797008501fe1fe930d296a113c2298eeb1fc24f847e481172529018651e8d690b0213acaca806080d7006c0358035003a01fc059861b00361bdc7e8809b2ade4dfc3c982e90196279c7fe409b80fe194c00d87930dee02cc7e883e31ffa069c9a5407f803601ac01a802b0036007400a84930dee3ffc7fa849b00fe3f4404d807d198a045c779407f8192026a030c0030002333a01ac02b0036007400a80351fba0184434807f0f26028c1fb83fd026a3f7a051cfdd1f4e3f6c2b487cd24a63e6c7f082ed003213dc687407f8c360004775928b2ae23f845338fde80c33f744348fe31f4e3f740308fc900fe54dc7ed407f800255c47758fdf04120ff43e680b51f3501860008eeb00063e3c2858a911fc20aac1ac807e806b006c03580610c3600ac00d801d002a00d437b80b31fa2279c2138ffc806b186c37b957125163fec00080351ff9018600d806b0056006c00e801500c2028c37b8ff51fa2109c04d40a38dee3ffc7fa849b013649647fd861527b1026e7fe8453261a026c7fd4061a526) (ReplayFast.packedGroup 6 0x40404740b790d221ba036c0b707920084085806d0d4651f469d8a990652093c8f280f1011d01b6010810b1a760914127808f0caa1304a6a861707c61b0427a806c816f0084037810b08aa4eec986808f023e1f7c39781390bce0da203ac023032610dc011911300b201d40048023015a445480f83c928064d24067911880eb008c0c9843700b2008c793911308aa008c0568075222a0f341fb83fd222e54440d9888a80eb008c212405980b201d401180e10135026601080f880eb0264011805900ea026a055c0df016d01d6010824d28ca01d204cc0590046026c010809880b3016405580e180420e72055c02101f202ac00380e10042023c0b8809681c3170c06ec021012e199c08540ab804202ac06e80df80de1f0c04740dd8042473c8ee80b78e9a477a055c0ab0022008403786f307c641348f4820b26e6025c0918001021502ae1f191db041600849b98075800e025a02cc1ed004644440558057a22a49d43299402808b01d48c040318062047a011c00b004500e60db904680631bdc502402ba3b2471c42e8ec08047008c0188039004600c42af802b001e008c018810500aa0014a9c86f700ae05d407081c1140900ae01180310c9e219400780230062041402a804500550156113801328ea56e41c294e9053e0b2447b40458062064c0118105044e56e4a3a838b000a004c00795390abe01540228281053e0dec22780590a1603ec434930d23c60f2c7604059a38a3afc8ee83cb1fb901162af8227000a004cadc804504be517411583c105921ccc38281910a3a1f0418285f30f221c8202ac0230062041411395b9048a00140098eb915fa46ea01cc64f10c900c60118059000a003c01c80232a720154018865d25d202dc82d90751cea41bc57e87eb0d26213a05bc03900aa008ca9c80310cba4ba405b86f7001e03b478240b7801e0f248248e6d208e412c3f680dc810f013401540558026003c08380398046016402a8013010e0414a5f80390a82037c37b80f3242d015602a8087020a008ca5f953900721bdc91b92310382001476d405580721bdc02a80b7010e0414a5f80f3800a03b6230811681bb1b2c0ab40558072178c043810500721bdca5f80551efe1b2c3f580051ca102de0438105297e004c01c86f70b1647fc0e080051d91021e04380570071021e0438023020a1974974801300721bdc37a83af140a299c91c4087803a00e6011803900b3187463a81048073008c082865d25d2004c05b8105000a004c01c80dd010e008c02c91bf03823ae206ecf551eae3d64365800501b902de7a791c9236a11840874087a3c2476444b91ba808b1974adc84bb04be04b201cd5390047003c01180b7001601140178087007101160078023020a00e40098045009a00e4011800f208204141138013207e03b41f283ff000a39b2076c49d09363e3c41e904a8073003c0118039016f04c48214039801600e2026c6f701ed00e605b802f0072008c026800f020a1bdc07640b78072008c00780f3002600e4011800f0256008c05b803881ef1bd483640b7816e04240828005001e49ec07b4109801e4ac422d800f02121bdc98690668213003c27240f788b64eec82a8ccb1ced03ce37b906881db1bd4a5f906c816f003c95840398016003c0118013207e00e4820802f001e411401886f32566413201cc00f2092114c57c8125208d008e076803900464acc0374039807202dc33980ed8016008c0178030816f002c01180390c2600bc0189291016e03b437b86f502f103b601180390026184c017803125220e7205bc00b004600e4309802f00624a44009810b073a1154256934723b500e60058039004600bc043c953006100e60058023005e00e4026c105009a1bd437b94232566123c91c92d11f09013608292b30dee1bd4070841d010e48d201cc00b004600bc30e860d0062196c085809700260e7422a934729524762011c00b00461cfc009800f016e03b40268039004603dc37b80f281ef004c01180b70072041432d8623021103ce2569216809b02dc01c800f0026008c8da91c52692472400c80ff009902de011801300ae3d3c8da91cd01ee471201cc023016e4a6c01c40ed808a041205bc0b70072008c37b8f6d08aa4854a5480051d9d02de01c80130046150201cc023001e004c8e191b501e64734082804523924d248e240238026003c01180b7020a049c01c804501da1bdc7ba8129244503b601180b7020a049c01c800f0026011437b80ed2442299c91140ed801e03b2096c3b703d20872094c4610249049e05b801300462b4a05bc0230026003c0828039008a474c8db80b71ea1049625483d4816f11849a391ce807301bc011c013001e008c01c8105008a02dc37b86f5073a007422a93bb247502de0078105008a02dc37b83af003a11549868a048073008c009800f00720414022810b08aa4d1ca4c80051d7d03763f58e4c816f089c32586d70bae085427983a2808b089c06e80188073004c01191b9016e003c067839c8047008c37b8105002600e47c0920108aa4eec986923724f648c201cc105002600e422d93bb008a4c3493b84ad2465011693b9202807300e422983d107fa12b47bf403980263d82011c013024a011401c93a50cc2049c0d59349277643048e091bf0676008ca918fd6808b04940098045007346f401c8f56808b)))) (q (q (ReplayFast.packedGroup 6 0x14c413830e826701c40ae805522e611840a241298c2e31d2070c07102ba01548b98217144a457202ac0e100e2057402a80b5026645b2070c07102ba45741ef807100aa02d40ae814c80ab01c40ae8055025101c60ae8071025a0382038c00b0dee054c8ac801322ae3cdc3798155012e4584230949900e1038604d80b902a6049201ac0350249018603080e082170074085415780860eb200fc193003d01ee1ff807b052d055603a916482a71bcc37b861d2841053e26183e6829b49dc01a4139a5d200c2097c61f062e0e7207dcabd1e7503e693f848481e7008c0a88021225502ee05d80b081cf154c01840cb8ac203261658432818700840a840bb8172026a054d27f07b90236046915c814710d401780c9013f3a7c9a8915e812f0064284928b0c2252440a64055801e0152021d5fd008502562148f268087581c9498043026a008c0108861003d01c60028e9e808702549498071008645748ab915f07fa025c09586991e6e002442d9028812f01c4051915680871bdc9498095008635a422780e7261a45c204ad2930046008407d80ad1976025437b801f8046007c04f80f8812b008c09c40438256025c05d86f70152546418993e1001202540389151003207d41019295089e120498693bb01e614748b8804322e902a60048071072a15e42ac809500321de4110851d0a9e154438182b70dee40ac05490870a1a2b8402940a98152026205dc07103c50286a4c8ea4812f025c37b8f3a812f04ac038818303c50256b039293012d00ee01d847b025d01c694981612c0e49fc03880fb025604d404a915d013b1f0c8b14095a52657f403880fb01764a4cb03807101f6014c0b0812b026a1bdc003809480e3581c009929324fe01c441880a1004204d2038c01324fe02b4010928b2bfa4a4c00c83db252a032c1529517018601c4039809d02be09ea0a6c6f722bd052e01186f72051051e0a181458026459a0a1c12b08aa002c79d413d8dea457209dc7d522e1023e0ba808e8273016487f4135812e4562099c26d013904c652a820b0cf104be06586e3007504b693b809c823f047c8b7412ba81645ba094c07522b9049e11c9166824b02b48794123804201da08fc45322e504468b3916d07fa45c2087c023000a3a92084c26d005d041e3a1862129ba13442f987bb2995041694980b682031bfc72d83ff080e3faa07dc0230042026a07cd16f0046008489a40f7802600a2079c54d0a39010635c838f0e220102078c023003d03b603290fa81cf05848b3406b805243b2030c06b0042008c05686170136548c19b865304e2523c41e83df0f261afc07386c70dbe1324121806104f21cdc38f82e5034617bca88406b8042008c05686f700d50386070802300420b9a070c021004610d413740578046026c8a1804b00ae443206fc02303c1015e37b8056812b025475240dd8dee016205cc2712a4602e426086b302c6318a067c6f500b102e6a6a84c10d6609c441e83170eb21b0c039867f09f902760bf8029010a02748ae92b328550276042809d22ba458c8ad87c322b10276042915922c6027405c8e9f019e4584a1f848f0abe215c8af40cf8cba05fc974915f1162101c9c040b9800e027632e808522b2455c04e915d285657f4055c7d522bd027632e92e9010a458c8b0915722b205fc8af83fd14f63cdc0008e9f11620a32042c03502fe021416e8034810b1bdc036c08d22dd00d603680850156027403a95fd006a02e404b403580ea0274afe8034817301d404e80bb0dee459c05c801881771bdc8b8409d810a0274055c6f722dd027604b80750cb64ba404e86f722e6003479d821700220be40c4409d80ea196c37b809c814728bc6b4409da2ce45c41fe917314f63cec365817f08723f1c0eb86e9000210b40f2884b169102660008ea4810b01b403a8085012e026421a817f0dee0064418800d0a1240ac79d82bd24ae059204cc49b01321bdc8b3925922e1026624d86f722ce006428494af07ca3cec1fb93e10605021604280978dee45b2042c65b010a4ba437b917322e2025c0068f3a812f085c0884085a97e1bdc8b9916715f245c203ac6f7053901b637b917480b3015c02c806d00421874a728139041609b492e808e80db01d402b806d00b20084017809703721bcc1e495311eb6002482688391c1e02748f2407580ae01b401080590c3a01d47ee8085239e09b4a7292611c4e06e4502956d1d7d021602c805700da01d47ee83df0c7e028a03ac0210c3a477c186808504da12f4a72956723ba0fc48ed8527049e0cc436893e71ea61a8c03a8a04810b0f7c8e780a3037254c47a9800907be473c0518021037254c41e48e0f056e02ec2d88a0480eb105c1e2406d80ae00841ce800d000e037402bc023222a015c00f940280af008c02b910f00b201b488d806500123c9c889802f1d1a1e54011911908aa4454a549403010a445a036c02300b2445402b910f01360ce41fb806d0012216c80f406d84da444c30c83bd1e4d015e011801100ca015c88d405980b20264011911080b3016403a806d0156008406f80b724c206ec06740df80420384047824f28ca037a070c02129aa113c0009499012d02ae03a8021015601b4070820b07c604e2055c06f0156023a070c02126e6037e000809680db01d40108059021608240369363016d033e08f80f10c22) (q (ReplayFast.packedGroup 6 0x8c1ef83ff0126014405d809b015a44d413883d108aa114c12d4051909e0ffc01a80930c4e0f442cb84d903720f9c013819d0a3e14d42e080d702e602f4168852301a6357a022c51f08b100de02b8045006e008c02886f700a6453201bc045006e01443798065221a4edc885405780a200dc0078544808b014402b8037008a003c004800300d644247928e8b08520fec882404580a200dc02280230a890116022803700d60014005806d00a2015c37b80771d523cfc30f8317085245f2036c05100ae04b481388391d39014601b9107000a00dc883802322a201b403a800b1e8e015c758808108c201448d4408180ae00dc883802322a20f2404040759d62015c0368037220e008c8a883c900ea044c040d499098a00ea03ac0370016441a036c057006e441c01191511d6201b401d861f0252469c163850900ee035418b8af9233d01b601b910700da003c81b406d806e441c0058eb1211a00dc883802322a201b41f9807680db3d1c01b9107004645443108057233e044c21491a729360b4421d933f26b9015e02b8037220e004c8c64057852a01d402b80370152020202bc03700ea01ac036910b0de649fc02b4075804603dcad0406d806e038a029c615025100de0bf80290246005200dc0292a2205241d14015806a05fc00a915122ba02ac036889100e9005637980150c4a055400d96070155006e01a95a0802b006c04c801522ce1bdc070401b806e05fc3798155018604ac00d803b013207840514037803600ec0bf915d00da030c03a401b81320f7c00d4015806a569c0558037002a0f2432f86f70de63cdc0aa800100a604ac22987df0109014e0bf888f013d00de00a817f1e764574055800100da3a949a89171111e01d200ac0370cbe014c0488015025602643ef80a280a700d4ad3846102fe00d41d481f328fa334c33582450e8e1b240aa818905621afc0294099806a569a048c0ab0076118401a813102fe45443798155013204ac98687dd0259005601a81312b4e4dc400a84bd03e6091403980790121027e07880290002029437b809e814b00a4078803522a2459c8b9917126a2082c75280011e762a4454e8189014a000c8154099914a030c01480f1006a03ec057915122e645c40669351013102be37b80f1005200d4057914c81f7030c01480f1024d033679d9173022229ea057c0f1015d027e01a914d013e4582061c89101e200a493f8125018603c401a914d112202aa061c0f1003600d4ad240af82fe00a4055c03b015e030c37b80af0256006c070803b01861bcc0aa865925d202aa00dc03b015e030c09580cd02fe00d437981550cb2003400d92e922c2457c9a880071d3d033601d80af0dee030a00dc4711ad2006c3549294818704ac8ae80c3001a459c37a81550cb24ba409d40c381f64572057c0af22ba01d421a817f01863cec104893f019a1632061c0af22ba01d406180cd80860b3a061d15d086a05fc2c6893f1596080c8b992950032113c23f850907aa459a057c6f700761bcc3e1815524fe458a01dc0af0052030c09a401ba4fe055c3bc803b0035030e05780cd0186440c06e912a81e7147c06940af8026002c07986f71e9e054405780432392008c8ac861f025200148da880d14f502be01180f30dee456430f8151218602bc0a180f30dee470c0058f4f028a046c007904081e7008c8e2815101e6051c86d91c500163db40a284752516485a0a3c023238a03cc8b68129242a0014767815100163db40a1920d028a010c90b845b06023fcc9aa926f0026486437591ef085a121c3658cb118f105160668885232d050e01181510cb20c5c0798ce322b103ce37b861f22d903360a180f3006a008c888803500420332079c0350dee03ca0a1c0f3006904fe0118e8d00423b1a099c0b9011904b601a915280af008c02b914a825300a40e883a10916544497484f905c60ddc16584890319043e49f880d07a503d637081b3292a091418a87a7294d014e02c9162802b0054029408b81ea29ec1cf886b109a1ec4230949907f20ff49c8820d06620a24045937129ea19aa07ac747261d03a61ff83fd1ca5038602c915681430164877409d84de446a046c08d01420272059c0b709ae00c2050c0a10cba4b9c01a8023013603c405b80310e32023a050c08d0cba224c04ec03501e20542046c035004602b432e80f118ea18444e78030810f00d4011813f0042021a02ac0b702a200c408688c9021500d60468013006a0154aa8839c80ab01540468005006a55440864055813a00d405980552aa201bc0a882db011d0276046800b006a0154310929100de0ef4085408d805200d2038c00b1e6d00d6038803500aa04ac37b9277013900d68ae807107be015493b8035002600140a380a122cd021674f94a922bd01c609a815300e204d402a808d025501c609a81530026002c79d80550256049c0a1810f29520abc8b8405580e2057402a8f3b001604b405a405580e2057402a917301c240ac04284610022459a042c07102ba4574038815d01c240ac04280031d490216038815d010a014c07480b500aa2ce48b9408580e2057407480b501720212074c07102ba0384007902a81c301c40ae80e1016a0514038815d01ea42dc8ae803700aa0f24074807481eb01c40ae80e1016a04cc094865d01ea004c8b380051d4a52648b688911126) (ReplayFast.packedGroup 6 0x6cc0048005006e007c01a8039007a142c8ec909310563afa01ec00b1dfd00d6003801d002e006c0029495048a07dc1a58a7d03a200d41ea83d307ee0c44a2b851f091e141c03480670de616442df80fd06f200f4147832b100e201441b87e90ae6505c10f4037a92a091453e81d1001e06cc0048005003e00fc07a8036807f001c002800f001229f40e881b30dee5254122801f1db6083401bc00b006d00e600380f5041a3b6c2858e74806f00dc14c804108161f94a5440379caa3c4c784882b1f0d00d68ec82c71d7d0066a7b800707be10e41e5880d023a3b62004d49b00320ec41df81cd001206a45f6827e8033002c0038005006e0914a4a80350086006403e850904060f4c0878cbc806b525401a4037820a00dc01c805b043201f201cc10b021a187ca7280f5062a01bc24e803a806f001ca4a81f3040601f401ad53f00a900be00e8017003600bc0058035294633d4003861f036209141dc949b001e00dc01c810b0662039201cc61f001e0014064877d062e1cc41b085090a3a168c1e9803f007600e4074403f800e187ca65870b133a1d8201cd4af000e0cc435e403784661e0ca72836101fe3374345953d28cd00d601a82cb0c3e4d541744035805e00d40e88191272e09cc10c933b020500d61768037000a002c1c980350322068401f8701034a05041688039001e0124023841c80931bdc3798047213500e60c881b3001e001401c8005021a003c023c33308661df4398836128da0dc2020c6f71ca100e601c840b018e0b1c012851f0a1201e4039848f24b200ec18880bf299500e60168038807f059c55385f51b5500de01a800b000a06440d08396806b00bc01a9549043100d6176803506da001401b803b0c420cd43814037806e003c01a835f06da002c00287030e0e1c34398851d0be217ec2d1878d0ec2123c427810c806f00d41af836b022a0db400787030e0e1cc4a7740358012002cadf823e805700ac823402f839a187c09b40239db632d476c401f83e6001a00ec0170036007400f8023240200bc01d80070c4246e41d792f30252480c8ff86cb08d2002c7b0402fa372007c1d7861f025200148ff8ec910ae126c93792028047005c00d801d003e00bc37b8007237a002c0118f4d060203447eb402f802e001437b8eb880474e948de401f803e04bc569401f825e46da00ec01b25260e7200dc01b002e008c093401b802e006c00e801f001e052c28580230dee45845488070803f008c0aa801d012e581c01d401d8046055400e80230256007c227811f08aa4a5411a8f3a803f008c0958007004610f421d8559091e4ad401d93bb22ea185c32987930cc6274c363401d800a002c01181551e76001c0118ea50cb24574432803b092242dc49f8ccb2932080c68291728037005c01186f30279005e00380290142005c37b80b4802f00348908007002e44d400d8f2f08aa01641e3803b016210ec986848f227a0074859801f05b244fc2aa808b008d007e0038043073611448a1401d800e24fc8aa820301de0b6200dc00700b2005c1e3803b226a02c40008e9507fe213c247801b26a6007c89f839b008609148aa90b28037001c2428058802f001c0b78058801b0374003400983da001e0048037006a005c010839d001a00dc01a80170036001c75f86770036003401b865123b600d400b81dd014d006e01b8035003600ec00b8021003a023404787c300dd007693b8036801b1bdc0178017006e00d40089277010e0af401086f524722a7c006801c805f005c01b8035002249dc04380210ca24ba4073401b806e00d400b802100460b7400d8083006e00d416e802f0036005c75f81b912a6476ca8080a6803700dc01a80170036037c01b8035004200c401b803500422ba410b895301b5006e01b8017006a003402b4017806e00d4011809b002e00440328133003600ec025809c803700dc01a802300c5005e01b8035004600fc004c009006e00d400b804900a200840868017011a005c020803b003647748e786af07dd006e01a801700a2008400d806e80a300d4011911b1d1a000c0324049806e002400b80350046012404d80ad00760144099802e80a300dc01a8023001222cc024c0350042043400080350042005c086801d011e0234037802f08aa00ec986941300620d5c3444041811a00ba00bc035002e010401086570dee1bd497487f72469010601a8023013602e402080231589010601a802300c2121200bc0350046005c04d91151d1a02e4000911305ae3c9a00bc0350042005c01d8049107a548c05c827104060d7c086806f0002042c22a82d7261a476402081208093012401a80212a7201ba024c017007600d4010865700363f7424e92590271006e01a801b05ae1bcc222401b8de604fa00bc035004204240864009806e005c00d804905ae01ac01a8021002e014401d86f30dee254c06d8009083d01ae01a804900af0084085404980a200ec01a80230136012c00b86f72806446c32d806525ce002404a9116803700dc00b8051007600d400d802100de09b432e889325d202cc9fe401b806e005c01a802300fe00dc01a80232806005e01a8049002e197433b4017806a012401080510076005c011895300de03048ed939526a6491c8ec83f70a12006c9e7404980a200ec01a80230092014401d803500460cbc04d4051806a))) (q (ReplayFast.packedGroup 4 0x187c09480890055002e002801f001e001401d802305a2187c17182ed025203ac005842d022e34c41f283e7092e129428f83d30b2e081c012802d0062009c026831720bd00c66af8d5b0a4500b608683171da1009e14b805d0059009684990451d7e01ec7a9402390b61bdc3e682ed2019007e01d8105003e02dc30f831700160f4431b86f7118d007e02986fe8033002401780170036007400380050032007c1f992f32b0618841718129020e547c38980cb03960a0c1228331077a1af200fd28d0c4204340948031077a0464037864f01c90066005810b2b060fcc00f86f71eae00647a8401f9f023dd400cc45309050026017801d002e006c00c84c514fa002401d81d10366001400f802307fe009c1f380d701e5007e01d8005003e1bdc4068ec10c3e053a00fc00f07fe1bdc42d9047008a4d8200cc017003600740178a7d03a206cc004800f000a00d401d80370032007c049803b018a1bdc75e95391d89007e01d800f000a006408b801f0047002c011401f87fe213c013802507a6129429e805f0b2e007c027862f2146036483340378076040401b86f71f22397c9628fa0806b005c00d801d005e29f40e8800f0366001401a80370dee3fec7c88e5f10563e8201bce591f1e0dfc7ee4035803652541228017003a00bc53e81d1001e) (q (ReplayFast.packedGroup 2 0x3c0678ede8003000400380050016003400786f502161c5c001906c801f1bdc005400d80120084002400b801201640034009801200540024009805205fc002c00500260014008800501ee002407680b524fe08ba004c00700b2003407c8032800b005c00d801d005e002400c800f000a00ec00583fd07fe) (ReplayFast.packedGroup 0 0x2c00480050a7e003400480070002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37809 : (runProg 6 (evenMask 217) (s37809,get4 s37809 0) p37809).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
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
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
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
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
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
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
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
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6189 := (m.poolC false [9, 24] [15] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [63] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6531 := (m.poolC false [24, 60] [63] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 60] [63] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6635 := (m.poolC false [40, 53] [63] 0 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6651 := (m.poolC false [40, 60] [63] 0 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h57 h66 h89 h105 h114 h122 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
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
  have u59 := (R u123 Z2999 123)
  have u129 := (R (R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17) u33 33)
  have u193 := (R u129 Z3317 129)
  have u194 := (R u193 Z3318 193)
  have u195 := (R u129 Z3319 129)
  have u196 := (R u195 Z3320 195)
  have u197 := (R u129 Z3321 129)
  have u198 := (R u197 Z3322 197)
  have u199 := (R u129 Z3323 129)
  have u200 := (R u199 Z3324 199)
  have u132 := (R Z3351 u194 194)
  have u134 := (R Z3372 u194 194)
  have u135 := (R Z3384 u196 196)
  have u138 := (R Z3412 u194 194)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s37809 := ⟨⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z3589,(R Z7157 u105 105),(R u66 (R u65 Z62 65) 66)⟩,⟨(R (R Z1094 u69 69) u81 81),Z5095,(R Z7749 u105 105),(R (R Z1094 u69 69) u81 81)⟩,⟨Z1824,Z5576,Z1824,Z1824⟩,⟨(R u112 Z2481 112),(R Z6531 u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z365,Z4734,(R Z7313 u105 105),Z365⟩,⟨Z1199,Z5202,Z1199,Z1199⟩,⟨Z1970,Z5777,Z1970,Z1970⟩,⟨Z2780,(R Z6782 u89 89),Z2780,Z2780⟩⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),Z4829,Z7502,(R (R (R Z640 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1432 32),Z5309,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u57 Z2086 57),Z6082,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u122 (R (R Z2993 u114 114) u121 121) 122),Z6908,(R u122 (R (R Z2993 u114 114) u121 121) 122),(R u122 (R (R Z2993 u114 114) u121 121) 122)⟩⟩,⟨⟨Z894,Z4971,(R Z7637 u89 89),Z894⟩,⟨(R u32 Z1579 32),Z5434,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2341,Z6326,Z2341,Z2341⟩,⟨(R u122 Z3201 122),(R Z7017 u105 105),(R u122 Z3201 122),(R u122 Z3201 122)⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u132 132),Z3684,Z7209,(R (R (R Z162 u2 2) u3 3) u132 132)⟩,⟨Z1124,Z5119,(R Z7797 u105 105),Z1124⟩,⟨Z1858,Z5616,Z1858,Z1858⟩,⟨(R u113 Z2617 113),(R Z6575 u105 105),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z472,Z4757,Z7376,Z472⟩,⟨(R u96 Z1238 96),Z5232,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1993,Z5862,Z1993,Z1993⟩,⟨Z2816,Z6808,Z2816,Z2816⟩⟩,⟨⟨Z679,Z4864,(R Z7524 u105 105),Z679⟩,⟨Z1482,Z5339,Z1482,Z1482⟩,⟨Z2204,Z6146,Z2204,Z2204⟩,⟨(R u123 (R Z3048 u121 121) 123),Z6945,(R u123 (R Z3048 u121 121) 123),(R u123 (R Z3048 u121 121) 123)⟩⟩,⟨⟨Z967,Z5012,Z7661,Z967⟩,⟨(R u32 Z1632 32),Z5459,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2364 48),Z6370,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7061 u105 105),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),Z3761,(R Z7239 u89 89),(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨Z1146,Z5144,Z1146,Z1146⟩,⟨Z1899,Z5673,Z1899,Z1899⟩,⟨(R Z2675 u114 114),(R Z6651 u105 105),(R Z2675 u114 114),(R Z2675 u114 114)⟩⟩,⟨⟨(R (R (R Z533 u3 3) u9 9) u139 139),Z4783,(R Z7434 u89 89),(R (R (R Z533 u3 3) u9 9) u139 139)⟩,⟨Z1324,Z5260,Z1324,Z1324⟩,⟨Z2019,Z5990,Z2019,Z2019⟩,⟨Z2836,(R Z6833 u89 89),Z2836,Z2836⟩⟩,⟨⟨Z724,Z4911,(R Z7548 u105 105),Z724⟩,⟨(R Z1515 u89 89),Z5372,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2260 48),Z6199,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3108,Z6972,Z3108,Z3108⟩⟩,⟨⟨Z999,Z5053,(R Z7696 u89 89),Z999⟩,⟨(R u96 Z1653 96),Z5483,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2406 48),Z6411,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3399,(R Z7096 u89 89),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z320,Z3864,Z7266,Z320⟩,⟨Z1178,Z5172,Z1178,Z1178⟩,⟨Z1943,Z5720,Z1943,Z1943⟩,⟨Z2748,Z6742,Z2748,Z2748⟩⟩,⟨⟨Z590,Z4805,(R Z7468 u105 105),Z590⟩,⟨Z1394,Z5288,Z1394,Z1394⟩,⟨(R u48 Z2041 48),Z6046,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2876,Z6869,Z2876,Z2876⟩⟩,⟨⟨Z765,Z4935,(R Z7583 u89 89),Z765⟩,⟨(R u96 Z1548 96),Z5398,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2308,Z6270,Z2308,Z2308⟩,⟨(R Z3154 u121 121),(R Z6994 u105 105),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z1036,Z5071,(R Z7718 u89 89),Z1036⟩,⟨Z1770,Z5530,Z1770,Z1770⟩,⟨(R u48 Z2456 48),(R Z6467 u105 105),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3467,(R Z7123 u89 89),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z3614,Z7163,(R u66 (R u65 Z66 65) 66)⟩,⟨Z1101,Z5103,Z7762,Z1101⟩,⟨Z1832,Z5589,Z1832,Z1832⟩,⟨(R u112 Z2487 112),(R Z6541 u105 105),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z377,Z4738,(R Z7332 u89 89),Z377⟩,⟨(R u32 Z1209 32),Z5211,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1974,Z5809,Z1974,Z1974⟩,⟨(R Z2785 u114 114),Z6789,(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨Z648,Z4839,Z7506,Z648⟩,⟨(R u96 Z1446 96),Z5317,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2136,Z6110,Z2136,Z2136⟩,⟨(R u123 Z3030 123),Z6912,(R u123 Z3030 123),(R u123 Z3030 123)⟩⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z4979,Z7643,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1599 96),Z5442,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2345,Z6349,Z2345,Z2345⟩,⟨Z3226,Z7023,Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u66 Z179 66),Z3712,(R Z7216 u89 89),(R u66 Z179 66)⟩,⟨Z1129,Z5129,Z7803,Z1129⟩,⟨Z1865,Z5624,Z1865,Z1865⟩,⟨Z2647,(R Z6602 u105 105),Z2647,Z2647⟩⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z4763,(R Z7382 u105 105),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1245 96),Z5237,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1997,Z5887,Z1997,Z1997⟩,⟨Z2820,(R Z6818 u89 89),Z2820,Z2820⟩⟩,⟨⟨Z694,Z4870,Z7530,Z694⟩,⟨Z1486,Z5345,Z1486,Z1486⟩,⟨Z2224,Z6174,Z2224,Z2224⟩,⟨(R (R Z3075 u58 58) u59 59),Z6949,(R (R Z3075 u58 58) u59 59),(R (R Z3075 u58 58) u59 59)⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5019,(R Z7668 u105 105),(R (R Z983 u67 67) u81 81)⟩,⟨(R u32 Z1638 32),Z5466,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2378 112),Z6378,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7072,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R u66 Z284 66),Z3826,(R Z7243 u89 89),(R u66 Z284 66)⟩,⟨Z1151,Z5151,Z1151,Z1151⟩,⟨(R (R Z1920 u69 69) u97 97),Z5685,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R Z2680 u114 114),Z6698,(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨Z548,Z4790,(R Z7438 u89 89),Z548⟩,⟨(R u122 Z1348 122),Z5264,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨Z2023,(R Z6001 u105 105),Z2023,Z2023⟩,⟨Z2840,(R Z6841 u105 105),Z2840,Z2840⟩⟩,⟨⟨Z738,Z4916,Z7560,Z738⟩,⟨(R u32 Z1520 32),Z5378,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2274 112),Z6210,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3115,Z6978,Z3115,Z3115⟩⟩,⟨⟨Z1015,Z5059,(R Z7700 u89 89),Z1015⟩,⟨Z1712,Z5493,Z1712,Z1712⟩,⟨(R u48 Z2410 48),Z6426,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3436,(R Z7107 u89 89),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z3876,(R Z7273 u105 105),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨Z1186,Z5179,Z1186,Z1186⟩,⟨Z1951,Z5727,Z1951,Z1951⟩,⟨(R (R (R Z2756 u50 50) u53 53) u182 182),Z6751,(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R (R Z2756 u50 50) u53 53) u182 182)⟩⟩,⟨⟨Z611,Z4809,Z7474,Z611⟩,⟨(R u123 Z1404 123),Z5293,(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨(R u48 Z2050 48),(R Z6058 u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2887,Z6889,Z2887,Z2887⟩⟩,⟨⟨Z774,Z4942,Z7591,Z774⟩,⟨(R u96 Z1558 96),Z5411,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2313,Z6290,Z2313,Z2313⟩,⟨Z3166,Z7000,Z3166,Z3166⟩⟩,⟨⟨Z1040,Z5078,(R Z7726 u89 89),Z1040⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),Z5544,(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2466 48),Z6490,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3531,(R Z7130 u105 105),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z3618,Z7187,(R u66 (R u65 Z70 65) 66)⟩,⟨Z1108,Z5107,Z7771,Z1108⟩,⟨Z1846,Z5599,Z1846,Z1846⟩,⟨(R u123 (R u113 Z2603 113) 123),Z6547,(R u123 (R u113 Z2603 113) 123),(R u123 (R u113 Z2603 113) 123)⟩⟩,⟨⟨Z382,Z4743,(R Z7345 u89 89),Z382⟩,⟨(R u32 Z1216 32),Z5220,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1978,Z5826,Z1978,Z1978⟩,⟨Z2796,Z6797,Z2796,Z2796⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4848,(R Z7513 u89 89),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1458 96),Z5321,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2157 u58 58),(R Z6126 u89 89),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u123 Z3034 123),(R Z6925 u105 105),(R u123 Z3034 123),(R u123 Z3034 123)⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z4994,Z7647,(R (R Z931 u81 81) u114 114)⟩,⟨(R u96 Z1603 96),Z5446,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2350 48),Z6354,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R Z3236 u59 59),(R Z7046 u105 105),(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩⟩,⟨⟨⟨(R u66 Z183 66),Z3724,Z7228,(R u66 Z183 66)⟩,⟨Z1137,Z5136,(R Z7818 u105 105),Z1137⟩,⟨Z1869,Z5646,Z1869,Z1869⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),Z6614,(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩⟩,⟨⟨(R u66 Z503 66),Z4773,Z7402,(R u66 Z503 66)⟩,⟨(R u57 Z1261 57),Z5248,(R u57 Z1261 57),(R u57 Z1261 57)⟩,⟨Z2006,Z5954,Z2006,Z2006⟩,⟨Z2827,(R Z6822 u105 105),Z2827,Z2827⟩⟩,⟨⟨Z703,Z4876,Z7535,Z703⟩,⟨Z1501,Z5354,Z1501,Z1501⟩,⟨(R u123 Z2235 123),Z6184,(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨(R u123 (R u122 Z3081 122) 123),Z6954,(R u123 (R u122 Z3081 122) 123),(R u123 (R u122 Z3081 122) 123)⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5034,Z7674,(R (R Z988 u67 67) u81 81)⟩,⟨(R u96 Z1644 96),Z5473,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2388 112),Z6400,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3335,Z7076,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u66 Z291 66),Z3831,Z7249,(R u66 Z291 66)⟩,⟨Z1162,Z5159,Z1162,Z1162⟩,⟨Z1928,Z5692,Z1928,Z1928⟩,⟨(R u113 Z2714 113),(R Z6724 u105 105),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z561 u73 73),Z4794,(R Z7446 u105 105),(R Z561 u73 73)⟩,⟨Z1360,Z5271,Z1360,Z1360⟩,⟨Z2027,Z6010,Z2027,Z2027⟩,⟨Z2864,(R Z6856 u105 105),Z2864,Z2864⟩⟩,⟨⟨Z742,Z4926,(R Z7571 u105 105),Z742⟩,⟨(R u32 Z1530 32),Z5384,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2281 112),Z6238,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u57 Z3124 57),(R Z6984 u89 89),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z1019,Z5063,(R Z7706 u89 89),Z1019⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),Z5512,(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2430 112),(R Z6449 u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3452,(R Z7111 u105 105),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z3880,Z7279,(R (R Z348 u67 67) u69 69)⟩,⟨Z1190,Z5184,Z1190,Z1190⟩,⟨Z1956,Z5744,Z1956,Z1956⟩,⟨Z2763,(R Z6757 u105 105),Z2763,Z2763⟩⟩,⟨⟨Z616,Z4814,Z7491,Z616⟩,⟨(R u32 Z1414 32),Z5299,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2065 112),Z6066,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2892,Z6893,Z2892,Z2892⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4950,(R Z7612 u105 105),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1570,Z5420,Z1570,Z1570⟩,⟨Z2318,(R Z6305 u89 89),Z2318,Z2318⟩,⟨(R Z3180 u58 58),Z7004,(R Z3180 u58 58),(R Z3180 u58 58)⟩⟩,⟨⟨(R (R (R Z1063 u5 5) u17 17) u149 149),Z5083,Z7735,(R (R (R Z1063 u5 5) u17 17) u149 149)⟩,⟨(R (R Z1814 u67 67) u97 97),Z5558,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u112 Z2472 112),(R (R Z6505 u89 89) u105 105),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3540,Z7137,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3672,Z7196,Z158⟩,⟨Z1115,Z5113,(R Z7778 u105 105),Z1115⟩,⟨Z1851,Z5608,Z1851,Z1851⟩,⟨(R u113 Z2613 113),Z6567,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z404,Z4752,(R Z7349 u89 89),Z404⟩,⟨(R u96 Z1229 96),Z5224,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1988,Z5841,Z1988,Z1988⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),Z6802,(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z671,Z4859,(R Z7517 u89 89),Z671⟩,⟨Z1474,Z5331,Z1474,Z1474⟩,⟨(R u122 Z2179 122),Z6138,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u123 Z3044 123),Z6936,(R u123 Z3044 123),(R u123 Z3044 123)⟩⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z5000,Z7654,(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1607 96),Z5454,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2360 48),Z6361,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3252,Z7054,Z3252,Z3252⟩⟩⟩,⟨⟨⟨Z261,Z3741,Z7232,Z261⟩,⟨Z1142,Z5140,(R Z7826 u105 105),Z1142⟩,⟨(R (R (R Z1893 u5 5) u33 33) u165 165),Z5665,(R (R (R Z1893 u5 5) u33 33) u165 165),(R (R (R Z1893 u5 5) u33 33) u165 165)⟩,⟨Z2671,(R Z6635 u105 105),Z2671,Z2671⟩⟩,⟨⟨Z518,Z4777,(R Z7423 u89 89),Z518⟩,⟨Z1309,Z5256,Z1309,Z1309⟩,⟨Z2014,Z5974,Z2014,Z2014⟩,⟨Z2832,(R Z6829 u89 89),Z2832,Z2832⟩⟩,⟨⟨Z716,Z4906,Z7542,Z716⟩,⟨Z1508,Z5362,Z1508,Z1508⟩,⟨(R u48 Z2249 48),(R Z6191 u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u122 Z3092 122),Z6963,(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩,⟨⟨Z992,Z5043,(R (R Z7690 u89 89) u105 105),Z992⟩,⟨(R u96 Z1649 96),Z5477,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2402 48),(R Z6406 u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3393,(R Z7084 u89 89),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z300,Z3860,(R Z7258 u105 105),Z300⟩,⟨Z1169,Z5166,Z1169,Z1169⟩,⟨Z1933,Z5707,Z1933,Z1933⟩,⟨(R u113 Z2724 113),(R Z6737 u89 89),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z567,Z4801,Z7452,Z567⟩,⟨Z1374,Z5280,Z1374,Z1374⟩,⟨(R u48 Z2032 48),Z6034,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2869,(R Z6863 u105 105),Z2869,Z2869⟩⟩,⟨⟨Z761,Z4930,(R Z7579 u89 89),Z761⟩,⟨(R u32 Z1534 32),Z5392,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2295,Z6254,Z2295,Z2295⟩,⟨Z3147,(R Z6988 u89 89),Z3147,Z3147⟩⟩,⟨⟨Z1024,Z5067,(R (R Z7712 u89 89) u105 105),Z1024⟩,⟨(R u66 Z1751 66),Z5522,(R u66 Z1751 66),(R u66 Z1751 66)⟩,⟨(R u112 Z2434 112),Z6458,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3458,(R Z7119 u89 89),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z353,Z3884,(R Z7296 u89 89),Z353⟩,⟨Z1195,Z5196,Z1195,Z1195⟩,⟨Z1960,Z5757,Z1960,Z1960⟩,⟨Z2770,Z6763,Z2770,Z2770⟩⟩,⟨⟨Z622,Z4819,Z7495,Z622⟩,⟨(R u32 Z1424 32),Z5304,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2073 112),(R Z6075 u105 105),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u122 Z2984 122),Z6897,(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4957,(R Z7633 u89 89),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1575 32),Z5424,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2331,Z6314,Z2331,Z2331⟩,⟨(R u122 Z3189 122),Z7011,(R u122 Z3189 122),(R u122 Z3189 122)⟩⟩,⟨⟨Z1070,Z5091,Z7742,Z1070⟩,⟨Z1819,Z5566,Z1819,Z1819⟩,⟨(R u112 Z2477 112),(R Z6514 u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3572,Z7151,Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z3591,Z7158,(R u66 (R u65 Z63 65) 66)⟩,⟨Z1095,Z5097,(R Z7750 u105 105),Z1095⟩,⟨Z1825,Z5583,Z1825,Z1825⟩,⟨(R u112 Z2482 112),Z6534,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z366,Z4735,Z7315,Z366⟩,⟨Z1200,Z5203,Z1200,Z1200⟩,⟨Z1971,Z5778,Z1971,Z1971⟩,⟨(R Z2781 u114 114),Z6784,(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z4831,Z7503,(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1440 96),Z5312,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u57 Z2089 57),Z6086,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u122 (R (R Z2994 u114 114) u121 121) 122),Z6909,(R u122 (R (R Z2994 u114 114) u121 121) 122),(R u122 (R (R Z2994 u114 114) u121 121) 122)⟩⟩,⟨⟨(R (R (R Z904 u2 2) u17 17) u146 146),Z4972,(R Z7638 u89 89),(R (R (R Z904 u2 2) u17 17) u146 146)⟩,⟨(R u32 Z1580 32),Z5435,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R Z2342 u105 105),Z6330,(R Z2342 u105 105),(R Z2342 u105 105)⟩,⟨(R u122 Z3202 122),(R Z7018 u105 105),(R u122 Z3202 122),(R u122 Z3202 122)⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u132 132),Z3707,Z7210,(R (R (R Z163 u2 2) u3 3) u132 132)⟩,⟨Z1125,Z5122,(R Z7798 u105 105),Z1125⟩,⟨Z1860,Z5617,Z1860,Z1860⟩,⟨Z2628,Z6578,Z2628,Z2628⟩⟩,⟨⟨Z475,Z4758,(R Z7377 u105 105),Z475⟩,⟨(R u96 Z1241 96),Z5233,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1994,Z5871,Z1994,Z1994⟩,⟨Z2817,Z6809,Z2817,Z2817⟩⟩,⟨⟨Z680,Z4866,Z7525,Z680⟩,⟨Z1483,Z5340,Z1483,Z1483⟩,⟨(R Z2212 u59 59),Z6150,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨(R u123 (R Z3049 u121 121) 123),Z6946,(R u123 (R Z3049 u121 121) 123),(R u123 (R Z3049 u121 121) 123)⟩⟩,⟨⟨Z969,Z5014,Z7662,Z969⟩,⟨(R u32 Z1633 32),Z5460,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2375 112),(R Z6373 u105 105),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7062,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u134 134),Z3762,(R Z7240 u89 89),(R (R (R Z269 u2 2) u5 5) u134 134)⟩,⟨Z1147,Z5145,Z1147,Z1147⟩,⟨Z1900,Z5679,Z1900,Z1900⟩,⟨(R Z2676 u114 114),Z6658,(R Z2676 u114 114),(R Z2676 u114 114)⟩⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z4785,(R Z7435 u89 89),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨(R Z1329 u58 58),Z5261,(R Z1329 u58 58),(R Z1329 u58 58)⟩,⟨Z2020,Z5991,Z2020,Z2020⟩,⟨Z2837,(R Z6834 u89 89),Z2837,Z2837⟩⟩,⟨⟨Z735,Z4912,(R Z7551 u105 105),Z735⟩,⟨Z1516,Z5373,Z1516,Z1516⟩,⟨(R u48 Z2261 48),Z6202,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3109,Z6973,Z3109,Z3109⟩⟩,⟨⟨Z1001,Z5056,(R Z7697 u89 89),Z1001⟩,⟨(R u96 Z1654 96),Z5487,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2407 48),Z6414,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3432,Z7097,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R (R (R Z321 u3 3) u5 5) u135 135),Z3873,Z7267,(R (R (R Z321 u3 3) u5 5) u135 135)⟩,⟨Z1180,Z5173,Z1180,Z1180⟩,⟨Z1945,Z5723,Z1945,Z1945⟩,⟨Z2749,Z6743,Z2749,Z2749⟩⟩,⟨⟨Z591,Z4806,(R Z7469 u105 105),Z591⟩,⟨(R u123 Z1395 123),Z5290,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨(R u48 Z2045 48),Z6048,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2878,Z6870,Z2878,Z2878⟩⟩,⟨⟨Z768,Z4937,(R Z7584 u89 89),Z768⟩,⟨(R u96 Z1549 96),Z5402,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2310,Z6272,Z2310,Z2310⟩,⟨(R Z3156 u121 121),Z6995,(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨Z1037,Z5072,(R Z7719 u89 89),Z1037⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),Z5531,(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2458 48),Z6470,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3510,(R Z7124 u89 89),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z3615,Z7169,(R u66 (R u65 Z67 65) 66)⟩,⟨Z1102,Z5104,Z7765,Z1102⟩,⟨Z1834,Z5591,Z1834,Z1834⟩,⟨(R u113 Z2511 113),(R Z6542 u105 105),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z378,Z4739,Z7333,Z378⟩,⟨(R u32 Z1210 32),Z5212,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1975,Z5817,Z1975,Z1975⟩,⟨(R Z2786 u114 114),Z6794,(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z654,Z4840,Z7508,Z654⟩,⟨(R u96 Z1450 96),Z5318,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2145,Z6114,Z2145,Z2145⟩,⟨(R u123 Z3031 123),Z6918,(R u123 Z3031 123),(R u123 Z3031 123)⟩⟩,⟨⟨Z920,Z4981,Z7644,Z920⟩,⟨(R u96 Z1600 96),Z5443,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R Z2346 u105 105),Z6350,(R Z2346 u105 105),(R Z2346 u105 105)⟩,⟨(R Z3233 u59 59),Z7027,(R Z3233 u59 59),(R Z3233 u59 59)⟩⟩⟩,⟨⟨⟨(R u66 Z180 66),Z3715,(R Z7220 u105 105),(R u66 Z180 66)⟩,⟨Z1130,Z5131,Z7804,Z1130⟩,⟨Z1866,Z5627,Z1866,Z1866⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),(R Z6603 u105 105),(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z4767,Z7384,(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1247 96),Z5238,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z1999,Z5895,Z1999,Z1999⟩,⟨Z2821,Z6819,Z2821,Z2821⟩⟩,⟨⟨Z695,Z4871,(R Z7532 u105 105),Z695⟩,⟨Z1489,Z5346,Z1489,Z1489⟩,⟨(R u123 Z2225 123),Z6178,(R u123 Z2225 123),(R u123 Z2225 123)⟩,⟨(R Z3077 u59 59),Z6950,(R Z3077 u59 59),(R Z3077 u59 59)⟩⟩,⟨⟨(R Z984 u81 81),Z5020,(R Z7669 u105 105),(R Z984 u81 81)⟩,⟨(R u32 Z1640 32),Z5467,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2385 112),Z6381,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7073,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R u66 Z285 66),Z3827,(R Z7244 u89 89),(R u66 Z285 66)⟩,⟨Z1159,Z5152,Z1159,Z1159⟩,⟨(R (R Z1922 u69 69) u97 97),Z5686,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u113 Z2708 113),Z6714,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z557,Z4791,(R Z7439 u89 89),Z557⟩,⟨(R u122 Z1351 122),Z5265,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨Z2024,(R Z6002 u105 105),Z2024,Z2024⟩,⟨Z2841,Z6842,Z2841,Z2841⟩⟩,⟨⟨Z739,Z4920,Z7563,Z739⟩,⟨(R u32 Z1521 32),Z5381,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2275 112),Z6214,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u57 Z3117 57),Z6981,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z1016,Z5060,(R Z7701 u89 89),Z1016⟩,⟨Z1723,Z5498,Z1723,Z1723⟩,⟨(R u48 Z2411 48),Z6430,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3437,Z7108,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z336,Z3877,(R Z7274 u105 105),Z336⟩,⟨Z1187,Z5181,Z1187,Z1187⟩,⟨Z1953,Z5733,Z1953,Z1953⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),Z6752,(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩⟩,⟨⟨Z612,Z4811,Z7479,Z612⟩,⟨(R u123 Z1405 123),Z5294,(R u123 Z1405 123),(R u123 Z1405 123)⟩,⟨(R u112 Z2058 112),Z6062,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2888,(R Z6890 u89 89),Z2888,Z2888⟩⟩,⟨⟨Z775,Z4943,Z7593,Z775⟩,⟨(R u96 Z1559 96),Z5414,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2314,Z6294,Z2314,Z2314⟩,⟨Z3167,Z7001,Z3167,Z3167⟩⟩,⟨⟨Z1041,Z5079,(R Z7729 u89 89),Z1041⟩,⟨Z1796,Z5550,Z1796,Z1796⟩,⟨(R u48 Z2467 48),(R Z6494 u89 89),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3533,Z7131,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z3619,Z7190,(R u66 (R u65 Z71 65) 66)⟩,⟨Z1112,Z5108,Z7772,Z1112⟩,⟨Z1847,Z5600,Z1847,Z1847⟩,⟨(R u113 Z2604 113),Z6553,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z383,Z4744,(R (R Z7346 u89 89) u105 105),Z383⟩,⟨(R u32 Z1218 32),Z5221,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1981,Z5827,Z1981,Z1981⟩,⟨Z2797,Z6798,Z2797,Z2797⟩⟩,⟨⟨(R Z668 u69 69),Z4850,(R Z7514 u89 89),(R Z668 u69 69)⟩,⟨Z1466,Z5322,Z1466,Z1466⟩,⟨(R Z2159 u58 58),Z6130,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u123 Z3035 123),Z6927,(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩,⟨⟨Z936,Z4995,Z7648,Z936⟩,⟨(R u96 Z1604 96),Z5447,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2351 48),(R Z6357 u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u123 Z3248 123),Z7047,(R u123 Z3248 123),(R u123 Z3248 123)⟩⟩⟩,⟨⟨⟨Z186,Z3733,Z7229,Z186⟩,⟨Z1139,Z5137,(R Z7819 u105 105),Z1139⟩,⟨Z1870,Z5658,Z1870,Z1870⟩,⟨Z2659,(R Z6629 u105 105),Z2659,Z2659⟩⟩,⟨⟨(R u66 Z505 66),Z4774,(R Z7404 u105 105),(R u66 Z505 66)⟩,⟨(R u57 Z1267 57),Z5250,(R u57 Z1267 57),(R u57 Z1267 57)⟩,⟨Z2007,Z5958,Z2007,Z2007⟩,⟨Z2828,Z6823,Z2828,Z2828⟩⟩,⟨⟨Z704,Z4878,Z7538,Z704⟩,⟨Z1502,Z5356,Z1502,Z1502⟩,⟨(R Z2237 u105 105),Z6186,(R Z2237 u105 105),(R Z2237 u105 105)⟩,⟨(R u123 (R u122 Z3082 122) 123),Z6955,(R u123 (R u122 Z3082 122) 123),(R u123 (R u122 Z3082 122) 123)⟩⟩,⟨⟨Z989,Z5035,Z7678,Z989⟩,⟨(R u96 Z1645 96),Z5474,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2389 112),Z6402,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3337,Z7078,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u66 Z292 66),Z3832,(R Z7250 u105 105),(R u66 Z292 66)⟩,⟨Z1164,Z5160,Z1164,Z1164⟩,⟨Z1930,Z5701,Z1930,Z1930⟩,⟨(R u113 Z2718 113),Z6725,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4798,Z7447,(R (R Z562 u67 67) u73 73)⟩,⟨Z1362,Z5272,Z1362,Z1362⟩,⟨Z2028,Z6014,Z2028,Z2028⟩,⟨Z2865,Z6857,Z2865,Z2865⟩⟩,⟨⟨Z747,Z4927,Z7572,Z747⟩,⟨(R u32 Z1531 32),Z5385,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2285 112),Z6242,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3133,(R (R Z6985 u89 89) u105 105),Z3133,Z3133⟩⟩,⟨⟨Z1021,Z5064,(R Z7707 u89 89),Z1021⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z5514,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2431 112),(R Z6450 u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3454,Z7112,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z3881,Z7282,(R (R Z349 u67 67) u69 69)⟩,⟨Z1191,Z5185,Z1191,Z1191⟩,⟨Z1957,Z5745,Z1957,Z1957⟩,⟨Z2764,Z6758,Z2764,Z2764⟩⟩,⟨⟨Z617,Z4816,Z7492,Z617⟩,⟨(R u32 Z1418 32),Z5301,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2067 112),Z6067,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u57 (R u49 Z2910 49) 57),(R Z6894 u105 105),(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4951,(R Z7613 u105 105),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1572,Z5421,Z1572,Z1572⟩,⟨Z2319,(R Z6306 u89 89),Z2319,Z2319⟩,⟨(R Z3181 u58 58),Z7005,(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),Z5087,Z7736,(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R (R Z1815 u67 67) u97 97),Z5559,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u112 Z2473 112),(R (R Z6506 u89 89) u105 105),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3542,(R Z7138 u105 105),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3675,Z7198,Z159⟩,⟨Z1117,Z5114,(R Z7781 u105 105),Z1117⟩,⟨Z1852,Z5609,Z1852,Z1852⟩,⟨(R u113 Z2614 113),Z6570,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z405,Z4753,(R Z7352 u89 89),Z405⟩,⟨(R u96 Z1232 96),Z5228,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1989,Z5846,Z1989,Z1989⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),Z6805,(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z676,Z4860,(R Z7518 u89 89),Z676⟩,⟨Z1476,Z5333,Z1476,Z1476⟩,⟨(R u122 Z2182 122),(R Z6141 u105 105),(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R u123 Z3045 123),Z6937,(R u123 Z3045 123),(R u123 Z3045 123)⟩⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z5001,Z7655,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u32 Z1627 32),Z5456,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2361 48),Z6362,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3261,(R Z7057 u89 89),Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z262,Z3758,Z7233,Z262⟩,⟨Z1143,Z5141,(R Z7829 u105 105),Z1143⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z5666,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2672,(R Z6638 u105 105),Z2672,Z2672⟩⟩,⟨⟨Z519,Z4779,(R Z7427 u105 105),Z519⟩,⟨Z1312,Z5257,Z1312,Z1312⟩,⟨Z2015,Z5978,Z2015,Z2015⟩,⟨Z2833,(R Z6830 u89 89),Z2833,Z2833⟩⟩,⟨⟨Z720,Z4907,Z7545,Z720⟩,⟨Z1512,Z5364,Z1512,Z1512⟩,⟨(R u48 Z2253 48),Z6194,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u122 Z3093 122),(R Z6964 u105 105),(R u122 Z3093 122),(R u122 Z3093 122)⟩⟩,⟨⟨Z993,Z5046,(R Z7691 u89 89),Z993⟩,⟨(R u96 Z1650 96),Z5480,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2403 48),(R Z6407 u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3394,Z7085,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z308,Z3861,Z7260,Z308⟩,⟨Z1173,Z5167,Z1173,Z1173⟩,⟨Z1934,Z5712,Z1934,Z1934⟩,⟨(R u113 Z2725 113),Z6738,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z568,Z4802,(R Z7454 u105 105),Z568⟩,⟨(R Z1382 u59 59),Z5285,(R Z1382 u59 59),(R Z1382 u59 59)⟩,⟨(R u48 Z2035 48),Z6038,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2870,(R Z6864 u105 105),Z2870,Z2870⟩⟩,⟨⟨Z762,Z4931,(R Z7580 u89 89),Z762⟩,⟨(R u32 Z1535 32),Z5395,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2302,(R Z6265 u105 105),Z2302,Z2302⟩,⟨Z3151,(R Z6991 u89 89),Z3151,Z3151⟩⟩,⟨⟨Z1025,Z5068,(R (R Z7713 u89 89) u105 105),Z1025⟩,⟨(R u66 Z1756 66),Z5523,(R u66 Z1756 66),(R u66 Z1756 66)⟩,⟨(R u112 Z2435 112),Z6462,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3460,(R Z7120 u89 89),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z354,Z3885,(R Z7309 u89 89),Z354⟩,⟨Z1196,Z5197,Z1196,Z1196⟩,⟨Z1962,Z5760,Z1962,Z1962⟩,⟨Z2774,(R Z6768 u89 89),Z2774,Z2774⟩⟩,⟨⟨Z628,Z4825,Z7497,Z628⟩,⟨(R u32 Z1425 32),Z5305,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2074 112),(R Z6076 u105 105),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u122 Z2985 122),Z6903,(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4967,(R Z7634 u89 89),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1576 32),Z5430,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2335,Z6318,Z2335,Z2335⟩,⟨(R u122 Z3190 122),Z7012,(R u122 Z3190 122),(R u122 Z3190 122)⟩⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z5092,Z7743,(R (R Z1089 u69 69) u81 81)⟩,⟨Z1820,Z5570,Z1820,Z1820⟩,⟨(R u112 Z2478 112),(R Z6518 u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3575,(R Z7152 u105 105),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z3594,Z7159,(R u66 (R u65 Z64 65) 66)⟩,⟨Z1096,Z5100,(R Z7753 u105 105),Z1096⟩,⟨Z1827,Z5586,Z1827,Z1827⟩,⟨(R u112 Z2483 112),Z6535,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z372,Z4736,Z7316,Z372⟩,⟨Z1201,Z5206,Z1201,Z1201⟩,⟨Z1972,Z5797,Z1972,Z1972⟩,⟨(R Z2782 u114 114),(R Z6786 u105 105),(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z4833,Z7504,(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1444 96),Z5315,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u57 Z2095 57),Z6098,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u122 (R (R Z2996 u114 114) u121 121) 122),(R Z6910 u105 105),(R u122 (R (R Z2996 u114 114) u121 121) 122),(R u122 (R (R Z2996 u114 114) u121 121) 122)⟩⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z4973,(R Z7639 u89 89),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u32 Z1581 32),Z5436,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R Z2343 u105 105),Z6334,(R Z2343 u105 105),(R Z2343 u105 105)⟩,⟨Z3208,(R Z7021 u105 105),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u132 132),Z3708,Z7211,(R (R (R Z164 u2 2) u3 3) u132 132)⟩,⟨Z1127,Z5127,(R Z7799 u105 105),Z1127⟩,⟨Z1863,Z5618,Z1863,Z1863⟩,⟨Z2645,Z6586,Z2645,Z2645⟩⟩,⟨⟨Z478,Z4760,(R Z7378 u105 105),Z478⟩,⟨(R u96 Z1242 96),Z5234,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1995,Z5879,Z1995,Z1995⟩,⟨Z2818,(R Z6811 u105 105),Z2818,Z2818⟩⟩,⟨⟨Z688,Z4867,Z7526,Z688⟩,⟨Z1484,Z5342,Z1484,Z1484⟩,⟨(R Z2214 u59 59),Z6154,(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨(R u123 (R Z3051 u121 121) 123),Z6947,(R u123 (R Z3051 u121 121) 123),(R u123 (R Z3051 u121 121) 123)⟩⟩,⟨⟨Z971,Z5015,Z7663,Z971⟩,⟨(R u32 Z1635 32),Z5464,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u112 Z2376 112),(R Z6374 u105 105),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7064,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z3763,(R (R Z7241 u89 89) u105 105),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨Z1148,Z5146,Z1148,Z1148⟩,⟨Z1911,Z5680,Z1911,Z1911⟩,⟨(R Z2677 u114 114),Z6670,(R Z2677 u114 114),(R Z2677 u114 114)⟩⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z4786,(R Z7436 u89 89),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨(R Z1330 u58 58),Z5262,(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨Z2021,Z5994,Z2021,Z2021⟩,⟨Z2838,(R Z6835 u89 89),Z2838,Z2838⟩⟩,⟨⟨Z736,Z4913,Z7553,Z736⟩,⟨(R Z1517 u89 89),Z5375,(R Z1517 u89 89),(R Z1517 u89 89)⟩,⟨(R u112 Z2269 112),(R Z6205 u105 105),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u57 Z3111 57),Z6974,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z1005,Z5057,(R (R Z7698 u89 89) u105 105),Z1005⟩,⟨(R u96 Z1655 96),Z5488,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2408 48),Z6418,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3433,Z7098,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R (R (R Z322 u3 3) u5 5) u135 135),Z3874,Z7271,(R (R (R Z322 u3 3) u5 5) u135 135)⟩,⟨Z1181,Z5177,Z1181,Z1181⟩,⟨Z1948,Z5724,Z1948,Z1948⟩,⟨Z2750,Z6747,Z2750,Z2750⟩⟩,⟨⟨Z593,Z4807,(R Z7470 u105 105),Z593⟩,⟨(R u123 Z1396 123),Z5291,(R u123 Z1396 123),(R u123 Z1396 123)⟩,⟨(R u48 Z2047 48),Z6050,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2879,Z6880,Z2879,Z2879⟩⟩,⟨⟨Z771,Z4939,(R Z7587 u89 89),Z771⟩,⟨(R u96 Z1556 96),Z5406,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2311,Z6274,Z2311,Z2311⟩,⟨(R Z3157 u121 121),Z6996,(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨Z1038,Z5073,(R Z7722 u89 89),Z1038⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),Z5537,(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2461 48),Z6474,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3512,(R Z7127 u89 89),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z3616,(R Z7177 u89 89),(R u66 (R u65 Z68 65) 66)⟩,⟨Z1105,Z5105,(R Z7769 u105 105),Z1105⟩,⟨Z1840,Z5592,Z1840,Z1840⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121),(R Z6543 u105 105),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121)⟩⟩,⟨⟨Z379,Z4741,(R Z7336 u105 105),Z379⟩,⟨(R u32 Z1212 32),Z5213,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1976,Z5818,Z1976,Z1976⟩,⟨Z2787,(R Z6795 u89 89),Z2787,Z2787⟩⟩,⟨⟨Z660,Z4842,Z7511,Z660⟩,⟨(R u96 Z1452 96),Z5319,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2151,Z6118,Z2151,Z2151⟩,⟨(R u123 Z3032 123),(R Z6921 u89 89),(R u123 Z3032 123),(R u123 Z3032 123)⟩⟩,⟨⟨(R u66 Z923 66),Z4992,(R Z7645 u105 105),(R u66 Z923 66)⟩,⟨(R u96 Z1601 96),Z5444,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R Z2347 u105 105),Z6351,(R Z2347 u105 105),(R Z2347 u105 105)⟩,⟨(R Z3234 u59 59),Z7041,(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩⟩,⟨⟨⟨(R u66 Z181 66),Z3716,Z7221,(R u66 Z181 66)⟩,⟨Z1131,Z5132,Z7808,Z1131⟩,⟨Z1867,Z5631,Z1867,Z1867⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),Z6606,(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩⟩,⟨⟨(R u66 Z496 66),Z4768,Z7394,(R u66 Z496 66)⟩,⟨Z1255,Z5242,Z1255,Z1255⟩,⟨Z2002,Z5907,Z2002,Z2002⟩,⟨Z2822,Z6820,Z2822,Z2822⟩⟩,⟨⟨Z697,Z4874,Z7533,Z697⟩,⟨Z1490,Z5351,Z1490,Z1490⟩,⟨(R u123 Z2232 123),Z6180,(R u123 Z2232 123),(R u123 Z2232 123)⟩,⟨(R Z3078 u58 58),Z6951,(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5030,(R Z7672 u105 105),(R (R Z985 u67 67) u81 81)⟩,⟨(R u32 Z1642 32),Z5469,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2386 112),Z6382,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3331,Z7074,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u66 Z286 66),Z3829,(R Z7247 u89 89),(R u66 Z286 66)⟩,⟨Z1160,Z5157,Z1160,Z1160⟩,⟨(R (R Z1923 u69 69) u97 97),Z5687,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u113 Z2712 113),(R Z6720 u89 89),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4792,(R Z7440 u89 89),(R (R Z559 u67 67) u73 73)⟩,⟨(R u122 Z1353 122),Z5266,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨Z2025,(R Z6003 u105 105),Z2025,Z2025⟩,⟨Z2843,Z6848,Z2843,Z2843⟩⟩,⟨⟨Z740,Z4921,(R Z7567 u89 89),Z740⟩,⟨(R u32 Z1522 32),Z5382,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2279 112),Z6218,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u57 Z3118 57),(R Z6982 u89 89),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z1017,Z5061,(R Z7704 u89 89),Z1017⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),Z5502,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2428 112),Z6434,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3439,Z7109,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z346,Z3878,(R Z7277 u105 105),Z346⟩,⟨Z1188,Z5182,Z1188,Z1188⟩,⟨Z1954,Z5738,Z1954,Z1954⟩,⟨(R (R (R Z2759 u50 50) u53 53) u182 182),(R Z6753 u89 89),(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z2759 u50 50) u53 53) u182 182)⟩⟩,⟨⟨Z613,Z4812,Z7489,Z613⟩,⟨(R u123 Z1406 123),Z5296,(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨(R u112 Z2061 112),Z6063,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2890,Z6891,Z2890,Z2890⟩⟩,⟨⟨Z777,Z4945,(R Z7598 u105 105),Z777⟩,⟨(R u96 Z1560 96),Z5417,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2315,Z6298,Z2315,Z2315⟩,⟨Z3168,(R Z7002 u105 105),Z3168,Z3168⟩⟩,⟨⟨Z1042,Z5080,Z7733,Z1042⟩,⟨Z1797,Z5551,Z1797,Z1797⟩,⟨(R u48 Z2468 48),(R Z6498 u89 89),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3534,Z7132,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),Z3620,(R Z7191 u89 89),(R u66 Z87 66)⟩,⟨Z1113,Z5109,(R Z7776 u105 105),Z1113⟩,⟨Z1848,Z5603,Z1848,Z1848⟩,⟨(R u113 Z2605 113),Z6565,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z401,Z4745,(R Z7347 u89 89),Z401⟩,⟨(R u32 Z1219 32),Z5222,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1983,Z5837,Z1983,Z1983⟩,⟨Z2807,(R Z6799 u105 105),Z2807,Z2807⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4851,(R (R Z7515 u89 89) u105 105),(R (R Z669 u69 69) u73 73)⟩,⟨Z1471,Z5326,Z1471,Z1471⟩,⟨(R Z2162 u58 58),Z6132,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u123 Z3042 123),Z6934,(R u123 Z3042 123),(R u123 Z3042 123)⟩⟩,⟨⟨Z941,Z4996,Z7652,Z941⟩,⟨(R u96 Z1605 96),Z5448,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2352 48),(R Z6358 u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u123 Z3249 123),Z7049,(R u123 Z3249 123),(R u123 Z3249 123)⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3735,Z7230,(R Z192 u67 67)⟩,⟨Z1140,Z5138,(R Z7822 u105 105),Z1140⟩,⟨Z1871,Z5662,Z1871,Z1871⟩,⟨Z2660,(R Z6630 u105 105),Z2660,Z2660⟩⟩,⟨⟨(R Z508 u73 73),Z4775,(R Z7412 u89 89),(R Z508 u73 73)⟩,⟨(R (R (R Z1275 u9 9) u17 17) u153 153),Z5251,(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,⟨Z2009,Z5962,Z2009,Z2009⟩,⟨Z2830,Z6824,Z2830,Z2830⟩⟩,⟨⟨Z705,Z4888,(R Z7539 u105 105),Z705⟩,⟨Z1506,Z5357,Z1506,Z1506⟩,⟨(R u48 Z2243 48),(R Z6189 u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u123 Z3086 123),Z6959,(R u123 Z3086 123),(R u123 Z3086 123)⟩⟩,⟨⟨Z990,Z5036,(R Z7688 u89 89),Z990⟩,⟨(R u96 Z1646 96),Z5475,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2390 112),Z6404,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3339,Z7081,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z293,Z3858,Z7253,Z293⟩,⟨Z1165,Z5163,Z1165,Z1165⟩,⟨Z1931,Z5703,Z1931,Z1931⟩,⟨(R u113 Z2719 113),Z6726,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4799,Z7448,(R (R Z564 u67 67) u73 73)⟩,⟨Z1368,Z5275,Z1368,Z1368⟩,⟨Z2029,Z6026,Z2029,Z2029⟩,⟨Z2866,Z6859,Z2866,Z2866⟩⟩,⟨⟨Z748,Z4928,Z7573,Z748⟩,⟨(R u32 Z1532 32),Z5389,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2286 112),Z6246,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3141,(R Z6986 u89 89),Z3141,Z3141⟩⟩,⟨⟨Z1022,Z5065,(R Z7708 u89 89),Z1022⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),Z5516,(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2432 112),(R Z6451 u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3455,Z7113,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R Z350 u69 69),Z3882,Z7283,(R Z350 u69 69)⟩,⟨Z1192,Z5186,Z1192,Z1192⟩,⟨Z1958,Z5746,Z1958,Z1958⟩,⟨Z2768,Z6759,Z2768,Z2768⟩⟩,⟨⟨Z618,Z4817,Z7493,Z618⟩,⟨(R u32 Z1419 32),Z5302,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2070 112),Z6070,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u57 (R u49 Z2911 49) 57),Z6895,(R u57 (R u49 Z2911 49) 57),(R u57 (R u49 Z2911 49) 57)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4954,(R Z7614 u105 105),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1573 32),Z5422,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2329,(R Z6307 u89 89),Z2329,Z2329⟩,⟨Z3182,(R Z7009 u105 105),Z3182,Z3182⟩⟩,⟨⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),Z5088,Z7737,(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R (R Z1817 u67 67) u97 97),Z5564,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u112 Z2474 112),(R (R Z6507 u89 89) u105 105),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3564,(R Z7145 u105 105),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3677,Z7202,Z160⟩,⟨Z1119,Z5116,Z7783,Z1119⟩,⟨Z1853,Z5610,Z1853,Z1853⟩,⟨(R u123 (R u113 Z2615 113) 123),(R Z6573 u105 105),(R u123 (R u113 Z2615 113) 123),(R u123 (R u113 Z2615 113) 123)⟩⟩,⟨⟨Z459,Z4754,Z7358,Z459⟩,⟨(R u96 Z1235 96),Z5230,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1990,Z5849,Z1990,Z1990⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),Z6806,(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z677,Z4861,(R Z7521 u89 89),Z677⟩,⟨Z1477,Z5335,Z1477,Z1477⟩,⟨(R Z2184 u105 105),(R Z6142 u105 105),(R Z2184 u105 105),(R Z2184 u105 105)⟩,⟨(R u123 (R Z3046 u121 121) 123),(R Z6939 u105 105),(R u123 (R Z3046 u121 121) 123),(R u123 (R Z3046 u121 121) 123)⟩⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z5002,Z7656,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u32 Z1628 32),Z5457,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2362 48),Z6363,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7059,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z263,Z3759,Z7234,Z263⟩,⟨Z1144,Z5142,Z7833,Z1144⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z5670,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2673,(R Z6649 u105 105),Z2673,Z2673⟩⟩,⟨⟨Z522,Z4780,Z7428,Z522⟩,⟨Z1315,Z5258,Z1315,Z1315⟩,⟨Z2016,Z5982,Z2016,Z2016⟩,⟨Z2834,(R Z6831 u89 89),Z2834,Z2834⟩⟩,⟨⟨Z721,Z4909,(R Z7546 u105 105),Z721⟩,⟨(R Z1513 u89 89),Z5365,(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨(R u48 Z2255 48),Z6197,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3105,Z6966,Z3105,Z3105⟩⟩,⟨⟨Z995,Z5047,(R Z7692 u89 89),Z995⟩,⟨(R u96 Z1651 96),Z5481,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2404 48),Z6409,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3395,(R Z7088 u105 105),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z309,Z3862,Z7261,Z309⟩,⟨Z1175,Z5170,Z1175,Z1175⟩,⟨Z1937,Z5717,Z1937,Z1937⟩,⟨(R u113 Z2726 113),Z6740,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z573,Z4803,Z7455,Z573⟩,⟨(R Z1383 u59 59),Z5286,(R Z1383 u59 59),(R Z1383 u59 59)⟩,⟨(R u48 Z2038 48),Z6042,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2872,(R Z6865 u105 105),Z2872,Z2872⟩⟩,⟨⟨Z763,Z4932,(R (R Z7581 u89 89) u105 105),Z763⟩,⟨(R u96 Z1546 96),Z5396,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2304,(R Z6266 u105 105),Z2304,Z2304⟩,⟨(R Z3152 u121 121),Z6992,(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨Z1031,Z5069,(R (R Z7714 u89 89) u105 105),Z1031⟩,⟨(R (R Z1759 u97 97) u114 114),Z5524,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u112 Z2436 112),(R Z6465 u105 105),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3463,(R (R Z7121 u89 89) u105 105),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z356,Z3886,Z7310,Z356⟩,⟨Z1197,Z5198,Z1197,Z1197⟩,⟨Z1967,Z5768,Z1967,Z1967⟩,⟨Z2775,(R Z6772 u105 105),Z2775,Z2775⟩⟩,⟨⟨Z634,Z4826,Z7500,Z634⟩,⟨(R u32 Z1430 32),Z5306,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2076 112),Z6078,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u122 Z2988 122),Z6905,(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4969,(R Z7635 u89 89),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1577 32),Z5431,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2336,(R Z6322 u105 105),Z2336,Z2336⟩,⟨(R u122 Z3191 122),Z7015,(R u122 Z3191 122),(R u122 Z3191 122)⟩⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z5093,Z7747,(R (R Z1091 u69 69) u81 81)⟩,⟨Z1821,Z5571,Z1821,Z1821⟩,⟨(R u112 Z2479 112),(R Z6529 u89 89),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3578,(R Z7153 u105 105),Z3578,Z3578⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z3595,Z7162,(R u66 (R u65 Z65 65) 66)⟩,⟨Z1100,Z5101,Z7755,Z1100⟩,⟨Z1828,Z5588,Z1828,Z1828⟩,⟨(R u112 Z2485 112),Z6538,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z374,Z4737,(R Z7325 u105 105),Z374⟩,⟨(R u32 Z1206 32),Z5209,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1973,Z5801,Z1973,Z1973⟩,⟨(R Z2783 u114 114),Z6787,(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨Z647,Z4837,(R Z7505 u105 105),Z647⟩,⟨(R u96 Z1445 96),Z5316,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),Z6102,(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨(R u122 (R (R Z2997 u114 114) u121 121) 122),Z6911,(R u122 (R (R Z2997 u114 114) u121 121) 122),(R u122 (R (R Z2997 u114 114) u121 121) 122)⟩⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z4975,(R Z7642 u89 89),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u32 Z1582 32),Z5438,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R Z2344 u105 105),Z6346,(R Z2344 u105 105),(R Z2344 u105 105)⟩,⟨Z3211,Z7022,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u132 132),Z3710,Z7215,(R (R (R Z165 u2 2) u3 3) u132 132)⟩,⟨Z1128,Z5128,(R Z7802 u105 105),Z1128⟩,⟨Z1864,Z5620,Z1864,Z1864⟩,⟨Z2646,Z6598,Z2646,Z2646⟩⟩,⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),Z4762,(R Z7379 u105 105),(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1244 96),Z5236,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1996,Z5883,Z1996,Z1996⟩,⟨Z2819,Z6812,Z2819,Z2819⟩⟩,⟨⟨Z693,Z4868,Z7527,Z693⟩,⟨Z1485,Z5343,Z1485,Z1485⟩,⟨(R u123 Z2223 123),Z6166,(R u123 Z2223 123),(R u123 Z2223 123)⟩,⟨Z3052,(R Z6948 u89 89),Z3052,Z3052⟩⟩,⟨⟨Z980,Z5016,(R Z7667 u105 105),Z980⟩,⟨(R u32 Z1636 32),Z5465,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2377 112),(R Z6375 u105 105),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7071 u89 89),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z3764,(R Z7242 u89 89),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨Z1149,Z5147,Z1149,Z1149⟩,⟨(R (R Z1919 u69 69) u97 97),Z5681,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R Z2678 u114 114),Z6686,(R Z2678 u114 114),(R Z2678 u114 114)⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z4789,(R (R Z7437 u89 89) u105 105),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨(R Z1333 u58 58),Z5263,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨Z2022,Z5998,Z2022,Z2022⟩,⟨Z2839,(R Z6838 u89 89),Z2839,Z2839⟩⟩,⟨⟨Z737,Z4915,Z7557,Z737⟩,⟨(R Z1518 u89 89),Z5376,(R Z1518 u89 89),(R Z1518 u89 89)⟩,⟨(R u112 Z2273 112),(R Z6206 u105 105),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u57 Z3112 57),(R Z6975 u105 105),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z1010,Z5058,(R Z7699 u89 89),Z1010⟩,⟨(R u96 Z1658 96),Z5489,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2409 48),(R Z6422 u105 105),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3434,(R Z7100 u105 105),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),Z3875,(R Z7272 u105 105),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨Z1185,Z5178,Z1185,Z1185⟩,⟨Z1950,Z5725,Z1950,Z1950⟩,⟨(R (R (R Z2755 u50 50) u53 53) u182 182),Z6750,(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R (R Z2755 u50 50) u53 53) u182 182)⟩⟩,⟨⟨Z595,Z4808,(R Z7473 u105 105),Z595⟩,⟨Z1403,Z5292,Z1403,Z1403⟩,⟨(R u48 Z2048 48),Z6054,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2882,Z6887,Z2882,Z2882⟩⟩,⟨⟨Z773,Z4940,(R Z7590 u105 105),Z773⟩,⟨(R u96 Z1557 96),Z5407,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2312,Z6278,Z2312,Z2312⟩,⟨Z3158,Z6997,Z3158,Z3158⟩⟩,⟨⟨Z1039,Z5077,(R Z7723 u89 89),Z1039⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),Z5542,(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2462 48),Z6478,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3528,Z7129,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z3617,Z7184,(R u66 (R u65 Z69 65) 66)⟩,⟨Z1107,Z5106,Z7770,Z1107⟩,⟨Z1845,Z5597,Z1845,Z1845⟩,⟨(R u113 Z2602 113),Z6546,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z380,Z4742,(R Z7343 u89 89),Z380⟩,⟨(R u32 Z1215 32),Z5217,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1977,Z5822,Z1977,Z1977⟩,⟨Z2795,Z6796,Z2795,Z2795⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4847,(R Z7512 u89 89),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1456 96),Z5320,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2154,Z6122,Z2154,Z2154⟩,⟨(R u123 Z3033 123),Z6922,(R u123 Z3033 123),(R u123 Z3033 123)⟩⟩,⟨⟨(R u66 Z926 66),Z4993,Z7646,(R u66 Z926 66)⟩,⟨(R u96 Z1602 96),Z5445,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2349 48),Z6353,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3235,(R Z7042 u89 89),Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u66 Z182 66),Z3719,(R Z7227 u89 89),(R u66 Z182 66)⟩,⟨Z1134,Z5133,Z7814,Z1134⟩,⟨Z1868,Z5637,Z1868,Z1868⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),Z6610,(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩⟩,⟨⟨(R u66 Z502 66),Z4769,(R Z7400 u89 89),(R u66 Z502 66)⟩,⟨(R u57 Z1258 57),Z5247,(R u57 Z1258 57),(R u57 Z1258 57)⟩,⟨Z2004,Z5951,Z2004,Z2004⟩,⟨Z2823,Z6821,Z2823,Z2823⟩⟩,⟨⟨Z702,Z4875,Z7534,Z702⟩,⟨Z1500,Z5353,Z1500,Z1500⟩,⟨Z2233,Z6182,Z2233,Z2233⟩,⟨(R u123 (R u122 Z3080 122) 123),(R Z6952 u105 105),(R u123 (R u122 Z3080 122) 123),(R u123 (R u122 Z3080 122) 123)⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z5032,Z7673,(R (R Z986 u67 67) u81 81)⟩,⟨(R u96 Z1643 96),Z5472,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2387 112),Z6398,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3333,(R Z7075 u105 105),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z289,Z3830,Z7248,Z289⟩,⟨Z1161,Z5158,Z1161,Z1161⟩,⟨Z1924,Z5691,Z1924,Z1924⟩,⟨(R u113 Z2713 113),Z6723,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4793,(R Z7443 u89 89),(R (R Z560 u67 67) u73 73)⟩,⟨(R Z1354 u89 89),Z5267,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2026,Z6006,Z2026,Z2026⟩,⟨Z2844,(R Z6849 u105 105),Z2844,Z2844⟩⟩,⟨⟨Z741,Z4923,Z7568,Z741⟩,⟨(R u32 Z1523 32),Z5383,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2280 112),Z6230,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3121,(R Z6983 u89 89),Z3121,Z3121⟩⟩,⟨⟨Z1018,Z5062,(R (R Z7705 u89 89) u105 105),Z1018⟩,⟨(R (R (R Z1734 u2 2) u33 33) u162 162),Z5511,(R (R (R Z1734 u2 2) u33 33) u162 162),(R (R (R Z1734 u2 2) u33 33) u162 162)⟩,⟨(R u112 Z2429 112),Z6446,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3451,Z7110,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z3879,Z7278,(R (R Z347 u67 67) u69 69)⟩,⟨Z1189,Z5183,Z1189,Z1189⟩,⟨Z1955,Z5743,Z1955,Z1955⟩,⟨Z2762,Z6754,Z2762,Z2762⟩⟩,⟨⟨Z614,Z4813,(R Z7490 u89 89),Z614⟩,⟨(R Z1407 u89 89),Z5298,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u112 Z2064 112),Z6064,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2891,Z6892,Z2891,Z2891⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4946,(R Z7605 u105 105),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1561 96),Z5419,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2316,Z6302,Z2316,Z2316⟩,⟨(R Z3179 u58 58),Z7003,(R Z3179 u58 58),(R Z3179 u58 58)⟩⟩,⟨⟨Z1044,Z5082,(R Z7734 u105 105),Z1044⟩,⟨(R (R Z1813 u67 67) u97 97),Z5552,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u48 Z2471 48),(R Z6502 u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3536,Z7133,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3656,(R Z7195 u105 105),Z141⟩,⟨Z1114,Z5110,(R Z7777 u105 105),Z1114⟩,⟨Z1850,Z5607,Z1850,Z1850⟩,⟨(R u123 (R u113 Z2612 113) 123),Z6566,(R u123 (R u113 Z2612 113) 123),(R u123 (R u113 Z2612 113) 123)⟩⟩,⟨⟨Z403,Z4751,(R Z7348 u89 89),Z403⟩,⟨(R u32 Z1221 32),Z5223,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1984,Z5839,Z1984,Z1984⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),Z6800,(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4854,(R Z7516 u89 89),(R (R Z670 u69 69) u73 73)⟩,⟨Z1472,Z5328,Z1472,Z1472⟩,⟨(R u122 Z2176 122),Z6134,(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨(R u123 Z3043 123),(R Z6935 u89 89),(R u123 Z3043 123),(R u123 Z3043 123)⟩⟩,⟨⟨(R (R (R Z957 u3 3) u17 17) u147 147),Z4998,(R Z7653 u105 105),(R (R (R Z957 u3 3) u17 17) u147 147)⟩,⟨(R u96 Z1606 96),Z5453,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2359 48),(R Z6359 u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u123 Z3250 123),Z7052,(R u123 Z3250 123),(R u123 Z3250 123)⟩⟩⟩,⟨⟨⟨Z247,Z3739,(R Z7231 u105 105),Z247⟩,⟨Z1141,Z5139,(R Z7823 u105 105),Z1141⟩,⟨Z1873,Z5663,Z1873,Z1873⟩,⟨Z2664,(R Z6634 u105 105),Z2664,Z2664⟩⟩,⟨⟨Z512,Z4776,(R Z7416 u105 105),Z512⟩,⟨Z1307,Z5253,Z1307,Z1307⟩,⟨Z2010,Z5970,Z2010,Z2010⟩,⟨Z2831,Z6825,Z2831,Z2831⟩⟩,⟨⟨Z706,Z4904,Z7540,Z706⟩,⟨Z1507,Z5361,Z1507,Z1507⟩,⟨(R u48 Z2247 48),(R Z6190 u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u123 Z3087 123),(R Z6960 u89 89),(R u123 Z3087 123),(R u123 Z3087 123)⟩⟩,⟨⟨Z991,Z5041,(R Z7689 u89 89),Z991⟩,⟨(R u96 Z1648 96),Z5476,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2401,(R Z6405 u89 89),Z2401,Z2401⟩,⟨Z3392,Z7083,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3859,Z7257,(R Z297 u69 69)⟩,⟨Z1167,Z5164,Z1167,Z1167⟩,⟨Z1932,Z5704,Z1932,Z1932⟩,⟨(R u113 Z2720 113),Z6734,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z565,Z4800,Z7449,Z565⟩,⟨Z1371,Z5277,Z1371,Z1371⟩,⟨Z2030,Z6030,Z2030,Z2030⟩,⟨Z2867,Z6862,Z2867,Z2867⟩⟩,⟨⟨Z749,Z4929,(R Z7578 u89 89),Z749⟩,⟨(R u32 Z1533 32),Z5390,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2287 112),(R Z6250 u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3145,(R Z6987 u89 89),Z3145,Z3145⟩⟩,⟨⟨Z1023,Z5066,(R Z7711 u89 89),Z1023⟩,⟨Z1749,Z5520,Z1749,Z1749⟩,⟨(R u112 Z2433 112),Z6454,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3456,(R Z7118 u89 89),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z3883,Z7289,(R (R Z352 u67 67) u69 69)⟩,⟨Z1193,Z5192,Z1193,Z1193⟩,⟨Z1959,Z5754,Z1959,Z1959⟩,⟨Z2769,Z6760,Z2769,Z2769⟩⟩,⟨⟨Z621,Z4818,(R Z7494 u105 105),Z621⟩,⟨(R u32 Z1420 32),Z5303,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2071 112),(R Z6074 u105 105),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u57 (R u49 Z2913 49) 57),Z6896,(R u57 (R u49 Z2913 49) 57),(R u57 (R u49 Z2913 49) 57)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4956,(R Z7617 u105 105),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1574 32),Z5423,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2330,Z6310,Z2330,Z2330⟩,⟨(R Z3184 u58 58),Z7010,(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),Z5089,(R Z7741 u105 105),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1818,Z5565,Z1818,Z1818⟩,⟨(R u112 Z2476 112),(R Z6510 u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3566,Z7147,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3680,(R Z7204 u89 89),Z161⟩,⟨Z1121,Z5118,Z7787,Z1121⟩,⟨Z1854,Z5611,Z1854,Z1854⟩,⟨(R u123 (R u113 Z2616 113) 123),(R Z6574 u105 105),(R u123 (R u113 Z2616 113) 123),(R u123 (R u113 Z2616 113) 123)⟩⟩,⟨⟨Z471,Z4755,Z7371,Z471⟩,⟨(R u96 Z1236 96),Z5231,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1992,Z5852,Z1992,Z1992⟩,⟨Z2815,(R Z6807 u89 89),Z2815,Z2815⟩⟩,⟨⟨Z678,Z4862,Z7523,Z678⟩,⟨Z1480,Z5338,Z1480,Z1480⟩,⟨Z2189,(R Z6143 u105 105),Z2189,Z2189⟩,⟨(R u123 (R Z3047 u121 121) 123),Z6940,(R u123 (R Z3047 u121 121) 123),(R u123 (R Z3047 u121 121) 123)⟩⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z5007,(R Z7660 u105 105),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u32 Z1629 32),Z5458,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2363 48),Z6366,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7060,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z267,Z3760,(R Z7238 u89 89),Z267⟩,⟨Z1145,Z5143,Z1145,Z1145⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z5671,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2674,(R Z6650 u105 105),Z2674,Z2674⟩⟩,⟨⟨Z531,Z4782,Z7430,Z531⟩,⟨Z1321,Z5259,Z1321,Z1321⟩,⟨Z2018,(R Z5986 u89 89),Z2018,Z2018⟩,⟨Z2835,(R (R Z6832 u89 89) u105 105),Z2835,Z2835⟩⟩,⟨⟨Z723,Z4910,(R Z7547 u105 105),Z723⟩,⟨(R Z1514 u89 89),Z5368,(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨(R u48 Z2259 48),Z6198,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u57 Z3106 57),(R Z6971 u89 89),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z997,Z5050,(R Z7693 u89 89),Z997⟩,⟨(R u96 Z1652 96),Z5482,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2405 48),Z6410,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3397,Z7090,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z310,Z3863,(R Z7265 u105 105),Z310⟩,⟨Z1177,Z5171,Z1177,Z1177⟩,⟨Z1942,Z5718,Z1942,Z1942⟩,⟨Z2734,(R Z6741 u105 105),Z2734,Z2734⟩⟩,⟨⟨Z588,Z4804,(R Z7461 u105 105),Z588⟩,⟨(R Z1385 u59 59),Z5287,(R Z1385 u59 59),(R Z1385 u59 59)⟩,⟨(R u48 Z2039 48),Z6045,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2873,(R Z6868 u105 105),Z2873,Z2873⟩⟩,⟨⟨Z764,Z4933,(R Z7582 u89 89),Z764⟩,⟨(R u96 Z1547 96),Z5397,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2305,(R Z6267 u105 105),Z2305,Z2305⟩,⟨(R Z3153 u121 121),Z6993,(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨Z1035,Z5070,(R (R Z7717 u89 89) u105 105),Z1035⟩,⟨Z1765,Z5525,Z1765,Z1765⟩,⟨(R u112 Z2437 112),(R Z6466 u105 105),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3465,(R Z7122 u89 89),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z359,Z4733,Z7312,Z359⟩,⟨Z1198,Z5201,Z1198,Z1198⟩,⟨Z1969,Z5773,Z1969,Z1969⟩,⟨Z2776,Z6781,Z2776,Z2776⟩⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z4828,(R Z7501 u89 89),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1431 32),Z5308,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2084,Z6081,Z2084,Z2084⟩,⟨(R u122 Z2991 122),(R Z6906 u89 89),(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z883,Z4970,(R (R Z7636 u89 89) u105 105),Z883⟩,⟨(R u32 Z1578 32),Z5432,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2337,(R Z6324 u105 105),Z2337,Z2337⟩,⟨Z3193,(R Z7016 u105 105),Z3193,Z3193⟩⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z5094,(R Z7748 u105 105),(R (R Z1093 u69 69) u81 81)⟩,⟨Z1822,Z5575,Z1822,Z1822⟩,⟨(R u112 Z2480 112),(R Z6530 u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3579,(R Z7154 u105 105),Z3579,Z3579⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37809 ok37809)
