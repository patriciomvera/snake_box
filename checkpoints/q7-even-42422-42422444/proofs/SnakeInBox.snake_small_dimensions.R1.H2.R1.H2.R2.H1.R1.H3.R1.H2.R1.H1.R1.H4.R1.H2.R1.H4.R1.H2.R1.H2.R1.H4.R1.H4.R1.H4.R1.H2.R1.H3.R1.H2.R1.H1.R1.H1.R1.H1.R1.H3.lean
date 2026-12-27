import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s17626 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7527055300772736909352) (lf 57349) (lf 57349)) (node (lf 16980091053) (lf 135247849619489) (lf 16980091053) (lf 16980091053)) (lf 1941613) (lf 3506553)) (node (node (lf 46731190542357) (lf 9150395803058917769260) (lf 46731190542357) (lf 46731190542357)) (node (lf 1679437) (lf 4966367244) (lf 1679437) (lf 1679437)) (lf 140204444672215) (lf 8043591143241168617488)) (node (node (lf 30239724216359) (lf 7822239241346715402292) (lf 30239724216359) (lf 30239724216359)) (node (lf 1098999269854716052) (lf 82466727821334) (lf 1098999269854716052) (lf 1098999269854716052)) (lf 9445881518900173848766) (lf 9371756720948718764056)) (node (node (lf 33538661834789) (lf 8043735281518988918842) (lf 33538661834789) (lf 33538661834789)) (node (lf 14832804045) (lf 1108000964973576228) (lf 14832804045) (lf 14832804045)) (lf 3195187) (lf 7379535384781250838556))) (node (node (node (lf 2617368583) (lf 7527091329569755938856) (lf 2617368583) (lf 2617368583)) (node (lf 17114325175) (lf 8781316786604770230280) (lf 17114325175) (lf 17114325175)) (lf 1648379043718479918) (lf 6641512492847125954576)) (node (node (lf 118209782210711) (lf 9371783753541599313964) (lf 118209782210711) (lf 118209782210711)) (node (lf 1071978771065200838) (lf 2550431758) (lf 1071978771065200838) (lf 1071978771065200838)) (lf 1153058410315284664) (lf 9371864802941729341456)) (node (node (lf 163830319906859) (lf 7822338320538517733428) (lf 163830319906859) (lf 163830319906859)) (node (lf 135804116164759) (lf 1062931982679834646) (lf 135804116164759) (lf 135804116164759)) (lf 3350935) (lf 9371846792941266337816)) (node (node (lf 65424633258023) (lf 8043735292514105196622) (lf 65424633258023) (lf 65424633258023)) (node (lf 14967070927) (lf 6979878950) (lf 14967070927) (lf 14967070927)) (lf 3211591) (lf 9298086840443081441308))) (node (node (node (lf 109962438246537) (lf 7600977385056530694184) (lf 109962438246537) (lf 109962438246537)) (node (lf 2105529) (lf 891787497707978760) (lf 2105529) (lf 2105529)) (lf 111225898279995991999184976) (lf 6641584550441164013584)) (node (node (lf 1794205) (lf 7896134299634698403884) (lf 1794205) (lf 1794205)) (node (lf 16174948559) (lf 134148203773966) (lf 16174948559) (lf 16174948559)) (lf 9372076526007534436538) (lf 6862945483724127797272)) (node (node (lf 61026049810471) (lf 7822257256844736544822) (lf 61026049810471) (lf 61026049810471)) (node (lf 14564384981) (lf 6979665956) (lf 14564384981) (lf 14564384981)) (lf 3408153) (lf 7895963154052764991516)) (node (node (lf 3825541145) (lf 945837294265974804) (lf 3825541145) (lf 3825541145)) (node (lf 729169) (lf 108856349327410) (lf 729169) (lf 729169)) (lf 3277139) (lf 9297942726354516951070))) (node (node (node (lf 26939175854093) (lf 6715398563727063498796) (lf 26939175854093) (lf 26939175854093)) (node (lf 1035945575865450695) (lf 81368424022028) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 139104933028083) (lf 7895981161854204739600)) (node (node (lf 270367) (lf 9371756733043346669614) (lf 270367) (lf 270367)) (node (lf 133055269994707) (lf 945837291111530516) (lf 133055269994707) (lf 133055269994707)) (lf 9445872513900345000124) (lf 9371720692151699734552)) (node (node (lf 7583703081) (lf 7896161326730020814902) (lf 7583703081) (lf 7583703081)) (node (lf 16846135515) (lf 6979878948) (lf 16846135515) (lf 16846135515)) (lf 3522847) (lf 9371729701549977747484)) (node (node (lf 16845889723) (lf 135247849357345) (lf 16845889723) (lf 16845889723)) (node (lf 860229) (lf 1108019656671526980) (lf 860229) (lf 860229)) (lf 3539297) (lf 9372080983420424912926)))) (node (node (node (node (lf 872488965) (lf 8043564134837543878696) (lf 872488965) (lf 872488965)) (node (lf 4228341791) (lf 74769206706184) (lf 4228341791) (lf 4228341791)) (lf 139104127639757) (lf 3416479)) (node (node (lf 98966516727957) (lf 7527091331768779194412) (lf 98966516727957) (lf 98966516727957)) (node (lf 100344827939109294114947140) (lf 6979665932) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 136905775308983) (lf 7822239221555506102288)) (node (node (lf 1384489) (lf 7527109350565335220276) (lf 1384489) (lf 1384489)) (node (lf 65427317907539) (lf 82470351699990) (lf 65427317907539) (lf 65427317907539)) (lf 1056881) (lf 7822239225953552613400)) (node (node (lf 31339638464533) (lf 9371927876426256826426) (lf 31339638464533) (lf 31339638464533)) (node (lf 1826911) (lf 135247849914404) (lf 1826911) (lf 1826911)) (lf 3424565) (lf 8043618171436002656284))) (node (node (node (lf 4765048839) (lf 9371765736944066543656) (lf 4765048839) (lf 4765048839)) (node (lf 466993) (lf 74769609555976) (lf 466993) (lf 466993)) (lf 140203907735783) (lf 7822104113566684741648)) (node (node (lf 13745439023113) (lf 7896107278036934131756) (lf 13745439023113) (lf 13745439023113)) (node (lf 1712209) (lf 4966350862) (lf 1712209) (lf 1712209)) (lf 2056315) (lf 6420169582758764707864)) (node (node (lf 33538124898341) (lf 7822347327737772490804) (lf 33538124898341) (lf 33538124898341)) (node (lf 9076798001593970114710) (lf 82470352011286) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3547567) (lf 9371900836136794882072)) (node (node (lf 93696104730989123407855638) (lf 9372081014206750490710) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 17114587351) (lf 6979928102) (lf 17114587351) (lf 17114587351)) (lf 3424585) (lf 9371900838335818137628))) (node (node (node (lf 42333143965709) (lf 9371864816135868874792) (lf 42333143965709) (lf 42333143965709)) (node (lf 5167980613) (lf 1098953083654127624) (lf 5167980613) (lf 5167980613)) (lf 132507192107185) (lf 7600815242275805528080)) (node (node (lf 119859250970780) (lf 8043735273822407524396) (lf 119859250970780) (lf 119859250970780)) (node (lf 14027432081) (lf 81366410887188) (lf 14027432081) (lf 14027432081)) (lf 114852675792886373586534460) (lf 7822176175558769311768)) (node (node (lf 91277957943850287122169870) (lf 7527172402059630149686) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14564368585) (lf 4563812388) (lf 14564368585) (lf 14564368585)) (lf 3522841) (lf 6641602571436743295004)) (node (node (lf 12416639129) (lf 2818867233) (lf 12416639129) (lf 12416639129)) (node (lf 1827033) (lf 1108000964973576242) (lf 1827033) (lf 1827033)) (lf 3424599) (lf 7600878300367170224158))) (node (node (node (lf 82209907429036952849055752) (lf 7600842279266732589100) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 57729259987013) (lf 2550431756) (lf 57729259987013) (lf 57729259987013)) (lf 1135043461982863572) (lf 9371720687753653223440)) (node (node (lf 1319071) (lf 9297978763947629002798) (lf 1319071) (lf 1319071)) (node (lf 64327135158341) (lf 81370840186900) (lf 64327135158341) (lf 64327135158341)) (lf 69827243729007) (lf 7379481339386699038744)) (node (node (lf 16174686383) (lf 9371909859828724056118) (lf 16174686383) (lf 16174686383)) (node (lf 1810525) (lf 135247849619492) (lf 1810525) (lf 1810525)) (lf 3260711) (lf 7600869292068403839004)) (node (node (lf 4094124077) (lf 135247849472033) (lf 4094124077) (lf 4094124077)) (node (lf 958533) (lf 1108015258624950376) (lf 958533) (lf 958533)) (lf 3309935) (lf 6862963506918730334248)))) (node (node (node (node (lf 2483134469) (lf 7527082322370501181480) (lf 2483134469) (lf 2483134469)) (node (lf 8523341879) (lf 74769206722568) (lf 8523341879) (lf 8523341879)) (lf 1135039063399415980) (lf 3408255)) (node (node (lf 954862087519273109) (lf 8043600165833586163756) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 15839494349) (lf 135247849619468) (lf 15839494349) (lf 15839494349)) (lf 140204310192311) (lf 7600896307069098344464)) (node (node (lf 57727649128485) (lf 8043618184630142189620) (lf 57727649128485) (lf 57727649128485)) (node (lf 65426780905495) (lf 1125982378402283542) (lf 65426780905495) (lf 65426780905495)) (lf 2105585) (lf 7822257240352062128152)) (node (node (lf 64324987297813) (lf 9371900862525073948744) (lf 64324987297813) (lf 64324987297813)) (node (lf 6376087583) (lf 1108016358136594468) (lf 6376087583) (lf 6376087583)) (lf 3391803) (lf 9371846795140289593372))) (node (node (node (lf 40134926016521) (lf 7896044225443127574568) (lf 40134926016521) (lf 40134926016521)) (node (lf 1564861) (lf 74771757039624) (lf 1564861) (lf 1564861)) (lf 140203907735727) (lf 6641530507245635469328)) (node (node (lf 84628054252200188107194376) (lf 9371846803936382615596) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 5436465169) (lf 134148203511822) (lf 5436465169) (lf 5436465169)) (lf 140204713140443) (lf 7822122132363240767512)) (node (node (lf 59926403964941) (lf 7896161325630509187124) (lf 59926403964941) (lf 59926403964941)) (node (lf 8120901719) (lf 108856349081636) (lf 8120901719) (lf 8120901719)) (lf 3293455) (lf 9297870667660967264284)) (node (node (lf 1107989974287310998) (lf 74773770280968) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 17114587295) (lf 108856349327402) (lf 17114587295) (lf 17114587295)) (lf 3244363) (lf 9371927859933582409756))) (node (node (node (lf 43431850270727) (lf 9371873823335123632168) (lf 43431850270727) (lf 43431850270727)) (node (lf 5167947781) (lf 1098953083654275080) (lf 5167947781) (lf 5167947781)) (lf 1153054011597390000) (lf 9371702673355143708688)) (node (node (lf 10478164998020239958028) (lf 9371927868729675431980) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1728595) (lf 81370840072212) (lf 1728595) (lf 1728595)) (lf 139105067180221) (lf 6641602569237720039448)) (node (node (lf 1450033) (lf 9298059833138968330294) (lf 1450033) (lf 1450033)) (node (lf 14564270233) (lf 6979731492) (lf 14564270233) (lf 14564270233)) (lf 3473693) (lf 7527046286976412385308)) (node (node (lf 12416524441) (lf 10805084196) (lf 12416524441) (lf 12416524441)) (node (lf 1777873) (lf 6979928132) (lf 1777873) (lf 1777873)) (lf 3539291) (lf 7600977379558972555294))) (node (node (node (lf 3422724115) (lf 6862999537914772619308) (lf 3422724115) (lf 3422724115)) (node (lf 99135164195684672269221896) (lf 4966350860) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 69827109511255) (lf 7527055287578597376016)) (node (node (lf 29140078370853) (lf 7822320302841473335342) (lf 29140078370853) (lf 29140078370853)) (node (lf 64327135043605) (lf 1098959680724041748) (lf 64327135043605) (lf 64327135043605)) (lf 115457138711704186634616894) (lf 9371729699350954491928)) (node (node (lf 11879653521) (lf 7896107285733515526202) (lf 11879653521) (lf 11879653521)) (node (lf 6241820749) (lf 1126008766681628708) (lf 6241820749) (lf 6241820749)) (lf 3195179) (lf 9371756723147742019612)) (node (node (lf 4094009373) (lf 115457378631748) (lf 4094009373) (lf 4094009373)) (lf 16040911047) (lf 3506545) (lf 7822194198753371848744)))) (node (node (node (node (lf 4630814725) (lf 8043591156435308150824) (lf 4630814725) (lf 4630814725)) (node (lf 12819325111) (lf 666607514997129224) (lf 12819325111) (lf 12819325111)) (lf 69826572574799) (lf 3539327)) (node (node (lf 47832447000599) (lf 7600896322462261133356) (lf 47832447000599) (lf 47832447000599)) (node (lf 43435743043599) (lf 81366276538382) (lf 43435743043599) (lf 43435743043599)) (lf 113643749955258445950943320) (lf 7822320286348798918672)) (node (node (lf 12349472937) (lf 7822320306140008218676) (lf 12349472937) (lf 12349472937)) (node (lf 103367511432038939215052822) (lf 82467935895574) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3227907) (lf 7600959361861928157208)) (node (node (lf 134153036562613) (lf 8043735291414593568844) (lf 134153036562613) (lf 134153036562613)) (node (lf 8523604047) (lf 4563812390) (lf 8523604047) (lf 8523604047)) (lf 3440961) (lf 8043699236229295472668))) (node (node (node (lf 110512261177481) (lf 7822320299542938452008) (lf 110512261177481) (lf 110512261177481)) (node (lf 1548473) (lf 1098953083654012936) (lf 1548473) (lf 1548473)) (lf 140203773255855) (lf 6198817656675055681552)) (node (node (lf 7969822190145161560200) (lf 8043699245025388494892) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 5436416017) (lf 6979633166) (lf 5436416017) (lf 5436416017)) (lf 140204578660539) (lf 6346436649659320827928)) (node (node (lf 90673421238059478307651620) (lf 9371909858729212428340) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5973385241) (lf 3355787300) (lf 5973385241) (lf 5973385241)) (lf 3457297) (lf 7379454319987958022172)) (node (node (lf 3825655833) (lf 129749620105228) (lf 3825655833) (lf 3825655833)) (node (lf 761945) (lf 134148203773994) (lf 761945) (lf 761945)) (lf 3359055) (lf 7895963155152276619294))) (node (node (node (lf 43433863667727) (lf 8043744278822639026216) (lf 43433863667727) (lf 43433863667727)) (node (lf 47833655336967) (lf 9224263824355973709832) (lf 47833655336967) (lf 47833655336967)) (lf 16846348531) (lf 6862963493724590800912)) (node (node (lf 10551960982613844549654) (lf 7600869301964008489006) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 1522266157846519826) (lf 81368424169492) (lf 1522266157846519826) (lf 1522266157846519826)) (lf 139104664395965) (lf 7600833261072361553944)) (node (node (lf 7583703087) (lf 8043699250522946633782) (lf 7583703087) (lf 7583703087)) (node (lf 67626072694859) (lf 137447141163044) (lf 67626072694859) (lf 67626072694859)) (lf 3408159) (lf 9371720694350722990108)) (node (node (lf 67623924949035) (lf 6979616801) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990891) (lf 134148204068932) (lf 1990891) (lf 1990891)) (lf 3440993) (lf 9298113863140357341214))) (node (node (node (lf 5570453523) (lf 7822230229749414133804) (lf 5570453523) (lf 5570453523)) (node (lf 50033081294923) (lf 135247849357324) (lf 50033081294923) (lf 50033081294923)) (lf 140204444672243) (lf 7379508356586416799760)) (node (node (lf 3557138469) (lf 9371900848231422787630) (lf 3557138469) (lf 3557138469)) (node (lf 134704470319253) (lf 1071938082557460500) (lf 134704470319253) (lf 134704470319253)) (lf 140204578889919) (lf 7527082313574408159256)) (node (node (lf 32439284424723) (lf 7896125300132025040954) (lf 32439284424723) (lf 32439284424723)) (node (lf 8389369885) (lf 137447141359652) (lf 8389369885) (lf 8389369885)) (lf 3391789) (lf 7822239228152575868956)) (node (node (lf 16980091067) (lf 17247830084) (lf 16980091067) (lf 16980091067)) (lf 62129453998121) (lf 3408249) (lf 9371720700947792756776))))) (node (node (node (node (node (lf 155653) (lf 7600842277067709333544) (lf 155653) (lf 155653)) (node (lf 16980091037) (lf 115457378631754) (lf 16980091037) (lf 16980091037)) (lf 7584194637) (lf 3187075)) (node (node (lf 46732801155093) (lf 9371756731943835041836) (lf 46732801155093) (lf 46732801155093)) (node (lf 51132458688581) (lf 3355787276) (lf 51132458688581) (lf 51132458688581)) (lf 140204444672183) (lf 9371756716550672252944)) (node (node (lf 1324083581899038726) (lf 7896026217641687826484) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 1761367) (lf 82467935780886) (lf 1761367) (lf 1761367)) (lf 1056895) (lf 6863008534118911098904)) (node (node (lf 29140480991253) (lf 9371900854828492554298) (lf 29140480991253) (lf 29140480991253)) (node (lf 16980353237) (lf 129749620686884) (lf 16980353237) (lf 16980353237)) (lf 3277107) (lf 7527109337371195686940))) (node (node (node (lf 4764852231) (lf 7822239234749645635624) (lf 4764852231) (lf 4764852231)) (node (lf 17114325151) (lf 9002677715489687502856) (lf 17114325151) (lf 17114325151)) (lf 1648386740299874350) (lf 6715299469142098378768)) (node (node (lf 100066162573463) (lf 7527172396562072010796) (lf 100066162573463) (lf 100066162573463)) (node (lf 122059751022790) (lf 2818867214) (lf 122059751022790) (lf 122059751022790)) (lf 9445854497302812229816) (lf 8043708236831480463376)) (node (node (lf 163831125213227) (lf 7896125296833490157620) (lf 163831125213227) (lf 163831125213227)) (node (lf 135804116066455) (lf 1071939182068793366) (lf 135804116066455) (lf 135804116066455)) (lf 3449251) (lf 7822338305145354944536)) (node (node (lf 65424633258007) (lf 9371900865823608832078) (lf 65424633258007) (lf 65424633258007)) (node (lf 17114587355) (lf 129749620391974) (lf 17114587355) (lf 17114587355)) (lf 3227975) (lf 9371873816738053865500))) (node (node (node (lf 109962438312073) (lf 7822338313941447966760) (lf 109962438312073) (lf 109962438312073)) (node (lf 2105521) (lf 74773770321928) (lf 2105521) (lf 2105521)) (lf 111225898279995991998988336) (lf 6862945479326081286160)) (node (node (lf 14698373277) (lf 8043708252224643252268) (lf 14698373277) (lf 14698373277)) (node (lf 14027448465) (lf 137447141605390) (lf 14027448465) (lf 14027448465)) (lf 68727731888189) (lf 7379454317788934766616)) (node (node (lf 61026049810447) (lf 7896044233139708969014) (lf 61026049810447) (lf 61026049810447)) (node (lf 14564384969) (lf 129749620178980) (lf 14564384969) (lf 14564384969)) (lf 3424537) (lf 8043537106642709839900)) (node (node (lf 8120639529) (lf 1098959680723755028) (lf 8120639529) (lf 8120639529)) (node (lf 663585) (lf 115454224400434) (lf 663585) (lf 663585)) (lf 3391829) (lf 7527082316872943042590))) (node (node (node (lf 44531361898509) (lf 6862972516317008347180) (lf 44531361898509) (lf 44531361898509)) (node (lf 126458200129735) (lf 81368826675212) (lf 126458200129735) (lf 126458200129735)) (lf 139104664576213) (lf 8043555114444149587984)) (node (node (lf 270365) (lf 7379517380278345973806) (lf 270365) (lf 270365)) (node (lf 133055538430163) (lf 1098959680723828756) (lf 133055538430163) (lf 133055538430163)) (lf 9445872513899808129212) (lf 6641611576436974796824)) (node (node (lf 7583703057) (lf 9298113876334496874550) (lf 7583703057) (lf 7583703057)) (node (lf 16846151899) (lf 129749620391972) (lf 16846151899) (lf 16846151899)) (lf 3309861) (lf 6715425576528734748700)) (node (node (lf 137451705696443) (lf 4563714081) (lf 137451705696443) (lf 137451705696443)) (node (lf 860197) (lf 1126034055449444420) (lf 860197) (lf 860197)) (lf 3211631) (lf 6420241649148895789096)))) (node (node (node (node (lf 2483101701) (lf 9371729708147047514152) (lf 2483101701) (lf 2483101701)) (node (lf 8523341883) (lf 74769340923912) (lf 8523341883) (lf 8523341883)) (lf 139104396091597) (lf 3506557)) (node (node (lf 116558702772373) (lf 7600878308063751618604) (lf 116558702772373) (lf 116558702772373)) (node (lf 100344827939109294114897932) (lf 108856349327372) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 140204310421719) (lf 9297978747454954586128)) (node (node (lf 22542605918217) (lf 7600896326860307644468) (lf 22542605918217) (lf 22542605918217)) (node (lf 65426781003847) (lf 1071939182068531222) (lf 65426781003847) (lf 65426781003847)) (lf 2105599) (lf 7896026202248525037592)) (node (node (lf 64325255864357) (lf 7822338331533634011208) (lf 64325255864357) (lf 64325255864357)) (node (lf 6376087639) (lf 137447141605412) (lf 6376087639) (lf 6376087639)) (lf 3359031) (lf 9371783744745506291740))) (node (node (node (lf 1122313) (lf 7379535391378320605224) (lf 1122313) (lf 1122313)) (node (lf 1056825) (lf 74770146426888) (lf 1056825) (lf 1056825)) (lf 132507192058063) (lf 7895891089861657165840)) (node (node (lf 48932092846101) (lf 8043681230626878980140) (lf 48932092846101) (lf 48932092846101)) (node (lf 5436465229) (lf 115454224138254) (lf 5436465229) (lf 5436465229)) (lf 69827243499579) (lf 6641530511643681980440)) (node (node (lf 24741897609229) (lf 7896134304032744914996) (lf 24741897609229) (lf 24741897609229)) (node (lf 1777753) (lf 9224434968838395494422) (lf 1777753) (lf 1777753)) (lf 3178765) (lf 6715326497336932417564)) (node (node (lf 93696104730989123407757334) (lf 74769206878216) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14967038111) (lf 1098993765584617510) (lf 14967038111) (lf 14967038111)) (lf 3457353) (lf 8855401011470265925660))) (node (node (node (lf 42334217707533) (lf 7822347321140702724136) (lf 42334217707533) (lf 42334217707533)) (node (lf 42336097181701) (lf 945830694041976840) (lf 42336097181701) (lf 42336097181701)) (lf 1153054011731837136) (lf 7822176171160722800656)) (node (node (lf 33537050976269) (lf 9371900847131911159852) (lf 33537050976269) (lf 33537050976269)) (node (lf 16174948553) (lf 81367216193556) (lf 16174948553) (lf 16174948553)) (lf 139105067245805) (lf 7895963151853741735960)) (node (node (lf 91277957943850287122137102) (lf 7822320307239519846454) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16711885013) (lf 108856349179940) (lf 16711885013) (lf 16711885013)) (lf 3375389) (lf 6715389547731715719196)) (node (node (lf 16711622839) (lf 3355738145) (lf 16711622839) (lf 16711622839)) (node (lf 1827025) (lf 134148204068914) (lf 1827025) (lf 1827025)) (lf 3359067) (lf 9297978755151535980574))) (node (node (node (lf 114361021759633) (lf 7822203208151649861676) (lf 114361021759633) (lf 114361021759633)) (node (lf 40136939708425) (lf 2818867212) (lf 40136939708425) (lf 40136939708425)) (lf 1117027414004367540) (lf 6641611572038928285712)) (node (node (lf 1319069) (lf 9371765740242601426990) (lf 1319069) (lf 1319069)) (node (lf 46734814781461) (lf 1098959680723894292) (lf 46734814781461) (lf 46734814781461)) (lf 69827243728991) (lf 7527055291976643887128)) (node (node (lf 11879686313) (lf 9371927874227233570870) (lf 11879686313) (lf 11879686313)) (node (lf 6241869909) (lf 137447141310500) (lf 6241869909) (lf 6241869909)) (lf 3309863) (lf 7822230220953321111580)) (node (node (lf 4094124061) (lf 108856349327393) (lf 4094124061) (lf 4094124061)) (node (lf 958501) (lf 1099009158747635816) (lf 958501) (lf 958501)) (lf 3375473) (lf 7379472340983537303592)))) (node (node (node (node (lf 4630618117) (lf 7600869298665473605672) (lf 4630618117) (lf 4630618117)) (node (lf 4228243487) (lf 74771354206216) (lf 4228243487) (lf 4228243487)) (lf 1080994218401956012) (lf 3441023)) (node (node (lf 1237015) (lf 9371765739143089799212) (lf 1237015) (lf 1237015)) (node (lf 129757137731789) (lf 137447141310476) (lf 129757137731789) (lf 129757137731789)) (lf 9372063017957968363734) (lf 8043618164838932889616)) (node (node (lf 57727112224777) (lf 9371783757939645825076) (lf 57727112224777) (lf 57727112224777)) (node (lf 103367511432038939215151174) (lf 82467935797270) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3162371) (lf 7896044216647034552344)) (node (node (lf 93089501971846011145191444) (lf 9298122893429356281928) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6376054863) (lf 1126034055449444388) (lf 6376054863) (lf 6376054863)) (lf 3522875) (lf 7600977378459460927516))) (node (node (node (lf 40134926082057) (lf 9371783751342576058408) (lf 40134926082057) (lf 40134926082057)) (node (lf 1564857) (lf 945830694041714696) (lf 1564857) (lf 1564857)) (lf 132507191861423) (lf 6862891436130552741904)) (node (node (lf 84122774184073) (lf 7600977387255553949740) (lf 84122774184073) (lf 84122774184073)) (node (lf 5436448841) (lf 137447141048334) (lf 5436448841) (lf 5436448841)) (lf 139105067229403) (lf 7895909108658213191704)) (node (node (lf 26941055082509) (lf 8043735278220454035508) (lf 26941055082509) (lf 26941055082509)) (node (lf 5973401625) (lf 115454224154660) (lf 5973401625) (lf 5973401625)) (lf 3375377) (lf 9371657643955939688476)) (node (node (lf 1515577) (lf 81372517662732) (lf 1515577) (lf 1515577)) (node (lf 778333) (lf 115454224400426) (lf 778333) (lf 778333)) (lf 3293515) (lf 9372080982320913285148))) (node (node (node (lf 25840603766799) (lf 7896161319033439420456) (lf 25840603766799) (lf 25840603766799)) (node (lf 5704818693) (lf 1107960283043233800) (lf 5704818693) (lf 5704818693)) (lf 16577896691) (lf 6420241635954756255760)) (node (node (lf 85837127663781805736230924) (lf 6715425586424339398702) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 50033618231379) (lf 1098959680723779604) (lf 50033618231379) (lf 50033618231379)) (lf 139105067049149) (lf 6715389545532692463640)) (node (node (lf 3288719405) (lf 9371846809433940754486) (lf 3288719405) (lf 3288719405)) (node (lf 16711884953) (lf 130849266090020) (lf 16711884953) (lf 16711884953)) (lf 3490077) (lf 7822194192156302082076)) (node (node (lf 16711622825) (lf 8657600548) (lf 16711622825) (lf 16711622825)) (node (lf 9445732885817342951584) (lf 115455700910148) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3318163) (lf 7896134291938117009438))) (node (node (node (lf 5570207763) (lf 7379508371979579588652) (lf 5570207763) (lf 5570207763)) (node (lf 99135754527527676485877768) (lf 115454224138252) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 69827109511223) (lf 7822203192758487072784)) (node (node (lf 3020234789) (lf 9371846805035894243374) (lf 3020234789) (lf 3020234789)) (node (lf 102762089264516544363790356) (lf 1107966880113000468) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 115457138711704186097745982) (lf 6715425574329711493144)) (node (node (lf 16174686377) (lf 9371846811632964010042) (lf 16174686377) (lf 16174686377)) (node (lf 8389369941) (lf 115454224449572) (lf 8389369941) (lf 8389369941)) (lf 3244331) (lf 6863008536317934354460)) (node (node (lf 8389107741) (lf 6979878945) (lf 8389107741) (lf 8389107741)) (lf 16577781959) (lf 3539313) (lf 7895981175048344272936)))) (node (node (node (node (lf 2617319431) (lf 9371756729744811786280) (lf 2617319431) (lf 2617319431)) (node (lf 17114325179) (lf 666607516205088776) (lf 17114325179) (lf 17114325179)) (lf 69826572574767) (lf 6198790635077291409424)) (node (node (lf 47832447049751) (lf 7822257251347178405932) (lf 47832447049751) (lf 47832447049751)) (node (lf 61028197556239) (lf 82465788182542) (lf 61028197556239) (lf 61028197556239)) (lf 113643749955258445145505848) (lf 7896107262643771342864)) (node (node (lf 101166882300040) (lf 7896107282434980642868) (lf 101166882300040) (lf 101166882300040)) (node (lf 122609976631447) (lf 891795194289618966) (lf 122609976631447) (lf 122609976631447)) (lf 3260675) (lf 7822320290746845429784)) (node (node (lf 1098981675520925844) (lf 9371900864724097204300) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 6375989279) (lf 108856349327398) (lf 6375989279) (lf 6375989279)) (lf 3506497) (lf 9371864809538799108124))) (node (node (node (lf 110512261243017) (lf 7896107275837910876200) (lf 110512261243017) (lf 110512261243017)) (node (lf 1548465) (lf 1107960283042971656) (lf 1548465) (lf 1548465)) (lf 9372026984762366017710) (lf 9297870661063897497616)) (node (node (lf 1302685) (lf 8855355984270085161004) (lf 1302685) (lf 1302685)) (node (lf 7583965201) (lf 6979665934) (lf 7583965201) (lf 7583965201)) (lf 9372081034555501134042) (lf 6420223625954293252120)) (node (node (lf 90673421238059478307602444) (lf 9371927873127721943092) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8120901705) (lf 4563746852) (lf 8120901705) (lf 8120901705)) (lf 3490065) (lf 7527028272577902870556)) (node (node (lf 8120639543) (lf 8657600526) (lf 8120639543) (lf 8120639543)) (node (lf 761937) (lf 115455700910122) (lf 761937) (lf 761937)) (lf 3457359) (lf 6641602572536254922782))) (node (node (node (lf 9961593105863934074886) (lf 9371909852132142661672) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 1468216364308684806) (lf 9003083039456151584776) (lf 1468216364308684806) (lf 1468216364308684806)) (lf 16577880275) (lf 7379472327789397770256)) (node (node (lf 10551960982613844549646) (lf 7822230230848925761582) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 120410953392339) (lf 945837291111497748) (lf 120410953392339) (lf 120410953392339)) (lf 139104127525053) (lf 7822194189957278826520)) (node (node (lf 3288703017) (lf 9371864823832450269238) (lf 3288703017) (lf 3288703017)) (node (lf 12765570287955625001034) (lf 108856349327396) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3440927) (lf 6641611578635998052380)) (node (node (lf 11585104751533025091634) (lf 10805379108) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 16242262246) (lf 135247849914436) (lf 16242262246) (lf 16242262246)) (lf 3473761) (lf 8855401012569777553438))) (node (node (node (lf 1220629) (lf 7896017206044386557996) (lf 1220629) (lf 1220629)) (node (lf 181424653697099) (lf 137447141048332) (lf 181424653697099) (lf 181424653697099)) (lf 136905775538391) (lf 7527082309176361648144)) (node (node (lf 3020201989) (lf 6863008549512073887796) (lf 3020201989) (lf 3020201989)) (node (lf 1098999269854716114) (lf 1098959680724336660) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 140204578824383) (lf 7600869289869380583448)) (node (node (lf 1378131176279400466) (lf 9371864826031473524794) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 14832853205) (lf 115455700910116) (lf 14832853205) (lf 14832853205)) (lf 3506477) (lf 7896026204447548293148)) (node (node (lf 12685058221) (lf 130849266237473) (lf 12685058221) (lf 12685058221)) (lf 16040960235) (lf 3424633) (lf 6641611585233067819048))))) (node (node (node (node (node (lf 155655) (lf 7822203205952626606120) (lf 155655) (lf 155655)) (node (lf 4228341815) (lf 1098993765584617505) (lf 4228341815) (lf 4228341815)) (lf 62129722466349) (lf 3219847)) (node (node (lf 46732801187861) (lf 6863008545114027376684) (lf 46732801187861) (lf 46732801187861)) (node (lf 42336231399437) (lf 4563746828) (lf 42336231399437) (lf 42336231399437)) (lf 136905775440087) (lf 7379517363785671557136)) (node (node (lf 1324087979945549830) (lf 9371765743541136310324) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 65426915254355) (lf 891795194289356822) (lf 65426915254355) (lf 65426915254355)) (lf 1056893) (lf 7379517368183718068248)) (node (node (lf 64324987412517) (lf 8043744288718243676218) (lf 64324987412517) (lf 64324987412517)) (node (lf 16980353229) (lf 130849266532388) (lf 16980353229) (lf 16980353229)) (lf 3309875) (lf 7600896313666168111132))) (node (node (node (lf 2617434119) (lf 7896026211044618059816) (lf 2617434119) (lf 2617434119)) (node (lf 499761) (lf 675614715459846152) (lf 499761) (lf 499761)) (lf 140203907735787) (lf 7379382255796850196496)) (node (node (lf 117658348617879) (lf 7600959372857044434988) (lf 117658348617879) (lf 117658348617879)) (node (lf 130855844044998) (lf 3355738126) (lf 130855844044998) (lf 130855844044998)) (lf 1153058410315055288) (lf 6198808653873847435288)) (node (node (lf 163831125229611) (lf 8043699249423435006004) (lf 163831125229611) (lf 163831125229611)) (node (lf 9076770979996205891734) (lf 1098960780235669526) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3482023) (lf 9371864807339775852568)) (node (node (lf 65424633159703) (lf 9298122900026426048596) (lf 65424633159703) (lf 65424633159703)) (node (lf 14967070879) (lf 134148203773990) (lf 14967070879) (lf 14967070879)) (lf 3293511) (lf 7896161312436369653788))) (node (node (node (lf 900812294652559497) (lf 7896125290236420390952) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 9445588753034933305504) (lf 74771354435592) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 111225898279995991730552880) (lf 7379454313390888255504)) (node (node (lf 1794207) (lf 9371873825534146887724) (lf 1794207) (lf 1794207)) (node (lf 14027432137) (lf 675621310382129172) (lf 14027432137) (lf 14027432137)) (lf 114852675792889672658419804) (lf 7527028270378879615000)) (node (node (lf 61026049777679) (lf 8043618185729653817398) (lf 61026049777679) (lf 61026049777679)) (node (lf 16711885015) (lf 130849266024484) (lf 16711885015) (lf 16711885015)) (lf 3473689) (lf 9371702679952213475356)) (node (node (lf 8120639513) (lf 2550431777) (lf 8120639513) (lf 8120639513)) (node (lf 106390194915959185433296928) (lf 6979878962) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3424597) (lf 7822230222052832739358))) (node (node (node (lf 82209907429036952849072140) (lf 7379481350381815316524) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 126458200178887) (lf 1125981278890524684) (lf 126458200178887) (lf 126458200178887)) (lf 139104933028053) (lf 8855211853688846254096)) (node (node (lf 270361) (lf 7527091332868290822190) (lf 270361) (lf 270361)) (node (lf 133055538446547) (lf 81368424267796) (lf 133055538446547) (lf 133055538446547)) (lf 9445872510601273245884) (lf 6715398552731947221016)) (node (node (lf 11879702701) (lf 9371900852629469298742) (lf 11879702701) (lf 11879702701)) (node (lf 16846119123) (lf 130849266237476) (lf 16846119123) (lf 16846119123)) (lf 3211559) (lf 7379508363183486566428)) (node (node (lf 1548349) (lf 8657600550) (lf 1548349) (lf 1548349)) (node (lf 892997) (lf 1126035154961088580) (lf 892997) (lf 892997)) (lf 3244399) (lf 6641602578033813061672)))) (node (node (node (node (lf 4630585349) (lf 6715425583125804515368) (lf 4630585349) (lf 4630585349)) (node (lf 4228309039) (lf 74771354189832) (lf 4228309039) (lf 4228309039)) (lf 139104396091565) (lf 3359103)) (node (node (lf 116560313385109) (lf 7822239236948668891180) (lf 116560313385109) (lf 116560313385109)) (node (lf 14765654221) (lf 6979878924) (lf 14765654221) (lf 14765654221)) (lf 140204310421687) (lf 9371765723749927010320)) (node (node (lf 57727112241189) (lf 7822257255745224917044) (lf 57727112241189) (lf 57727112241189)) (node (lf 47834326425623) (lf 1098960780235407382) (lf 47834326425623) (lf 47834326425623)) (lf 2105597) (lf 8043600154838469885976)) (node (node (lf 33538661720085) (lf 9371864833728054919240) (lf 33538661720085) (lf 33538661720085)) (node (lf 6376087631) (lf 1108015258624950308) (lf 6376087631) (lf 6376087631)) (lf 3424567) (lf 7822320292945868685340))) (node (node (node (lf 22541666230281) (lf 7527109343968265453608) (lf 22541666230281) (lf 22541666230281)) (node (lf 1056817) (lf 74771354386440) (lf 1056817) (lf 1056817)) (lf 132507192058031) (lf 9371630615761105649680)) (node (node (lf 84628054252200188107210772) (lf 8855337969871575646252) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 5436465225) (lf 6979616782) (lf 5436465225) (lf 5436465225)) (lf 140204713140467) (lf 7379400274593406222360)) (node (node (lf 59926403964965) (lf 8043708256622689763380) (lf 59926403964965) (lf 59926403964965)) (node (lf 5973401685) (lf 3355754532) (lf 5973401685) (lf 5973401685)) (lf 3211535) (lf 7822131141761518780444)) (node (node (lf 104465954168982) (lf 74769341095944) (lf 104465954168982) (lf 104465954168982)) (node (lf 17114587343) (lf 137447141605414) (lf 17114587343) (lf 17114587343)) (lf 3490121) (lf 9298122869240100470812))) (node (node (node (lf 42334217805837) (lf 7896134297435675148328) (lf 42334217805837) (lf 42334217805837)) (node (lf 5704851525) (lf 74773770567688) (lf 5704851525) (lf 5704851525)) (lf 9445818464107209818288) (lf 7895963147455695224848)) (node (node (lf 10478020867438799912972) (lf 8043744281021662281772) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 14027399313) (lf 81368424153108) (lf 14027399313) (lf 14027399313)) (lf 139105067245757) (lf 9371702677753190219800)) (node (node (lf 130854635831471) (lf 7896107283534492270646) (lf 130854635831471) (lf 130854635831471)) (node (lf 14564368537) (lf 4966465572) (lf 14564368537) (lf 14564368537)) (lf 3391773) (lf 6862963500321660567580)) (node (node (lf 12416622761) (lf 8657453092) (lf 12416622761) (lf 12416622761)) (node (lf 1810649) (lf 108858631045188) (lf 1810649) (lf 1810649)) (lf 3391835) (lf 7896107270340352737310))) (node (node (node (lf 936845490254913672) (lf 9371729710346070769708) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 57729259986953) (lf 3355738124) (lf 57729259986953) (lf 57729259986953)) (lf 1135041812513849524) (lf 6715398548333900709904)) (node (node (lf 1319065) (lf 8043618181331607306286) (lf 1319065) (lf 1319065)) (node (lf 64327135158293) (lf 945837291111743508) (lf 64327135158293) (lf 64327135158293)) (lf 69827243663455) (lf 7600842268271616311320)) (node (node (lf 11879686289) (lf 9298239977124063477814) (lf 11879686289) (lf 11879686289)) (node (lf 6241869901) (lf 108858631045156) (lf 6241869901) (lf 6241869901)) (lf 3326247) (lf 7896017197248293535772)) (node (node (lf 4094074925) (lf 108860308766788) (lf 4094074925) (lf 4094074925)) (node (lf 565285) (lf 1126034055449444456) (lf 565285) (lf 565285)) (lf 3457393) (lf 7527046293573482151976)))) (node (node (node (node (lf 2483200005) (lf 7822230227550390878248) (lf 2483200005) (lf 2483200005)) (node (lf 8523341871) (lf 666607514057605128) (lf 8523341871) (lf 8523341871)) (lf 1135037413930401964) (lf 3473791)) (node (node (lf 30238650343447) (lf 7379535393577343860780) (lf 30238650343447) (lf 30238650343447)) (node (lf 1695823) (lf 129749620441100) (lf 1695823) (lf 1695823)) (lf 9150697582724241866934) (lf 7527172381168909221904)) (node (node (lf 89462576903014139050622984) (lf 7527172400960118521908) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 103366625961301253300994070) (lf 82468338483222) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3195139) (lf 9371783742546483036184)) (node (node (lf 93091568025198314593222676) (lf 9371909869724328706120) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8523604055) (lf 1126035154961088548) (lf 8523604055) (lf 8523604055)) (lf 3375425) (lf 7822338307344378200092))) (node (node (node (lf 92919001391241) (lf 7527172394363048755240) (lf 92919001391241) (lf 92919001391241)) (node (lf 1564849) (lf 74773770305544) (lf 1564849) (lf 1564849)) (lf 140203773485263) (lf 7822122127965194256400)) (node (node (lf 7969822190145161576596) (lf 7822338316140471222316) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 5436448785) (lf 4563714062) (lf 5436448785) (lf 5436448785)) (lf 139105067229371) (lf 9371648634557661675544)) (node (node (lf 33538124849165) (lf 9371900851529957670964) (lf 33538124849165) (lf 33538124849165)) (node (lf 5973385289) (lf 6979633188) (lf 5973385289) (lf 5973385289)) (lf 3408145) (lf 6346436651858344083484)) (node (node (lf 3825655861) (lf 2416189452) (lf 3825655861) (lf 3825655861)) (node (lf 778329) (lf 6979878954) (lf 778329) (lf 778329)) (lf 3391821) (lf 6715371534432717832222))) (node (node (node (lf 43432789811215) (lf 8043735271623384268840) (lf 43432789811215) (lf 43432789811215)) (node (lf 1630279) (lf 1125974681821151240) (lf 1630279) (lf 1630279)) (lf 16846332147) (lf 6641602564839673528336)) (node (node (lf 990895282853224596) (lf 7379508373079091216430) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 1522263958689046546) (lf 1107966880112738324) (lf 1522263958689046546) (lf 1522263958689046546)) (lf 139104664527069) (lf 7379472332187444281368)) (node (node (lf 3288719401) (lf 7822338321638029361206) (lf 3288719401) (lf 3288719401)) (node (lf 1794139) (lf 134148203626532) (lf 1794139) (lf 1794139)) (lf 3522845) (lf 7895981168451274506268)) (node (node (lf 16711622809) (lf 17247535140) (lf 16711622809) (lf 16711622809)) (node (lf 1925351) (lf 129749620686916) (lf 1925351) (lf 1925351)) (lf 3375457) (lf 9298086841542593069086))) (node (node (node (lf 3422740499) (lf 7527082324569524437036) (lf 3422740499) (lf 3422740499)) (node (lf 99135754527527676485861384) (lf 6979616780) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 66528440148023) (lf 9371729694952907980816)) (node (node (lf 3557105701) (lf 7822338317239982850094) (lf 3557105701) (lf 3557105701)) (node (lf 102762974726248130400632852) (lf 945837292588253204) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 115457138711701987074490430) (lf 6862999526919656341528)) (node (node (lf 16174686353) (lf 7600977394952135344186) (lf 16174686353) (lf 16174686353)) (node (lf 6241820701) (lf 6979928100) (lf 6241820701) (lf 6241820701)) (lf 3260715) (lf 7379517370382741323804)) (node (node (lf 12685107381) (lf 10805379140) (lf 12685107381) (lf 12685107381)) (lf 7047028777) (lf 3252619) (lf 8043555127638289121320)))) (node (node (node (node (lf 4764803079) (lf 6863008542915004121128) (lf 4764803079) (lf 4764803079)) (node (lf 12819292335) (lf 7305577260705321746440) (lf 12819292335) (lf 12819292335)) (lf 62129856700463) (lf 6346364587667236257808)) (node (node (lf 100615985504407) (lf 7896044227642150830124) (lf 100615985504407) (lf 100615985504407)) (node (lf 61028197523471) (lf 82466190835726) (lf 61028197523471) (lf 61028197523471)) (lf 136905775554777) (lf 9371846788543219826704)) (node (node (lf 32438747504683) (lf 9371846808334429126708) (lf 32438747504683) (lf 32438747504683)) (node (lf 135804116164807) (lf 82468338696214) (lf 135804116164807) (lf 135804116164807)) (lf 3293443) (lf 7896107267041817853976)) (node (node (lf 1499191) (lf 9371909871923351961676) (lf 1499191) (lf 1499191)) (node (lf 8523603999) (lf 4966613030) (lf 8523603999) (lf 8523603999)) (lf 3522881) (lf 7896134290838605381660))) (node (node (node (lf 92369178460297) (lf 8043681228427855724584) (lf 92369178460297) (lf 92369178460297)) (node (lf 2105533) (lf 1125974681820889096) (lf 2105533) (lf 2105533)) (lf 9372022478413690945710) (lf 6346436645261274316816)) (node (node (lf 12550660253) (lf 9371864818334892130348) (lf 12550660253) (lf 12550660253)) (node (lf 14027448525) (lf 4563812366) (lf 14027448525) (lf 14027448525)) (lf 9372081034555501134010) (lf 6641584554839210524696)) (node (node (lf 1433647) (lf 7379535399074901999670) (lf 1433647) (lf 1433647)) (node (lf 5973286937) (lf 108856349114404) (lf 5973286937) (lf 5973286937)) (lf 3522833) (lf 7600815248872875294748)) (node (node (lf 3825639465) (lf 81368424128532) (lf 3825639465) (lf 3825639465)) (node (lf 1056861) (lf 1098993765584617514) (lf 1056861) (lf 1056861)) (lf 3195219) (lf 7379472335485979164702))) (node (node (node (lf 9961593105864873598982) (lf 9371927866530652176424) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1468220762355195910) (lf 2416033804) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 16846315731) (lf 7527046280379342618640)) (node (node (lf 86441664369572614550765582) (lf 7896017207143898185774) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1089990970954121427) (lf 1098959680723795988) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 9445872513900345131228) (lf 7895981166252251250712)) (node (node (lf 3288702993) (lf 9298086854736732602422) (lf 3288702993) (lf 3288702993)) (node (lf 12765696389844770185298) (lf 4966613028) (lf 12765696389844770185298) (lf 12765696389844770185298)) (lf 3473695) (lf 7895990175650529263644)) (node (node (lf 11585104751533025091626) (lf 17247830052) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 893033) (lf 137447141605444) (lf 893033) (lf 893033)) (lf 3490145) (lf 9298122870339612098590))) (node (node (node (lf 46732801122323) (lf 8043591158634331406380) (lf 46732801122323) (lf 46732801122323)) (node (lf 181425459003467) (lf 3355754508) (lf 181425459003467) (lf 181425459003467)) (lf 136905775538359) (lf 7822230214356251344912)) (node (node (lf 3557072901) (lf 7379517383576880857140) (lf 3557072901) (lf 3557072901)) (node (lf 990910679573217428) (lf 1125981278891212820) (lf 990910679573217428) (lf 990910679573217428)) (lf 9445881521099733975230) (lf 7822230218754297856024)) (node (node (lf 1378133375302656018) (lf 7822347331036307374138) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 14832853197) (lf 1071972167417741348) (lf 14832853197) (lf 14832853197)) (lf 3359023) (lf 9297978754052024352796)) (node (node (lf 12685058205) (lf 130850541649988) (lf 12685058205) (lf 12685058205)) (lf 16846266603) (lf 3449251) (lf 6715398561528040243240))))) (node (node (node (node (node (lf 141838207991812) (lf 7895990182247599030312) (lf 141838207991812) (lf 141838207991812)) (node (lf 4228341807) (lf 1108019656671526945) (lf 4228341807) (lf 4228341807)) (lf 139104396091627) (lf 3391869)) (node (node (lf 46732801122309) (lf 7379517379178834346028) (lf 46732801122309) (lf 46732801122309)) (node (lf 44535388872717) (lf 4966400012) (lf 44535388872717) (lf 44535388872717)) (lf 136905775440055) (lf 7527091316375616405520)) (node (node (lf 1324087980348203014) (lf 7379535397975390371892) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 65426915254295) (lf 945838390623109142) (lf 65426915254295) (lf 65426915254295)) (lf 1056889) (lf 7527091320773662916632)) (node (node (lf 64324987412501) (lf 9371909862027747311674) (lf 64324987412501) (lf 64324987412501)) (node (lf 16980353181) (lf 134148204068900) (lf 16980353181) (lf 16980353181)) (lf 3391797) (lf 7822257242551085383708))) (node (node (node (lf 4764917767) (lf 9297978760649094119464) (lf 4764917767) (lf 4764917767)) (node (lf 1056829) (lf 74769341120520) (lf 1056829) (lf 1056829)) (lf 132507192090831) (lf 7526956208386795044880)) (node (node (lf 117659959230615) (lf 7822320301741961707564) (lf 117659959230615) (lf 117659959230615)) (node (lf 130856783569094) (lf 4563697678) (lf 130856783569094) (lf 130856783569094)) (lf 1153058410180837560) (lf 6346382606463792283672)) (node (node (lf 1417261) (lf 9371864822732938641460) (lf 1417261) (lf 1417261)) (node (lf 9076798002144061472918) (lf 1125982378402545686) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3514795) (lf 7896161310237346398232)) (node (node (lf 93696104730989123407855654) (lf 9371927890719907987540) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14967038159) (lf 137447141310502) (lf 14967038159) (lf 14967038159)) (lf 3342663) (lf 8043735265026314502172))) (node (node (node (lf 24740957921293) (lf 8043699242826365239336) (lf 24740957921293) (lf 24740957921293)) (node (lf 46734412161093) (lf 74771354501128) (lf 46734412161093) (lf 46734412161093)) (lf 111225898279994892218925104) (lf 7527028265980833103888)) (node (node (lf 14698373279) (lf 7896161321232462676012) (lf 14698373279) (lf 14698373279)) (node (lf 16174948557) (lf 675621312529612820) (lf 16174948557) (lf 16174948557)) (lf 114852675792889672121417788) (lf 7600815246673852039192)) (node (node (lf 91276186993368266130636814) (lf 9371783759039157452854) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14564384921) (lf 134148203560996) (lf 14564384921) (lf 14564384921)) (lf 3490073) (lf 6420241642551826022428)) (node (node (lf 12416639145) (lf 8657354788) (lf 12416639145) (lf 12416639145)) (node (lf 1827037) (lf 134148203774002) (lf 1827037) (lf 1827037)) (lf 3359063) (lf 7379517371482252951582))) (node (node (node (lf 82209907429036952849072136) (lf 7527055302971760164908) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1646665) (lf 82467935666188) (lf 1646665) (lf 1646665)) (lf 139104933028021) (lf 9150359758868735950864)) (node (node (lf 270353) (lf 7822239238048180518958) (lf 270353) (lf 270353)) (node (lf 1744981) (lf 945837291111596052) (lf 1744981) (lf 1744981)) (lf 2089087) (lf 6862972505321892069400)) (node (node (lf 11879702673) (lf 8043744286519220420662) (lf 11879702673) (lf 11879702673)) (node (lf 1126021967399051474) (lf 134148203773988) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3227943) (lf 7527082315773431414812)) (node (node (lf 4094124085) (lf 6979633185) (lf 4094124085) (lf 4094124085)) (node (lf 892965) (lf 1071972167417921618) (lf 892965) (lf 892965)) (lf 3285391) (lf 6715389554328785485864)))) (node (node (node (node (lf 1409392645) (lf 7379508369780556333096) (lf 1409392645) (lf 1409392645)) (node (lf 4228309023) (lf 74773770108936) (lf 4228309023) (lf 4228309023)) (lf 1135039063399416012) (lf 3383707)) (node (node (lf 116560313417877) (lf 7896026213243641315372) (lf 116560313417877) (lf 116560313417877)) (node (lf 15839396045) (lf 130849266237452) (lf 15839396045) (lf 15839396045)) (lf 140204310323415) (lf 7527109330774125920272)) (node (node (lf 57727112241161) (lf 7896044232040197341236) (lf 57727112241161) (lf 57727112241161)) (node (lf 65426781003799) (lf 1107967979624366102) (lf 65426781003799) (lf 65426781003799)) (lf 2105593) (lf 9371765728147973521432)) (node (node (lf 64325524299813) (lf 7896161336625625464904) (lf 64325524299813) (lf 64325524299813)) (node (lf 8523604059) (lf 1126029657402867748) (lf 8523604059) (lf 8523604059)) (lf 3506487) (lf 7896107269240841109532))) (node (node (node (lf 40133852274697) (lf 7600896320263237877800) (lf 40133852274697) (lf 40133852274697)) (node (lf 96718788214909369626001440) (lf 891787497707962376) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 140203907735759) (lf 6198808649475800924176)) (node (node (lf 84628054252200188107210760) (lf 9150485875051465343020) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 7583965263) (lf 130849265975310) (lf 7583965263) (lf 7583965263)) (lf 140204713140459) (lf 7526974227183351070744)) (node (node (lf 33538124898317) (lf 9371873829932193398836) (lf 33538124898317) (lf 33538124898317)) (node (lf 5973401673) (lf 4563714084) (lf 5973401673) (lf 5973401673)) (lf 3244303) (lf 7895918118056491204636)) (node (node (lf 135252682408119) (lf 74775448289288) (lf 135252682408119) (lf 135252682408119)) (node (lf 14966972575) (lf 4563812394) (lf 14966972575) (lf 14966972575)) (lf 3195211) (lf 9371909845535072895004))) (node (node (node (lf 9887797121270329483268) (lf 8043708250025619996712) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 4899512325) (lf 1071931485487398920) (lf 4899512325) (lf 4899512325)) (lf 1153054011731607728) (lf 8043537100045640073232)) (node (node (lf 10478164998020239958036) (lf 9371909854331165917228) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 16174948497) (lf 945837291111481364) (lf 16174948497) (lf 16174948497)) (lf 139105067180253) (lf 6420241640352802766872)) (node (node (lf 130854635831471) (lf 8043681236124437119030) (lf 130854635831471) (lf 130854635831471)) (node (lf 16711885001) (lf 115454224252964) (lf 16711885001) (lf 16711885001)) (lf 3440925) (lf 7379472334386467536924)) (node (node (lf 16711622837) (lf 4563697697) (lf 16711622837) (lf 16711622837)) (node (lf 1810641) (lf 1126008766681628740) (lf 1810641) (lf 1810641)) (lf 3490139) (lf 9298059819944828796958))) (node (node (node (lf 1543675923) (lf 6715425585324827770924) (lf 1543675923) (lf 1543675923)) (node (lf 57729259970569) (lf 4563697676) (lf 57729259970569) (lf 57729259970569)) (lf 2023543) (lf 7379481334988652527632)) (node (node (lf 1319057) (lf 7527172397661583638574) (lf 1319057) (lf 1319057)) (node (lf 64327672045637) (lf 81370840334356) (lf 64327672045637) (lf 64327672045637)) (lf 69827243663423) (lf 7822203197156533583896)) (node (node (lf 16174686381) (lf 9372080996614564446262) (lf 16174686381) (lf 16174686381)) (node (lf 6241869853) (lf 1071965570347876388) (lf 6241869853) (lf 6241869853)) (lf 3424553) (lf 8043591149838238384156)) (node (node (lf 4094074909) (lf 115454224400417) (lf 4094074909) (lf 4094074909)) (lf 16577847527) (lf 3482023) (lf 7600833269868454576168)))) (node (node (node (node (lf 4630683653) (lf 7896017203845363302440) (lf 4630683653) (lf 4630683653)) (node (lf 8523341855) (lf 666607514191822856) (lf 8523341855) (lf 8523341855)) (lf 1957999) (lf 3506559)) (node (node (lf 47830836387863) (lf 7527109346167288709164) (lf 47830836387863) (lf 47830836387863)) (node (lf 61028197556295) (lf 134148204068876) (lf 61028197556295) (lf 61028197556295)) (lf 9372058511608756486326) (lf 7600959357463881646096)) (node (node (lf 89464347826477860678565896) (lf 7600959377255090946100) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 103367511432038939215151126) (lf 1062931982679621654) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3219847) (lf 7527172385566955733016)) (node (node (lf 103366442524820) (lf 7896161338824648720460) (lf 103366442524820) (lf 103366442524820)) (node (lf 6376054815) (lf 4563746854) (lf 6376054815) (lf 6376054815)) (lf 3408193) (lf 7896125283639350624284))) (node (node (node (lf 110511187435657) (lf 7600959370658021179432) (lf 110511187435657) (lf 110511187435657)) (node (lf 2105535) (lf 1071931485487136776) (lf 2105535) (lf 2105535)) (lf 140203773485231) (lf 9371648630159615164432)) (node (node (lf 7969822190145161576584) (lf 7896125292435443646508) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 7583965257) (lf 108856349081614) (lf 7583965257) (lf 7583965257)) (lf 139105067032763) (lf 6198817661073102192664)) (node (node (lf 59926403915789) (lf 8043744285419708792884) (lf 59926403915789) (lf 59926403915789)) (node (lf 8120901717) (lf 137447141064740) (lf 8120901717) (lf 8120901717)) (lf 3440913) (lf 6641584557038233780252)) (node (node (lf 3825655849) (lf 8657600524) (lf 3825655849) (lf 3825655849)) (node (lf 1056863) (lf 129749620391978) (lf 1056863) (lf 1056863)) (lf 3457357) (lf 7527028273677414498334))) (node (node (node (lf 43433863553039) (lf 9371900844932887904296) (lf 43433863553039) (lf 43433863553039)) (node (lf 47834058006599) (lf 8707754990291166740488) (lf 47834058006599) (lf 47834058006599)) (lf 16443662547) (lf 6715389541134645952528)) (node (node (lf 1302559) (lf 7527082325669036064814) (lf 1302559) (lf 1302559)) (node (lf 1522266157712302098) (lf 1125981278890655764) (lf 1522266157712302098) (lf 1522266157712302098)) (lf 139104664527037) (lf 7527046284777389129752)) (node (node (lf 3288719377) (lf 7896125297933001785398) (lf 3288719377) (lf 3288719377)) (node (lf 67626341195851) (lf 135247849472036) (lf 67626341195851) (lf 67626341195851)) (lf 3359007) (lf 8043555121041219354652)) (node (node (lf 1531963) (lf 115454224138273) (lf 1531963) (lf 1531963)) (node (lf 1990887) (lf 130849266532420) (lf 1990887) (lf 1990887)) (lf 3408225) (lf 7896161313535881281566))) (node (node (node (lf 5570224147) (lf 7600869300864496861228) (lf 5570224147) (lf 5570224147)) (node (lf 118761216090310) (lf 130849265975308) (lf 118761216090310) (lf 118761216090310)) (lf 69826975031351) (lf 6715425569931664982032)) (node (node (lf 2751766533) (lf 9371864819434403758126) (lf 2751766533) (lf 2751766533)) (node (lf 102762974726248130400518164) (lf 9002956945263654748180) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 140204578889967) (lf 7379508360984463310872)) (node (node (lf 32439284441139) (lf 7822338323837052616762) (lf 32439284441139) (lf 32439284441139)) (node (lf 6241755165) (lf 130849266286628) (lf 6241755165) (lf 6241755165)) (lf 3309867) (lf 7527091322972686172188)) (node (node (lf 12685107357) (lf 8657895492) (lf 12685107357) (lf 12685107357)) (lf 66528037642313) (lf 3375481) (lf 8855211866882985787432)))) (node (node (node (node (lf 1543626759) (lf 7379517376979811090472) (lf 1543626759) (lf 1543626759)) (node (lf 12819292319) (lf 666607518621007880) (lf 12819292319) (lf 12819292319)) (lf 69826438094895) (lf 6420151563962208682000)) (node (node (lf 118208171548823) (lf 8043618180232095678508) (lf 118208171548823) (lf 118208171548823)) (node (lf 100949364644900102929432590) (lf 1071939182068416526) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1153058410315284696) (lf 8043699229632225706000)) (node (node (lf 1342104577880981547) (lf 7600977391653600460852) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 118211661586583) (lf 82470351962134) (lf 118211661586583) (lf 118211661586583)) (lf 3318163) (lf 8043681219631762702360)) (node (node (lf 30239992635415) (lf 9371927886321861476428) (lf 30239992635415) (lf 30239992635415)) (node (lf 14967070935) (lf 115454224400422) (lf 14967070935) (lf 14967070935)) (lf 3547567) (lf 8043708243428550230044))) (node (node (node (lf 109961364504713) (lf 9371846801737359360040) (lf 109961364504713) (lf 109961364504713)) (node (lf 1515697) (lf 74771354402824) (lf 1515697) (lf 1515697)) (lf 1974385) (lf 6420223621556246741008)) (node (node (lf 14698143901) (lf 7822347323339725979692) (lf 14698143901) (lf 14698143901)) (node (lf 14027448521) (lf 6979878926) (lf 14027448521) (lf 14027448521)) (lf 9298289549712696230074) (lf 6715371531134182948888)) (node (node (lf 25841409253391) (lf 7527109351664846848054) (lf 25841409253391) (lf 25841409253391)) (node (lf 8120901657) (lf 115454224187428) (lf 8120901657) (lf 8120901657)) (lf 3375385) (lf 7822176177757792567324)) (node (node (lf 3825639449) (lf 945837291111456788) (lf 3825639449) (lf 3825639449)) (node (lf 761889) (lf 137447141605418) (lf 761889) (lf 761889)) (lf 3227987) (lf 7822194193255813709854))) (node (node (node (lf 9346855575561) (lf 6641611587432091074604) (lf 9346855575561) (lf 9346855575561)) (node (lf 1468220762757849094) (lf 81366276538380) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 2007157) (lf 7822194185559232315408)) (node (node (lf 999903581619609750) (lf 8043591159733843034158) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 119861130461395) (lf 81368424202260) (lf 119861130461395) (lf 119861130461395)) (lf 9445872513900345131196) (lf 8043555118842196099096)) (node (node (lf 3288670225) (lf 9371873831031705026614) (lf 3288670225) (lf 3288670225)) (node (lf 12765696389844770185290) (lf 115454224400420) (lf 12765696389844770185290) (lf 12765696389844770185290)) (lf 3490079) (lf 9297942725255005323292)) (node (node (lf 16845873339) (lf 129749620129825) (lf 16845873339) (lf 16845873339)) (node (lf 958569) (lf 1126029657402867780) (lf 958569) (lf 958569)) (lf 3514795) (lf 9371909846634584522782))) (node (node (node (lf 29139004497941) (lf 8855247897879028072492) (lf 29139004497941) (lf 29139004497941)) (node (lf 181425459019851) (lf 4563714060) (lf 181425459019851) (lf 181425459019851)) (lf 140204444672231) (lf 7896017190651223769104)) (node (node (lf 10773132750418941878276) (lf 7527091336166825705524) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 9003002018649834406036) (lf 82466190950422) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 9445881521099197104318) (lf 7896017195049270280216)) (node (node (lf 1378133375436873746) (lf 7896161328929044070458) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 16980353243) (lf 1098993765584617508) (lf 16980353243) (lf 16980353243)) (lf 3522863) (lf 9371765730346996776988)) (node (node (lf 16980091061) (lf 134148203773985) (lf 16980091061) (lf 16980091061)) (lf 16846282987) (lf 3473785) (lf 7379481348182792060968))))))
set_option maxRecDepth 524288 in
private def p17626 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x30fe1a9808c98630e1c10180d484bb009c12e460f87ba183a614c079169127764e7859c8c1f0f9c1f28b608c1302cc04545fd8bba185a12fc0230532097a2fdc5ed0b3517be1088c308a4f038429345e181c63102066c0e30199177e1058c3e82bb0ae40ae458783de161a0d6c1c70359176e19c8c588bb30dd462944c981c613222ebc33918dd03ae28480ea8ac30acc2b045d581ca318a145c371051507ce28281f28b3f1424623449b8a0e126a24cc5070931034607180d081a7038c06944f18a0613c2279c50309e501a6073806880cb039c03244418a121102223c509088d02c607280b0815b039405640af81ca02ba262c5050989164e2cf85928aff167c2bf45558b3e15522e7c5df0b9d16b62ef85ac8abf177c2af45bb8bde16ea2dbc5ef0b6d17262fe85c88b8b17f42e245a98bfa16a22c6c5fd0b19173630485cc8b6b18242da45918c1216422e5c60f0b950f162f083c48b37176c1e245158bb20f12289c5d7078914462ea83c4845f166c11740078a26001a287c515000d036607080d881b7038406d406781ce019a06ec0e101b9131e1d584c68a17142c635450d8a1e30a2221c50d18d103be077844281db03b462d40cf86de033a1c0c50913b903a6162838080db03bc036406b81de01aa06fc0e901bd113e288844e889b1444226444b8a22112a0b0c50902c102e607680b8816b03b405a44e58a1a1392253c50f094d14062858500894b143c25244a38a1e128a250c50f0941127e287849e89ff142c27f44fd8a1613f2271c50d09c5138628684e089bf143426f44dd8a1a13722b7c5fd0add167611783c50bf616722cac595045d31fe117859f0b39160e0bf81250aeb15d42c142a787c20f8c1ee8b62854b0a9c1e582a48afb183c2be4c1f88ba0f6a600c0231801146e28d80068ba7307c08345318ba614c263ec25f17f615c22fac0290b4a2fba211c4230b4517962fa85e498f7146413f4c79820e1476003851d0ad51486014852098ef168c63ac4e9084717d42f284228c0b097c2d0c0070b42181428a4c7389d2108a638c5af0846178e30285e28a431484083404f801e013a637c0e301020704058415d805e05740238c4898db118c1ed45e98b6617a2635c3a30a01047e0d081d9020e2fd408f4c698406138a633c2c506fa0f4a222c5090889131e076809f01bd110e166806a81d7056422140d581d603520f9c1f3098d31961a183a7057e0f4a145c24705660a2a622c3c5188a03722b0c335048e09c2067c0e303d6033a293c0d906ba149c2b04c638666025c0564c6181ce01241bb80d298bf038c0f8804701a5317622b82f905c514e61e285390159316e1a380b498b302041ba85888a77177c29d44c986f207cc26445538bbe154a62bc45307b5315622b8bf88a5314a42b0463798aa18dc026866898ab0124025875898a3038c6284c53866e038c0e2808118a302c42a680ce989f038c03d80ce989b038c067458981ca16222ccc22f015e16642a1c5fd0a85312e2cc822e9893039405880690a6f150c2fe85368b17183c2c54c25984a03422a3c5df0a8d311e0ac8446988b155c2ea460b878a14e62a185fd0bb1149629285388a4f14a42e844c98992182c2938553019d27e62f585578c1e155a2c4c0b10a9a034a2b4c569181205ea053c0b3014d14f6294853c8b0f038c2c44195832a161c2a0454d8a9a18242a045ed8a4a17b22d5c5ef0b5527760b182bb088d181e30486068bcf27741f689f88a9314a42a445c1800e17042f3851a8b7f15cc2df43ad8a160eb41e944758662141c0dd820d08ea310e117849b0a461662620cc2501a530ce1e28c3305ed30fe281836b095608761e2821d09e130f61e28c15043b18342ea42199856305a0fbc0eb03ee086412241ad843a06b261dc45507b50e061c0828c88a3144422845978b2e08ba615cc2b045d30e6306854a986f07640bf4c35866230922fdc5290bc1148e29185fa984b0f142a686090bad1ff641482150ff90bce1b582f2819b309406645798c1215e2179c38b05e5064e102819285e70cb416983c505e630ce2eb85c38c12170a2eec5270bba0f12618c1b508ee30be1178c1518571654306c60f0c19064e0f381b502ee08bc61581928b0f18242c34c2d832a08bc615c5870c12165a614c34f094927564ea89d10489309e1fe84148b13034c0ca854f0bfa1622612c553045e149c2cd45758bce15d205bc0ed016d14b629686050b5d308e2d885be9843017429785a2983f01742b3852f8bea14ba27ac503072a13d260ec3ef07b5145e2d085170b5e09ea24bc4f707de125a60dc3f1170930662db85ef0aa1305e281839909e9305628184f4982718242a645c78c1e171a2dcc5eb0c1e16e2608cc070ae112561f784948b4b169412d4c0f84fe3016602812497fb04fc09245a78aee147e003851d8a3e14722b6cbfd04b514862b6825f0a42169a606c6050a5915962b281068b4b16942e9856a85b30b64605c25f0b7b168430285bc8b6317d42d84603805204122c0c021028a041a2b2c5650a2e16040bf452b8c0614aa604c5e70b05146600385b10bea1462603cbf3020530162bb85b38ba616ca601c297180309fc5ffc25f17fb16bc5fdc6050b4115ce2fa857297f30c7c1724bf7820e2fd62b88bf38c0a15925f8c29704bd2fbe014810682c30adc0b083f90889) (q (ReplayFast.packedGroup 6 0x17ba2fdc0e70bf50876281821c9843004c6104cf5855e33d2075c50501d534ee29d80649a270f8453a4a3587c228d264ec13f193912ee26584ba975b0f845d64ab987c22ae2012c0251a2534e615985e0984f132c61345c18342316a2dec3ed08db0f84584430d88aa11b212ec5bd004e0c3412e85c08c07065405841098212180a16cc359052e0b622dec253049e16f212ec24d04b930e661c8c149a6f0fa41f68b5496a30fb4285c3e116a110561eb84cb19be12f420a82350a1534d60e381ae9a670fb46964d3187c23482697c3e117112d1e1f48b469a5b0f845c54d2b87da34a61f08b3498770f845a0458187fa30ea28ec51d0b01086e265821b19bd11b6265846c9a4f06842c04ba987c22ea2692c3e9170f0f845c34d2387c22ab25bac3e116e92e4e1f48b929a430f945c14bbb87c22eea68fc3ed07c22dea0bfc025033e05fa68ec14302491596012819f03b2159268dc35903b2303a68ac02103b2345260fc3ff183d34662a48618864712341ed40dd982a03742948618852b0a54191421b8976086c2804c79804a067c63c452f804214ba68bc5b70a8934562d38bfc9a27067c0bd4ae185e22b82297c51f0a5d15960a085649a23043c0814c0185323002664c5b70b350bd62e282f484bb009c2d0825c990330845374a5f8026297a610c011001e2b3252fc01714bd16f612e85bd199129ae5358013167500f601e80ef00852b8e17582e915c5302e0118c2104b515de00c8c808a5f15dc623405d8a5e017216acc0b05a9343e1348a349a1b0074135825a9a17009c1868c0b19910976186825c83fb06640fe808a85b30c3401382d89a1300b433c44b7896e07e42704301878e0f241804d07879e0f441804d0589ee12ea3e2c6fd012e1f12681c37f09b9332603b8cc899ff0d2c24f4c6381ca318a2f7c5030bdd17ee28485fa988703946214cd581ce335265dc02519750876070821c8bbf0e3c2ef4cf3836e33ca4f3c0e513cd33861568ce0999f039c6674cb183ce32c20aec33d02b933d60ac8cf4846f0ffc11b44c98a0a132267cc46719fd33c60e98cf889230cfc67841c98392124224bc459092d32f622c8cbc99b300a408141f386f207ca111c22319b1329e0ea8ca6995b0b3c6564cab83aa32aa25cc21b097107461a881d088870e1c2214d0186760fdc24d4cff83fe073c67ec4e1079a129a67dc37f09c133e61a584a6896b07e425a84e099ef05642224cf5883a1112679c2150666026423b8101015e06ac2c5853e99e3071424d4cef81620bdc2e1854099d312ac6744ced88a6339a2fdc2bb0bf60e02675c46f094933a610584f098af0fbc62b4ce787de08f2672c40707b5318e19f8c6299c700bc44a4cd583823352121c30b0485310e0e2833f18853356016815f19aa02c264dc093036127a62c581a893cf141c0e2833f1936126a4d8c9ad15a60bac5b349ad85d20bb45664113822626c408689ac8227042c08989e68843050c21049e193d206144f04ce1865e0e4c1e2426384c60afc13245318a62049266fc3fd08aa132c25f4cdd898e0d1c04f82330169336e21582c1089d33661d884fc99af313406c85570a9533562a18c4a99a732a40694cd1873a085c06d4c8380e205ea0bfcc8302fd059e16181668a6f058c15d8444865314dc033432586520f241924ccf856a0dc428a4ccd86920d041314ccb868a127a664c30d05a9331e02d852f0b46096a662c37f09c5059e0b3806a89730e8c25c84fc998705a42284cc1873e3302611c35918450a46108859c851f0a441e7828e99830d0c6334cbf853609fa050c21f01420eac06f452d853609fc296805c86470fcc1914433858210cc0b4844e882b0f5420a8411058e113a65ec3ef09ee124a65dc19f00ea32e628e8104996f0d142524cb58642116c1704cb383a6129a658c205036a165a248c09d016908861d48221092213f2657c35303aa02e2656c17500d932ae1a980b486470c8c1324ca98a9a02b2653c353094d307635e881501021cda11bc4591839077e11b81de98cf08dc6334c65846e31920fbc23703ed0f4e11b83d2848b08dc1224ca58046096a10ec39d042e0872651c60d09e532860e2833f0936111464fc5ed0bfd32760cf80250ac9326e29185148a6314c402e4c05805e31224eac299004615b62b6827a8bcf304c068452181b214a41e2424383421482120cc0504f508de11b85e6847b0fec1ed42378486090411e823707c20f8c4ea42fb85b60bea2f9c6070a25130e3068c1481d7056407585eb0be217cc3068c7f0bba130c2794c998bda185264bc5bb0c2932562da85349927072c2524c9181ce166c28a85250a86019c11480b083a300ec0e880b8991f11741b282e28bcb168412d45b1852e09ea202c5e50b6215cc14d8143080a0482091c5a70245323602b806699170d9463545b9853e16e42224c89858e114256ec2e915b9321e10a8c2b985613ca202c27b080a1082642c00d144d320e604851a8aeb048c2ba817c9903005c56545278722149a637c355060631ae22e82e48a2f0a5c28b8bf0984709fc61182d68a6314c42bb45c18b820b52634c3dd16c1041e0d28025020d318e0e2859c98b704fc010810697ef2fdc0904c598166010a629c019001628fa623c13f024131062fe84f297ff008c14c8bff04f505ee28f858502f5077e0ef81e10489) (ReplayFast.packedGroup 6 0x18342ab85cb01b6015432a806d00560ea443c83370bb2144c36882ad006e21ca1d4c20103f207fc43882091a82274443e83a911060d0625584f305360d7a18dc1ff040235b443d82030e920dd46b7834110f1070e0ff82011ada21ec0fc88710412080c3a4850701c608e40f28c4d00f60c6c43c8d65066e03b40d680930386311432a431b83fe08046b6887b03f221c410482030e92141c11c81e5070635041a089d110fa0ea44418d67067e1b4407680930636335a6b3c20103f207fc43884ab0412080c3a480e30476359c33384f310ea105c20c887f1ae3102c2264d6d840207e40ff88710412080c3a4850701c608ec1988d710aae35cc28882af055635b26b9c23b03fe0804101874903f221c41048d710ab61724198823106ea0dbc43c887d1ade0f241a683490da221cc04b8257063211bc2388883096213f26b7c20103fe080c3a4836f10fa0da46b783d29acf038c30b85dd0562359a6b7c20103f207fc438820904760e7c1d1887b110611c46b78c170c2e157c6b8c0db00aa359a6b7c20103fe08ec20b8419089e21fa66bccd700f60bf2251c46509451ee6049820103f207fc438820901b2156460985290aae0f4415483cf04061d2407181e506ee335c068807b0092195416782cd058621fc43988770a123384288887b06760cf444086d108ca1ee419082fe838707942948557040207fc04282e71aca01ec11c823b038602e401b8873066a35bc1e28509137e21fa6b7c20103fe08ec15982b71adb21d46b5c87f081632220e1c3d106a60d441a3806d110221cc43d80350a0e1f9467081c310ee16540b3815510bd06b64388209047208ec06c80db012602d465580ed07a20cac1a8888110f621cc04d886f1ace141c438820901c2079402982b910be144c60980d100c216740e181ad0fc935a61598513182603440248d6780d619526b2c7a70da2020443c47a7810a01fc36d415780a6055c03347959aca1e9c3ca836b0f311e9e1b683710f4d35961ba837706de2662622c0e1056201541cd8c449ac7333c2d485608f730d4c0ea84a28f6b11dc27840958f6a0254365809b0d7d025604a809710491ed63dc86b701321ed214fc393053d3586072833f0bb9357e1bd8d5d85b60d9a694c25701320c62457c3970136335a240c481196d0aee15d88ae943306fc50c4d0f8b5209cc1f08270980b020c6024ce3812e02ba602c2b9037e30125e5c0f1176f165c5aac5790275166600680131411085e281833301ca085c04b8598949329245aa4a41821a28fc1348a40942f043450b4bb3945e343c5164bab946a28b25d0cba107c62cba5bfc1eb03e207bc4384afb81e2161a571c85306e221122d3c12b0022169c0904ae185a627c41794adf83f2078a524c3e9169126c64d88b5f16fe0bc45674a3995c22ecc1768ade94472b8c5dc41919446060c0c88bca94472bec0c28ae89433020c05849b987da2b62153c2a7170526ae6948b2e8ccb19945a141dd81a20774098812b171d22b61f28b3a8fef08bc2a98c4c85eb0e2c169832d05ea1452333c38d055626e2332c3ed176d198e4e2810f13550c4619583d101ca0c0c331807f010221f443c887310fe0e2c1a58509078a145444085490a4616a40e283f71a02199c057831104e5198e1e88a190056199403686628ccb00ac19583d101ca0e2c33283c50aaa01b40678ce30cb1199601583d10a1222b4019802f0fee28143324a198656039450c838b14460f141158c50944715542a480cf016206fc4384a19865621f40df8c50915f058c033466781ca00ac0368a191446198c1b7838b0cce141c2898c13189a01fc439802f0ca9199e457802f0ccd198e455802f0cc5288e51188ad0576196a511c02f056e199250cc8a9005e19824f7c29b175609fa052c0b30149061e4f78a2b1472061c50a49ef93de29240c88a1893df06140c18a2293a327444f74d4d93a235326a0c9d11a8133064e88cc083bf27440ef4c6793a2319a632c9d118c90eb64e883ac87a727441e9424593a209126adc5030422312a652c2990b43008c2d08ca49ab30c7464542dd88ba0b726abc12b0241355603f871a98e7140c2ce4bfd8ffe18fc01786ba8fa3014c02b87d093b7276c5fe4bf58e921a9c04187528adb0a5c2b641038216040a4fac29b028631ca4edcbf518b527464ed89d107c627d24edc3ed07c2276a682c4591a09354e0198628804b01d40124d5180022fda6a7c38701a930fe1a58c3e985f30bc05a4d4786aa317264cc4a5196e0d2c1704c2f868e0d341704a0582e201b24ffc44f19da11424f7c34107060f4a4efc3990a06058c20c8c2e892b13fc24a84fc937309e41b685130b9a0d7a14fc257053d06c620c8445193213ca04ec09d036126d64da89df025626e24e1c2d306b926d60968131136926fe1678d46937b26f44f789bf05e228124dec9c3137a0bb44ff49c385d20bac4e14d35843e34d20bec321191503e607c817c9a9b0dec1d183d2975716bc56ec5e318e52b6e56d8b9f174a0bb456c4adb97562b7456d4bab85e20bac5d54d4b83ce06f42ca4d498afe18626a3c17500d50b8e22b82e29a8b0d3c24f4d438826103c100838309c134161ff8d049a830dec1a0839f07a509f6142827c9a7f0b2c2074d3d86a607542524b9787da2e5a570c2e915c1097603b825c97130fcc5c445ef872a))) (q (q (ReplayFast.packedGroup 6 0xf6c2e4846f091a34a4437406b847608c427f84d10899014610081ff047601440af887480a300dc03583d300a208040ff80391102003c43982030e92025c1ce83950f7621ec4e8834710f235940488247014221bc2398af2812f08040ff800f10e60acc01b806b07a607e4438820b0072220419d804f04061d2407181e5078a14442aa860d012e105c60a847110f627441a38d651899025e11d844e811f038c1c78d6880d708040fc81ff10e2082c00788730072220419d804f04061d24071823b070a136c1bf8875089a21f41598417095601561c78c4080a308040ff800f10e600e4440833b006e080c3a480e303f221c4237805507a60e141c1837f00a101561e6846f040207e40ff88710416003c439803911020cec01b804f04061d24071823b089e114420b84d10816339c43a845b056630f41c7836710f900e6027820103fe003c43982030e92038c11c823b089e114401c84d70816220c2538ca7094221d4195834b068a1b446b28ce708fa0acc43d886f072a06e404c853880a321d443c887d0566177a027c1ff04021424281850710fe220c4408039847608e4227845107f610a426b83db08f2128201bc20103fe003c43982030e9207e40f2823b006e21d402780390a06220c1d883a30191013e1e4820103fe08e419a833b10f2220401dc465094d00e61c480e31ad100de0ff8201006e195411d806a806f07fc10081f910e2080c3a48389001e21cc071823903ca0ae401b80390da20cf401d87bb07620ebc1d5888310ee21ec28182571a1e145201dc3c907120f1c104803b00aa21dc1d683a7110621ec28180970a4100ee06d855d0aae1494288822d00cd00e60f28203040207fc3a481f910e2003c4398039189a01ec11c803705720e24071823b009e1eec0d6803b03a21572027c3c907120e941d883ab039221f4441887b10de12ac281820b065e17f43da403b85720f241c483c701c601540d688770aae0eb41d3888310f6140c197851080730ae4438874907920e241e380e30a96155401c860d0b9600ec3dd805510ee0eb41d3888310f6140c19783c4806f21c43a483c9071200ac01786d1016e02e4049807b189a152c01c860d0aae172c01d87bb04120362007c203040207fc3a481f90472079401b808f0caa013c1e9811b189a034403d804910ea003c01580b91aca0c0426b8292801f07940ff820103f221c4101874901c600dc0478655009e0f4c08d8c4d01a2012443a800f071208ec028888307620eb43dd88770412036c158855d0a4a0aec0ab887f10be10c46b8405183ca07fc10081f910e2080c3a480e3006e023c32a804f07a6046c62680d1009221d400783890a0601441d283a119821eec43b887b19a2070c158855711021444196833310f2018e3688465194d01460f281ff040207e443882030e92038c01b808f0caa013c1e9811b189a03440248875001e0e2443e84ab00a203a443d83ab0191014610081f903fe21c4105823b0ba2173c29e8617057613cc43f84171ae1003e00783d30712018c18287bb074a0ec41d783ab10fa220c43b887b041612ac02880e90ba2173c2c9861703b61ed4641430587a60e24104805510ee31941d683a110f6220c43e8503095603a42e885cb0b9e14a4288861701b20c1c27840e986ba0b4c0748878823721c41e983890a9618342ab85cb007200ec3dd820900aa036443b8c65075a0e8443d888310fa12ac278830f06b900ee1c483a507620ebc43e888310ee082c1a040398a96172c2ab860d0aaa21c43a4838901c600ec43d80390f760e941d883af10fa220c43b8503041612ac27882b106ba0c141e2404f83fe0804101874903ca08c41e4832b069e0d0c1a8804f110221ec36881c50235074629282bb10fe057e2058450823731342a78543015a175404980df0f7503be015811a815300ac036408f847603ba01dc38910e20eac3dd80398412036a01bc203040207fc3a4823903ca08ec1e6838509a60e0c1bf887500c2153c2a88c130a86149401d8039006e023a01cc74910f21b44036802b0072175c3f2403b8e9221d4054887d10f2038c32a8049056a00ec04886d114ca26cc19c851306ae298a01dc03b011f023c05c403b805600ec034815f0fc902a603d8d650172074401580370fca195402482b502be01a2030c0d1189a012403d8d650caa00dc05c404f86920d446b2401f840207fc00381c310ee07e4438820904061d2411d836907720dd41b7887910fa0e846a083d310f60d341a486d110e6025c0e280d90ab6150c671802b005e01b432a4007840207e40ff88710412080c3a4823107960f44003837706de21d443e8c6705920b1c15e88730caa21fc43b83f700aa036c2ae85ed0a6e105c20c8883096213fa003c2a9040207e40ff82030e92141c071823903ca0c6c00385590aae304c2888c4d06760cc419f807b10e621ec36882c501da1ee443a400785520f3c43882090a0e038c06d80071826144c19d833110e621ec63282cd10ee015432a400790e2082406d80d9003e0aa428380e303ca0344626807b001e01bc0d680070da214ac631833f015201842cd8655009e16ac16782cd10fe21cc1fb824904e90c6e28380e303ca21e419b8513078a304c2948c4d00f606b46b241c3840207e40ff88710412080c3a4850701c6079411d8d6d10f60c6c0e1854b1826) (ReplayFast.packedGroup 6 0x8040fc81ff10e2080c3a4803710fa0dbc00783d1079e08e410584ab071e00e44408465094611bc278861118261734067835d00f600ee16882fe80730e3c10081f903fe21c4255820b04061d241b78509001e0aa4071823903ca08c400387bb007201ec01d86170bba358419886d1019221ea01dc4f108e211cc43d80a110dd00e61c784ab04160dbc15480e3019e013c60984f10a2611bc239833f10de02743684037801e0f441e78203040207fc3a481f910e2007c44080370952134426684b11106082c01d887506ee00e417d887a809f0ddc15480e30c22185c60985dd18c20cec32a82cd10e500ee15482c9058a0af432a887310ee058c1fb8399036100de10081ff003e220400783cb05520f3c118803705920b1415e865510e621dc0b1833b07ee00ec26e8401088e0d9c2f582d105b6171c43d825707260c4c237847109fa220a01dc03709ae0a3a01bc20103fe007c00783cb079e080c3a4887506ee00dc2318d5d09ae08040ff88810a12003c1e883cb0552080c3a480e303f221c40f2823110f60cc401c888309fe125427e8c57086a10dc43b885f0726081c0ac8007078a318c3dd85550da2313c0e440398662142400782a9079e080c10081ff0e92038c0fc8871041611c41ca80ed187a0fdc20c8873057e21da01bc203040207fc3a4887506ee007c4408509087e003c1e582a9079e038c0fc8871047608c426e803709fa220c105841307f60d9c16d887b066211c41ca8c3d0836053442f4037887e350c1e583cf07aa0f641fd84ff06ce0b6c249401f801e0f4411c803a801f07fc10082030e9208e4007837510f2007c440834b0075007e10081f903fe00dc44182030e92003c1b7887d06ea21e46a0837710ea0ef41d9836903ca08ec118801f0f760e941e98349069a1b446b581c510e621ec238887104160fdc6808c430bee0564306885f182a105c0a74037840207fc1018749001e0dbc43e837710ea0dd443c823b1a9a0d241a5834d10e622043688d6b038a08c410081ff04061d241b7887d074612c427f84fd07de11bc20b837510f20eec1fb8d01194217fc0ac85ed10be110421b840118da340a007c203040207fc3a481f910e208e4118800f10e600dc027803910fe023c441806b07a6134c1c184d906fe13fc253887d082e22041fb80db00a221da035c20103fe023c441800f10e600e443f82b7006e080c3a481f90472079411d8231065601ac054834506a621ec3688d65062212c427f84fd082e120c4378099037202b42a285ed023205843f240a9840207fc03588790656023c441800f10e600e443f82b7006e013c101874901c608c444083f7015217741e285110c0217c42aa85cb016e21ec07484ff09fa105c23784450452126a074c20103fe12a425889c310f902de101820103fe1d240fc887103ca08c41a386d11aca033c07484b110f902a610081ff011e220c01b82310152105c27f8501095a12c4257887d071621ec24783da815308040ff800f10e600e443f888107ee01ac0478883006e080c3a481f903ca08ec11880a910f60d1c3688d6501d212c405b40e989fa11bc0e140a9840207fc439888107ee080c3a480e303ca08c41c58393072e21f443b87bb0962088c27f83ef086a10e442f815908ea0c8c437406b840207fc0478883001e21cc01c887f056e00dc11889d1069601ac1a6887b110212c436883f709fe13f420b846f1942279c0ac839310be10e443b408f840207fc01c887f006e003c439808f07a602a41a5888107ee03a2054c037011e0f4c195820103fe003c439803910fe0adc02782030e920794130888107ee02a420084d102ce0e5443d83470da235940488afd09d613b42488c9f0881059e20080e30bba17ec2f886550882167c20c885f02ce21da130c32b01c60d141a9887b1aca0e540e8c3c50aaa3132047c04f040207fc007887304061d240f2823b070a0e0c1bf887510f221f419a808e815308040ff800f10e60cec01b804f04061d240f2823b01520f4c1c2837f10ea023c43e40a9840207fc07481f910e2082c0078873067600e443f82b7009e080c3a480e303ca08ec1e680ed10f60d1c3688d6501520e743dd80a110de11cc0e1c49102bf17e408dcc13189902a60e280e30a2a318c2a18163015202c2076c39508e2177430b860109e21264254845f09b903a610081ff001e21cc01c887f056e00dc1c189d107a621ec1a6839508e2279c36840db882e08040ff800f10e600e443f82b7006e013c101874903f221c411c81e504760f4c1c2838310ea21e41238335011e220c21c885f19ee17c42a985ad019e09d403d8d65005602e205bc87910e21d2443e887310fe0adc3688d650622033c43d8551068a17b444085370bb202a6054865480d708040ff800f10e600e443f82b7006e080c3a481f903ca08ec4e8887b069a0c44368405190f20cd415b80e3071a17741e285f10aaa058429b80cf0fca19546b28035140900e601b820103fe003c11d8051110601ac2128429085e00e405b84508193027c07640b7840207fc43c887710e607e4438823109a2102c27e887507b6091c245887b04c2095c5e08097979e07645d84039840207fc007887300a2220c01b806b085e21dc1568429084a00e4440833b009e080c3a480e3047608c41c189d107a621ec1a686d108a20e4c268851509fa)) (q (ReplayFast.packedGroup 6 0x280461e4207916a22e4444889710ea0806169847702ee2f220ffc88d0db62324108847701ca0db461e41fd856626f41458371199107ce3a587510e9e02443ac87950eaa1d4c10882b3137a140c1ca8477187907ae27084e308c208f20edc3850812138a0ccc1cf08ce06620e2cd650389074633283e71159072622a83fd097501de03b82d8838b11ac6578bf483870fb452241bb867233ba051c0b3014506c60ec8574835b31c465f41ab87e60c74172816785c2099413183a106f633341e9416383ce05dc65881618b22076a0afcadb021626c20acc15b03da08ba0a7c3d1079a0a320a6c1b9013202b20a5c3930666039415682570a22171c18a412187420af41e940a987de02a2084c141024103b614d828504f503a62e4861281bb067408440db83fa0232067c2f9191d03361e083bb19a503262a680d2816f0e543da40b581020dd46548c4c80d70e3c28180e303d601aa055c17313fe32ca054c4f707fe10ea050c1b7020206aa04fc2b902ad027615c82b70cba05d445d408f8a06079c035c4ab1855018e1ce8059083e0372030cc151a92052a028c2af0b71013e01781b9067a02ba01dc2b9067a00bc0df807f189100e6648822b045a0ca405840378a3209ea01ac45705f20b82015c399055a177200fc0e306f217cc0f9400f866a091c6194007840207fc0fc820304720794438874901c6003c15483d1000e21e41ba801f006e195416782cd05860b2443f887310ee21d42848247007601ec6b280b5017200e401580350b361f942d583f904e900ee10081ff001e00dc32a800710f20b3c43f850903ca08e40fc887104061d2400f83750552038c0e8820103fe003c01b8655058621dc1668873059e21fc1018749000e21e41ba83cb04720794118839907260e34441887b10fa12c4240822109fa2204437846f0376057c6804037800e003c0ff820104061d240fc88710472079401b803b076e013c43982c5057e0b2c43a887710fe01241cc8393071a058c441887b10fa12c42408221110221bc0dd82050199013e0f28239040607fc10081f910e2003c003803700761d2443c8375189a153c2a885230b6e013c43f805110ee0af443a804908060a2a028c00f079607fc100823904620e641c9838d0736220c43d887d0f7612c424080a109fa2204437846f03763402027c1e5040608040ff8749000e21e41ba81f9001e00dc4388c4d0aa216dc2a785c5047200ec00f82c1058e21dc43a8399071a0124123888310fa0a2c17b84b10802117c681403b8e92007c43c83750552038c01d874910f20dd415482cb058e21cc43a8247009226dc2f0403b90fe14240e8403783ca08e44388749003e21e41ba83d10552038c03d8d65016a00dc43f82cb05820b1c439887710ea091c01c8049136e309201bcd6504720f4403d80b9005602d404981e510e2007c43c83750552038c2848037009221d416282bd10e621dc01c85110b36155c2e385ab035a1eec04f887b04ae09c4175831480730e4c1cd887b013e1eea01bc16310f20dd415480690bce14d200fc87906ea0f441da8335066e0cb4439888110f60b1415f82cb090221d443b887f1106082c20c80610a9618346758c14800f003c10081ff000e21fc1658873003e0cec19e80631101007e101820103fe1d24007800710fe0b1c43a8377058221dc1678655059621cc1e582a901c6079400f807b18c215442aa8525006e0f146708399071a21ec441887d0962357a01bc203040207fc3a4800f000e21fc1638875059e195402482cb10e60aa4283822d110201a42328cf100621f9200fc1e503fe08041018749001e0aa4003887f059e1954163887500920ddc1e882cb10e6007c1608877079e038c68382fd08ca220428383c519c20e3443d82db10f9007e2aa80d0800f003c1e882a9040608040ff874901c607e443882390a1200dc43e836f000e0b2416282bd0caa21cc43b838d003e21ec670832f04ae155428a80cf0b5201ec01c827307ee341c2328880807300ac01780b90da1007e10081ff006e21f40078007057a21dc1c682c510e60b2432a81f910e2080c3a4836f0a120f441e582a9079e038c118801f019e01ec01c888106760fdc2ee85110be2172c29b84170832220c27f84a9099a00ec1ae4039840207e40ff887104061d2401b887d003e033c03d800f000e0af443b838d059219541b7850907a20aa41e780e30472079423284a309020bfc237847b11060c841058419185e277c61e80ab0da1007e10081ff006e21f40078007057a21dc1c682c510e6080c3a4836f0a120f4415480e303f221c411c854b18261834289833b1102128c240846f19d2220a003c20103fe080c3a4803710fa0dbc00782a903ca08c443a800707160e341c8887b10ee1eec16182bf0caa21cc024816301a2154429284c700d200bc3684007840207fc43a81f910e2080c3a4803710fa0dbc284800f0552038c0f28231003e220400387bb009e00e432a804900a2034461a887a807308c40ff820103f221c41018749001e0aa41e583d10a1200dc43e80070f76013c01c888306de0f3c07182cd058621cc43b833b07ee09e42ee85110cce17c42e584a919ea0d6c27f84fd10be0b441f7843718da0bfa028c50901c601240688c130a26337419f86d0809f0dbc071807b019e304c2898331067e21ec26386d08073) (ReplayFast.packedGroup 6 0x165c0698211010a01fc38440e981e207b40ad841713621de435882070f49034623780d10ede1db43b586ab0ec60e3c19682d30422026460a80e9062d034607181f1009a034428181b30466154c1178adf03fd04460488111127624d449c87710e02241419682d3071607c40268081013227040b1c0cd0bc104460ad80f102221ec43d487af0d6a0b4c0418ace822307b4026813b0af6154c069808500fe1ca205ac091016a2674424879b124e22f44cf899b01e2064a05ac1b3082e02d404888750ea222d445c87ed0f4e22dc44480e303de0b4c2f78acf02222bd205ac091016a058c0ea87670f2e1abc3bb81ed040d075607181f103aa248c47f89210df2356c19680810a8605320eac1f101c6140c07881d512ae265c10880850fed075607185ef12b225540c9c08505a62b3a0b1c8451022208439d81ed01c617ba05ac22502b6211441088430e761b14055c099065a02d2047c23b047e33f2030c06119ca01ae228823b09bd018667c802b08de117c24e846513fe02ac1ed823502a208ec0b7816902ea101c0ed844b0886331420b8425084e023c281806100d6219c43a87510fda22cc10a80e303de06f410c406b8f2a11bc0b181e300d6064a0b1c7950f322494423899904561a7a035c16300d5064e484882d12ee1e0c115868e82c7140c10584ab182e18443068c130b22077439d81eb0ecd01ae4208793123e25d40de820b00d501863ca846f03c601840f9819304f2058c348890b12fa1e140ea882e82c709e41c78503041612ac60a86110c1a304c2c881dd02c607ac3b441dd83d207720c9c193009a012c31986310c5e12ac0788b7883e708b40f9820b042a23b20f9c503182e18440f98c130f1224444c08693010a317a116c6a30f3e24b442789a103ab012c0ea41f38c2a149430682ab045a07ac3a1864f03e62022116c2ab0ede1a0446f81f3809a015c03241eb81e2352c4da89c880c3140c23780610eae227c43e87f51186038c10583990986352a030c46f071e07ac24481f30cb2226444287e910c6015c108810100c107ce1c7820b0956305430886130b9a16341af827910ee1fbc434888b037a04040bb81a683d70e3c28181eb041612ac60a86110b9a0d7c1ae827911820b4c45f41eb913a1964438874d11360cb415a8b7f009202142f041638e8609e439e408f8f2a023c24482df03d6078c0b141eb90921e6c116892682c718dc0b181f31105058e0b1819303d609e43d889a703aa21720c9c193150d058e489893b11c224bc08e8162845b1a8445e899b045706f407880850453011c2c341f38cd21d6446888cf1196231407382b5010a0b4c13c8a0305e907ae3d189a310a2075604281bd15f5064e54a812d14e1023e0f18055011e251c4ad896b1126257c475811d0c6e058e13c8a86811f023c42487f91066202c31b8177023a2a0a047c795011e25ec45e88f702ee04740788b38811f06d431b8163020229f4534808f02ee03c444f416390da1d8447c80f1010a161a047ca8114d209e407888c480ab206c493893b120a23844978637020209e4540402b8056129425083cd08c20f6c2038451089608ec1ff81ea805708fc11c81b303aa073c0e981cb08a2113c203840b081a105c1ed84611a8a127c1e6832b068a0d2c27084b5095212b422e84b303e600ac02a808f1226206c48e89271276241449a893903d208140ad82b306da091c1c582d313e21672047c193011e254c4ad896b12ca1c3c0b189688327212442e8857107e216c36681638566091c0418ae0811f056c078808f130625cc4c4898712f60b4c1238b5e811f05dc10289cd02c50156072870f0e021b3438a80f102ee272a015c19300aa023c015822908ee2784503422981ca1afc384870d01e20b4c4eb402b83da0e54281802b02b617bc1148945127e250438182b3048e020c17942298a06082c6518d4a8057140c10084f30c2e186463f81530056088e111836d06e22152111c84706d6210a015c5030bba00ac159884108662002100c20b04222072047c3950a0607fc27986170402023c40c881106da0acc2ee420181ca0efc1e186f30df21bf41238220811f056c1ca81ff09e618642818c7f03d21bd4019808e83ff082c10888fa811f0e5428184f30c2618642a18c7f015e07a404c88fa80ab140c02a815b011e24dc49186ff121e0e3c1b682b301ca082c0f4859c80ab140c412884515c61b2c42c82110566039402a408f83da056c07881ff1286259c385820b071e039404741ff8a0608440ff898512f21c4c1c7836d056603942ce41ff82ee142c5a441938a0607fc4a6891b131e1c744b8883b01ca020c0ad80f1032507fe281839503fe23f4483880f0dee08440f4815b01ca30aa0ffc1ff1056207c41c8201107907fe0f6815b01e2088c0ff894b040e1c6a111c94f0e3e081e07285ee83ff0e541698b8113ae11dc49e820b011d07ce11581ff0f2a07cc1148d6516fe038c10386dd0fe600cc62842078a060e5410382b30446145436d87f10a8600cc058422b9126220c46888cf117a228445888cb02ee0b4c1238bc283ff07fc114c887114e21cc4548895040222aa0ffc50303fe1b7446387f3116e233443d80e500660dc4159838f0c1628620ffc503072a081c1598d4f00f607fc111c2b30a06091c1b882210da6224407282f284430e54281821108ee)))) (q (q (q (ReplayFast.packedGroup 6 0x1af436586c50d86186c0f68503042206d419683710566039c2ce404f867202b402787e71042203440f80c980963012056c33901ca190432386510c8a020c1b882b3048e140c619404f83720ce407280ad0572013c04c885b0fe62b8c40b8503042202d60f6859c815b06e419c80e50fd6203c41a883f03da0dc415a85030521013e15c802f009e2ecc29f85450a86162c2928069015a1fe40258848815b06e419c80e50a0608446ad8ccf0352060440840ab8fe2214c41188570d9220e43258815013203940dc804f03da150c6ad402b87de112c227817302ea05a411f8487090a11fc23784a90996329c253834b069e00ac05588531046215c3648839100a192c1ca8099041a013c68c84f081570d2c1a78061008a08ec0cc8c3f030e24c437e8901126a33cc46d406180c2354c34c4061806200b438d402b87de112c205844f02e605d40b4816f090e0fcc242847f00c208fc26584a70696133c25b834f194e0f2411d819905ba0a8406d802a812b2e1c5b3405587be2d82015cadb005626c406a879500aa05041f1809480ab0114055818711be015437188d311ba235446c82d30a0602640a540ab82be2ff2030c3ef0896102c227823f0996129c1a5834f0656329c0b9817502d205bc243848508fe018422584cb194e113c11f84a70696036a035c3e1152d01862658401047e08ec1f7846f0336323c56d802b00c201ac0a089b111ae2374470885f11aa04ac281839503f901ae4de804501560254087806b17f902565f58af905da2f9a035c09500d604743f940ab949e28841788a5a812b01ac08e81110fd600bc31e406b90561b04017864280c326c41f18190805728e45118bbc800f00ac003845900c208ec11f806b094e0f3467284e480d7001c01584cb046e112a030c007005608dc2274007805611bc67c806108a6116c23d847908fa329c035840108161034047844f082e02540f2823903f2080c253832b06960d3c04880df0156001c05680b5010a020c35940b5816a03340bb8971019225e2066c9570192253205acae715d60ba457240ad937a033404280b5015a03261238ae515e22bb40c289ac815b0dd405688b10e42254c02680c9029902b61ba8395015a221c49e804d041630e406940ad86ea02b430886131826150c0698133009a1b5205ac08501c602d438b80d11291038e392895b12f606fc0a68099040a05dc4f4853e816b021405a88890e0e06fc0ae89bf0d0d02d61ba8085016a02b2066c0e3019a1e6c357877701060342071c7910eea1e0407486ac819b0dc41598247019a1ad43bf878b010605dc57240cd8a060e5461e820b04221dca003c9bd040607e40f2800701c603340c989270e02241448e804d0266345c14540e392461db437f891b06e20134040828b1832034a055c091082e038c055893081c7105c07187790f4a1ea4358878701d306d40568211013205dc309858d0351038e20b811b01c601fc07780e881c7038c38d87290e461c441598503072a0ddc1058c3c81df105c03f80ef133603444aa40ef80fe06fc1bb804d01de162208dc8c7132e1c9c4c7896112fe0ddc02681bf00fe05dc2c48ae904de2b9206fc2030122037c08d88c71262214c3d2872701e2058a08dc20303f2076c08d8845104a1d04418883b010a07520edc20303ca001c491881712061db437f81db1235037e101809103f2079406f8007015626f40ee80cd8ee21d9c3b28503072a07fc06641dd8326249c40d8701120a24740edc04d036e00cc2ed419386ea140c1ca81ff182a18443098c130a86064c040813301a6013447f41938df21bdc02681fc826702040a640ab8dfa24843b58901126a246407283770422140c1ca80aa81bf024406f81330ef21ea439f86b10f0e02b4108850301ca18343a9815b1a9504ce4de811b0e761d1439c83710a060e5410080aa81bf024406f8193010a26c41ba811b03b604cc0da81bf0d7d076e4248833105220fc0eac177048e2b92099c0e30a060e541008c150c2218646098c7f0266034a0c9c1931086215c364883906ee0134281839500fe34e20c9c0e302b603c40b187290bde1c220b1c07f15a20f7c56940df81c6024406f8d65022203a408dc9b10322043456d41118da61b8436b86db0daa140c1ca8211019b0dc4055c2b318790256047844f082e01ac2068ca719f211bc2708cfb06d20f341c183871966129c04881b3012a02ac35386d10dba1b6c36f8d65019902ae05588cf0eaa21ec466888f042207bc6b2838f182a02d608d861081570ccc05588830e9221bc0568d65016902ae04880ab0ea61d5c5fa80cd85a60332055c33303de359406680ab01d3223406888ca815702ac169889081bf1f943fc87e70fe61cd435c87f10f4e0cb4068c0ad016b34640a6409580d6102c2068cfb09c20da41c18387016a06cc1198091078e11bc068809510361cdc40b880d102a307435e850303e201341ca832d0132058a04ac0950e861d0439f86a505a6020c066cacf15ee0614573409583da105c02680cd010a034c2a5854f0c1a150c04a86bf0d961b34056c21109e9025619c80ad0126037c04a40cd81c62154411885310ae1b241c7821101320ccc281807f019a30f2068c06b0816103467d84e106d20e0c1c380b50366024420b840102b6044428180d103da03c407480e3009a04ec2bd85790aa6) (ReplayFast.packedGroup 6 0x27c252849f192608e40d9845f09aa0f4c05c82b30196027407080e5077e1adc35f86c90d9a0eac12382210d95032e28183bd10ae206c3668247010606ec4f6826d13ed02761598389019a02741b8800f00f6035460e8083010a1a9204ec389013a215c40288150fe207b40a980cb0b39033619a833d0d91032e1b8822310460e7c2f78ae281730e2404e88431022200436288410fda2084424833501ca0ab40a981ed0bde140c2ce8845073e088a05ac02b069e143411f844f07e209da047c173011d0196015809f1a7a1b0c40780e5037e019441a840b1912330c2258151047605bc3ff8417085210ac3f5883f106e07b428182150b2a18341c284e30732021e25484f280cb00ac69e86c3015620e419c80e5013e0dc40328451089e336c2068429085a021a055c46519fd027e0e784670941023e0e98118810f1fac41b883f0ffe203c36183990556140c10a806782a606fc05a4065846a054411f816f02d205d40b98cb7094a14343ff87eb10760f241958353101e191436181bf03da039c15a8041107e013e21485008083140c10a83950b3900ae237847f090a0fbc1f98487089e112c0a8823f02de05a40ba81730802102c0158cf9011e117c24e846509aa09dc1e98389009e0194033809d00821fac4078839107e207c41d8645036a07b41b88503065a039c0664041813a019c1c482b300821fc4429882310ae20143258815065e140c07381b503da16742f78223083e0e844254041848e021c04f8040813b02743fe409f8a0627944fe880b028a26ea04ec211041a202a043c0e101ce27ec31c863f0ca2107c1d7864880830dc41598389001e01ec02080b880cf0e2441a88430c8e20444008849104221143f6833501ce0ae40da81ed041a140c2ce85ef0446107c1d0884080cb0e2422f823b02a202ac03381b700ca021c2818211013e228c43a865d116e0274433833501ce040406980cb06d622e41d283a10fa222cc12b8ab6819717742ce858f0302069a04fc2110a060e241b8809f0cb622a443280e7056a0cb461e85dd083e163c45280a1075e026c3de409f86e206dc19a82b3048e027c00785dd00fa167403d80cb0b1e32ac06a809301421d1a04fc0e713c60404329406985660cd41b88069001d021e0db88cf10da22c445e866911060cb410681010566091c1b880e701a627946198069831a1672032c38900d201944c688f7010e249a032c1b7013e091c06f80f111c21a0c106810113ca019206fc2470566034c4e989cf020201f40258674813f0dc40db869d123a265447980e7056a07b4078832d041a04044e3859c80d306dc1c48503042201a404f837101be19bc33c869b020207b4078832d165e27142ce8597050e2d5206fc371036e0cd4159824701a219ac08080d313c601f409a859c81a307b407889dc813f1a5433d8671010f03c408080d280d3084428181b70712019404382b90062034446b810101a6027c0f8813503d204a43b38069121214cc2be814700a602f43e1409f85720cd40738389045e167429d836b013e24941d287c281a300c407381b703da03c46ad856f07ea045a043c91511de03c408089aa80cb039c1b882b5009601f4032832d123607b45e5406580960ad4073859b0bba14940ac806511aa015c152891680fb0dc419a807c80cf019c33b890510de23fc48188fd01ce140c1b882b300960cb403ec59b0b6e0a2a033c1bd01a2223c44488871126195c430832d06e20acc018850301ce08546b18ccf0b3630f4007859d04b215bc292807d010e063408a851d00cd03460de81ed01e2037c28180d111ca238c33683710566091c19a80e70b3a2d942778b6a81bf1a344a9895b057200c4025828b192a01a2068c503042a03443428687066a0dc4159824713b9034610a850301ce16542cb860d0af2305409c813b0282012c0698948815702ac4b2888d12aa239c34489010a0607b4078804b042a039c0de8bb6815702ac068887911b6040407980d281a302ac0db838901a2231c46588b510d6197c197850304220acc08080e70062034c06f818103ce069c44d858f0a7617740ab836d0f7e031c46440df8422140c1c4859d0bde0db420f88c9074222fa068c1ed01e2034c08088f901a219ca069cb2f166a09a459840d18422140c0db80e70062356c2cb856f0af2045409d8101009623d2055c1b7114e26444c58699123207b428182110096039c5e5404f808a013c055806101be0344069871a81bf22344a5890101b703c45d940d381a226444c78cf311e103465d98a411486040443580f111b502ae05580d101a600b406d8bb31482290c5268101048e219c07888d681b700b419c80db11aa2194479808303da140c1088cd481b7040451f83ed144d034e0e080e501a6196c33786790d3a1a6c0f6820d0132356c2c680a081a700cc5d98a411486293408082470ce1034606886570cee1a1407880331765034619c802d01a223f444388e312a6020c0f682150a063352068cbb31482293412388ff01e22222055c0ab0dca1bcc38386230da61c2c382870f042a06f41b882b301ce07b41968c72815702ac30e86210c3e189431380f10202091c59740ab836e039c05586f70dd21c7439086d50e2e0834196850303da0dc4066c2b50b3902ae0188bb31482290c5268101048e1baa027c0450156013c35c86cd0d7e)) (q (ReplayFast.packedGroup 6 0xec37786e30de21bac36786ed066a06f428182b3048e0dc41cc80d1008a01f4108820b009a1b9437386a9039607da01dc0ab013e34f4020803b0226012407886d7008e1b6a024c6fd00921be201dc03b176609bc1358b6c80930acc123803b008a011c07887010df6140c1cc807d009601b4310404786e20acc19a86d10dc21b640de8503042a0e64034818f0b3901164e789e3021a27ca016c08f0056027c0078451081a02d4055840b089e10b42148cdb005e34f401680419a7a010a01cc50307320f12018c339143100b601889190dee235448e8917122a0ce4072850305560e641b883c50a7a00b46568678805b05540168c8c806300c4656803902b6010201cc8a70cb622c443288a511460ce4041802d00ae0aac1cc8371007101060f680f1007628d407281bd00c200b402383390d3a19bc34b869505de140c10a82ab0732167201dca2d16c2043c59740318dd21b5439087190e2e08542818031195a1892018c2ab02aa06f40738057009634ec0ac400f805e02d4047802b0156027c69e83d7046a054411d823f02de05a40ba8cb7094a128402283cd07920cac22f803b009e003c0188049037a019437486d50e361c743128721042a07b41ca850318fe010438b82b506e20f12032c065008e0182032c07f00ca019c32d407f837a264447888a7131e140c10a8cf302b2252c2a38c9b015d019e50c853f0a86183403288a9116221941ca8503042a333c04388a280cb06f40f680f100cd012602789190dee246c33c891d072a140c024807b1a9d012601681c10162150c6678041122900c622f803100c2012468486f6809306f402386d50c4a1ab4078808506ea08a2023c1bd005a020c34e866f0cb6140c10a81ed01e230b2018c45f0062189433c807f0cb500c604880310092246437b8765038207c402385da809303c450a80490f1a020c3564049810a3552018c0910daa21cc4588865038a1d3c281821503de3352007c02b046a08fc25283c9009e128422f832b079a02d40478d3d02ea011404f816f196e00bc05583d7001e00c40248065012202b420584490996020405c81c5013902e602580f1008e28ec51b8a3d09d21e6a056c09107ae112c1f8809d01b6071204eca1f142e2852032c02b013e08fc25283cd04760272024c02f005634f404f80ab016a08fc65b808f02ea011425283cd07920cac250845f001e08ec1eb804900ca027661f80d480cb00c40b78081008221d40238766809300c40b78175008a00ec0328081009601243a440819412283c0868a0a80cb00c415c816f0476054406a807b05c2019437e88790382012c62440658572091c1b88a53141a26bc5258c3300960c2443d400f846a013c0b78175007605a411d8065038200cc04e807f0d0619f4335867f072a0854007807b0102353c318400f8a0602c4007853f0cf61834043409d8cbe195432986610cd2020c50c8503072a085429f860d001e1974043c40b0896138c20b8086801f0acc1b8800e811b140c10a8c4a80ff07040f680f100ce180c03d807f1a9e18d2033c083032a2862032c17502d205bc11d8151046a18ac31086290c3a187c0de81ed00ca105c21484490c5a138c1ca821509520272032c44b0a02102c31686270a060e5410a82b306e2167201dc0e701ca188430e80f10cc62762017c0b5011e00ac055809f1a7a0194033823f02ea32dc25284a1079a0f2401780e701ca186a017c45f02ea05a40b7823b02a208d4066803b005e0a0415980b9011a10042248501015a032440d87e50a060e54025807c8193032406940ad8c3602b41ca86508193012c06440d386e20acc3fc86b90a060e54041800e81930dc41598c0505161b342da8503072a144a05cc7f30d96205c064864c805f054411d816f02d205d401d802f108a01062058292805f05d40b4816f0476054411a80cd011a102c224881110021b143f686470a0206fc04181ed057200bc424815d0082085c39d8223017e1eda046c44b09c6105c214842b07e212a4069808d0ff6204c40d80b90c81023625480df01a6033404687f90fc618f410a802f09e6346450c40df81a61b1c36686bb0c3602e61568057042a0a7c64b84f2811b07b402280cd037e020c04688510ca2095c0178c0514ae04dc517408d81a612a4022809d042a2ff44018257011a287204ec503185500ee06686c9100a20543f88853037e07b401d88430816112c2718417085210ac254885701a6140c643403b8c9600bc15c8815037e1fc40258c49007601ec6a7873e80cf00ac69e80ab011e02d403280cd013e0f5c228844f19b6102c2068417085210b41f8809d079a0f241a280b900ce210c42b86c9100a20543f888530566140c10a839502a606fc0f68c7f0bde010430c8823044613cc0e584a919320d9a033cd3d015602e4066809f00ce204440086c510821fb44248845037e020c0a982ad03da140c10a80410bde312c1ba88210a861cec0e585d504061edc065c21f0489019e15983710196037c42d87f3100e205c4268503042a0e6403340df86e20acc06f82570fde2144401881303da054c0df804081bf091c5e683e316b5034e1c9839510a1032e1b8824705661af436386b90d9a1aec365839902a607b4281821504ae14542ce8b5b0b8a06240c582f68173039436386c90d8a1b2c123825713d5027669e80ab019a) (ReplayFast.packedGroup 6 0x8409f8bf718b6276c2e981e90ad608242d9851f04fe09ec1c8836d01b2149c2ac807902c1020e1f18b6a8103076403a8c9c80130204008800914590206537800b141901fe1f28b42808702cc016804302e204640e680bb011101f6011829d18fa347203dc1a103b2276a036c0d7014501a609f8c070a1d019e14d8143181d01965b483e51719018e1f884550479018603a8c7880b30a6c0d6405780ea159200ac07b0029014e00c859880a30ff420a404f80ea05fa026c01b1a21005600a80171901012e0e3811880932ae455a404793722b22022cd2116c101061aa8c02803f29e40098b68801f0c34020800f08aa132c23481cf03f6013a007c455099611a418681cf001e12941fe814f081d003e26583fd061a01040fd845508d2073c007824509f2078425e400f88aa132c23483fd001e012c25e400f88aa0ff41ed801f001e01040b5816508aa132c234849d08de0ff4207830d03f6073c200845f095211fc1f98487090a07240248361018604841468197055201ec02289a5132626a402383350439011607084c90e821e3c3ce877b0f4a1eac3ae87af036e0cd41cd820f083a03aa00fc00f08aa132c234849d07fa103c20084a90b0211fc1f98485039201241b080c70186048414687db0fa61cbc3ef87cd0fba1f5c154850907320cd400f400f88aa132c23483fd00960c3402081fb08aa132c23481cf032e01ec0b6816b02ca054424e83fd08de103c200845f09520724026836106c6030c1e9812118ce0aa4007848707b5003e031832d001e01140328059042202dc30886150c0e16ec03387cf0f821f5431d8057083e0a7a022c32d01c20e5c04d806112a2209c4ae88e912da1a2c4b78257083e014c1fc8050801f0cb4022805901c20e5c030895d11d2003c4b7405980b21caa022c04500ca084405b8395065a184430986070b920c6403387cf04ae1f52033c373098901963f084c90e65011619680e1072e083c03080d9008a155c1ba88af044e1442031c063072e019404d820f01b2156c2af858d0c2e02dc42b80a111f101963bc84c912c5018e39684c90fb10186282837300c1012602482c51a7d018628986070989013e1fe84cb08aa05bc0ef8245097a13ec27c844f07a21292026c3fd0996115425e80c7039101261a78276808b1e843d987310ebe1df4108806280830ff422a83db07fa132c22a8469008a12fc25e847f0081011622a84cb08d20ff42088c27058e01141a98d3d08fe01240e44045809e078418681f508aa132c23483fd0822073c1228449008a01340e4404f861a1154265846903ea013a02cc7c90f8e1f2c1c982ad0a0a007a027c1cf032d013623f84a50792086a025c47f07b501261be836307a5011e1ba83730f590116061808a80830ff42658411097210a420a403f9a3a050c56e85708077116c1724039803a09ac14b85e480670fb45894031827e311c0108c10805f0684082402d816600fa015c45b19cd003e1098062800f001c015809f0156023c05a802f001e11442278cdb0802102c2068417085210b41f8802d007603940e0833d00660114020803110ea220c43c887705660dc401c85490bae02c402587488063027c055804700660cf40e080e50092013c2818215006222d445f82b3073201342ce81ef18621d4a026c2150a060db41bb88c90ea6030c44d80bf1a961efc2ab805919a100c6281833d01ca00c42a38549045e07bc0f3806111661d4444b82ad009a00e2030c083048e0dc40dd818f1599013e45e88cb048e020c5778ad9021a2b32024c33d01ca02ac04f8d3d00f6024405885410a8a150c2a485c30b56012445e88c51196091c1b8856105ee095c22f8ccb119d012604681e70092013c44b889905660dc401c404f8a06013c45982b306e214541c780c31185013e156803906e201361b580c31171012645a88bf11360acc01c836d01862322020c401008a027c055804700660104019833d03820394055809f1a7a0124490893512520acc28182150732013402780390b3a15240f881e9015e1dac486809300ca02f43e28930809f0ddc618876a809b140c072807b012202c42a38543045e14540f4836d121a030c499404980660cf40e080e5080202ac04f8d3d009e15042a285430a9216d42e185ab009201ec048804d011a07a40338061123d019e28182b306e200e428a890b071e030c496404d924e24bc12383710ac20bdc12b845f199624e2024c067124e0a2c026804880cf02340f881e900920a2c48f876700c32424156803901860dac492404f80660cf40e080e50156027c2eb80b1015e01ec0498049009e24bc48f8503056601f403283951255013e19e80af01260394055809f00c2080c0328067009e248c04c8ce311fe1f0c0e580ca80cf0ab44938939048e0e4c12b89ed00f901961a28327064a127c1cf82e2809f0ab40274061855a1d9c3b8804f8a060e6403e404998621da43b88767042a140c1b8824705660e6401c85150b3616742bf85a90b6e04bc2b0828905320522022c09f015600cc19e81c101ca011402488e111b6235c46c850305660dc41cc851500fa150c02680b10eb6012e03d8c30809300cc020c0f100822eca022c33d01ca0112023c033067a03940ad8155008b21ac433886910be21b401882b306e2152401c403b9a7a00ec0ad81550d9d00ee055809f1a7a))) (q (q (ReplayFast.packedGroup 6 0x29e1f68a74813b000c5dd801e8107029c00f4081828e014405d8b4080a30f8400fc14700a202a400f80ad00f22d8455f80bd1519007e001809d00f2020c1f18aa71a2a01ec09f8081003e346c14a8b02815302a45da40ad80062f4a054c3e3167501460a380ad0152051c05d805107e611641ed83dd01230ff45b140518176000c048807916d206843078b6301121604031800f16ca0b9c0a0858303ae337c0288355024e0b5c2df8108815302a40a340ad81762d82054c0bb1675029e0018d1e813b0f8c5af409182322e7a044c11101c101fe5d68ba68007000c03f804a810f34b45b5408587da036a03fc3ed0006024202acba91739012e5ba8b5c807b2ca41f08b1c804b2d940068a3680070094001801480132a9400c8abc8007000c0128009019e047405d8b6701760152004c0cf0095000e09c80250006002401e8015984200540298a60807b0c7c06380a71a6a00f2004c0090049002e0058019001a28aa005cb490016291a035cc530139000e0128003015203ba030c06114220064509406180160034553404b802600be1f4806a8007009402580031602006458c400380c201fc5888b0f00f62bfa000c0030002068407b80fd0ad200ba03fc0110032299a030c10b00322c4a025c02500c201fc042808716a62d645ab829b028a012c0834087810a00640444085810a027c04380858032021203fc02500fe02b45a4801314d902b600c8b9880ff0184012807f010e027e5b5801314f502766428b2e810f000c00f81a3027607642c1814316ca004c53b407f80320044549801900222a3c548829b010e02ca030c02500c201fc0428b49011300c45d74085810a2dac0408b3a810b02cc04080d117c901fe03080250032004c536801907e2021422b823d00fe02040974085968e02045c9406180c20094597801114fd01860128019002629a2012c147004a02ec0308aa5028e009405d8061010a045c54d4085813a051c01280bb00c22abc0568aa280c300946ac809d028e009405d8061013e022404280d48113045c5804085828e009404e8061013e02ec22e84a905a209540d0836517f202240428b0a813f02ec0588b4880c3051c0128061013d035608b8b0e813f02ec08b846c80c3051c04e8025017603540d2814900ea018404f811481ab2d5c0a98b90813b0274012406f80de2b2a04ec3f1183d00960a48045004a0fcc099831d006a02740a3814f01aa05341f080b1160503561f183ed01a9053e01283f30266115c11e80c98c1e03241534025804a05265a8814917890096012804581be039a012c147008a0092071c071158902c603a819f013e2d92022c3e307c22dac5b4807b16750096099814704aa01141f880251836053c071402588ae0fb40128b1f17f20d545eb8bdd01622f6a022c133028e02740228151170a054c5844151813a051c1f6815117b5054e0a2806082a30084051807500e22c8c5938ac71a8e02c2022c13308ae08f4022813308ae08f404e814707ce2fa401080a300ea2c5c03d8b2a829f2e2c14d81450096349a0a6cb0917162e1402b8b408267044404ac09507be04ca088c3eb07da044208ac13f1689041608283ed022902360468a4881e7030c079414b828614b20a4c3e3169104de09b8b6a828f34ac5d0413d83b2019a021c24d008504ee0598a6a8273116c0d540538032297a004c053001100e60068038823b0474597413787d62f8a09ac3e7174504ce1f48b60825f0f945c7412996ca00fc5b4412187da04761f58ba480d300a465283f500d1046e1f08b5a810b0a6c042411981762d7a080c3ed17b500b6133802c804b32ec07a802481ff147c0bd85630b4e040407f4113805216c42b685170b5e099c1818bf301b9032e1f680ca81ab2c7c0898aee817702fc05d40d1827e068407d8d508177037c06a80cd01a204fc1f180bb1aae01e403a857117e617041f68bdb17a605f458f40dd98b203740534117863e322a046c3eb011902ae14b80aa822b0fac59240a38a1e2fcc0d080a3005d044e0c18024818f0c7c05240a98032031a018c0fb01ee00c2003c497197a06745f7813d015210f4160800705460e84682411187c62f62087cb7b07c22d7a086c3ed176903c669880f0821711b4581410596120f7c58640f395620f7c556406d853a05142fa8c0b033a01b2078cc6916c503be553801314b903ae5b283e1170903a66978b6881cf348c55340e598762cea071cb8916d9035e18180d7014903865b083df16cd037e1f680c681ab0f8c06a40db87c62c7a06ac3ed1789034e1f183ed15dd03461f683e3151903361f683e31769032e1f58bb881930fb406440bf87c602fa064c3e307ce2f52063c3e3157d030e1f683eb158102fe00c8011151902f600880bb825614ba05cc0210a5e03cc03440b787da02d61f18bcc816700640088a84816305144f7404198ba010401a40af83420212056c14100c101061818040815718146378c7a8087094c652402d805a010a051c0f502f5028628c827c813b0c7c04e404b98ea159a016c02d18b205c402540438086028a01ec0a50166029c10f81af047e00f204fc0210a39027622b816718a9026e5f882970845013614b8141009902665ae809187c62f42047c299181d02361f68bc6809b00a413685a50099022e0858b6a81132cfc57f8bf91679021e0ec803e810b) (ReplayFast.packedGroup 6 0x2a4a005c149007e001c03c80fd004900260018146800b051c0028003007e05240038147002201e4012817701ea32e2002c147000a000e0148002800b00fc0a48147000e0044095807901fd000e00f80148003001c0a4814707c60434000802b00062f7456180190171000e00080df006200e2000c00f000200bc00180b4800300fc0a38001027e0112000c071002600040028a1507da286a002c00900360004009807517560fb4512800501760fac1f68017141a294409582f9007632d452940098002004c0e18a2880030004003807101a5000600d8075000e008c010800100a600241f683eb0016030c0068be08003001462e8035003a0d54181803d000230040208a9e804301d40108c5d006a00741aa8303153a300458a40218196001a00dc00700362e5a00ec2f918ba0304304401b80e2011c015805500fe0764024808f06aa31740904013828e001c00d80bb0ace15cc06680130249005e00981250ae22fcc0018017002604942b88bf300fe3364699808b14a9005e52c8b71003601fa009c1d900fe05e4009400b801604da009c1d9000a34cc5b58bf702562a4a000c03f00060b440008013002e00b45a5802b16e207640278036802f0fb4000801300062c6c5e08017012e013c5cd4017800602ec5cd40138006008400b8b5a8003001c00980bf0001004e013802900650006003804307da052400e8ced028e0004009401d803a02ec09a401d8a36302400e83e716422f7c0cf8c36803b01fc00e8ba28087001c0428075029100fe06680e4807b052403a803c8037006c081403b823e052201ccd15029100de5998003166100ae0a380238176001a010c019000d003e1f68006801b01ec0a4400b87c20fa45f6400980760c8406280a4800f039c003801f0041001e006810f13560254025800b000e052414c802300f2002400782e705aa0c2c074400985320194121813f03a1001e025800b0012025427b800706aa0724078400789ee0fbc1ff829904aa09fc60085af06062fcc003400b829201e414c808700162cec09f8d1a80170a64005400d81ca00ac0048003001900ae078802b01e200dc0a4809501d226ac0d089db03ae0d9466f40378292021c074807b135500be0018b5a805b2c1c0018b04804b147c091858501f100760ec812d0245005e00c8011151500360068b6e802b02dc010401387c60402006c417003e0024010400b8086308a004c0eb01ca0054025800b01060024073800d00260d94635830304a22ffa009c0150096002c041800901ce00fc006c14308ba0d94635830300fa097c04d81d70b46139c260840501210026005808300960054026805f006e002400680390aed00360a1804d052e027c0ec82510481002e00a804b0126002c0098d230286008c254829705a2322c181807d1806145c5f8809b04160a0c006401389520a5c1688aa70046050c1b28c6b060601f4601851717e2026c105836d001b168c293805c8017012c00a8081052e019c006803b06aa09fc2d78bfb04b6093c14b8081001a00ec1aa827f0b5e2fec12d82670bc62fcc60683e10642002c049803707ca004c00b814300b2052c02d805109de13b406c89f90701005e040802d008203ca009cb3701ba015a006c00b010200340098017008203cc0128b9303b229b2006c00b0102024c14b803700da007402080f3004a076469b400b81260a5c005803b06aa09fc2d78bfb1a1a284451e813d1455002e017800b00d601840068a3d00f628ea017c081052e00dc00e8063008200ba031c02d00c6050c034401d95662d645ca80af166d005e00b8577003a2b5a036c02d00ae018c5368b5701da17a44fa406796922dac55381d902520264033406994562d5c63b8d0c80c701c400ec1d90039015e5ac807115ad00be01780f3050a03b44ea85af04d6178c51e89f5147500fe055803f019e015a02fc04d007e010402bcd3700a701d4082403f807e01d4071404d96062d245b58057165d00fe0378b0080730104046400995362acc0048057154100b655280711531007656a8a99053a00fa00ac0eb021e0054025801d052e2c0c03b8d0b16d60b9c044800f0191007612e85bc802b043c072801d009600540168b2d0072044c1428a6c807300a40318577006d00b600e804b002a01e4016808107c22cd401b81130026092c0368a5c805b01e400e804b002a02040298036802b2cbc00a8aa7005a01b200acb2f013a2a9c5b0801500d1009614e81430a62035c03e401d80722d945be8025009a28dc00e826b16a601e42f28299155d01365bb80398072039201bc297006d00e6039804d146a017c01c40378bca092401b404d80e628b4597804d16c101ce5ae8b73146200341358aa9053a168403c8b4c80bf00140398079145629b402f8aa480e728cc5398aab00bf09ac02f829d0286331a031c063169e01cc565409d98522d7a04cc35500770c8401d40838046009c54d4081804600a4550406380e201e45674051853a1082010c11b16d9000600080a2803f052400f804b07da026400fc0830102007c0a3802100a2004c1f683e100f22ab468a8b8a80a3007c02880a68043051c00f80810106027403c83e1004202ec5564021850a004c05d80210a5e00dc098829b170a2e0c0318d24813b02ec6894081803e051c040809d00f20f8455d8bbf151200841ac80130141)) (q (ReplayFast.packedGroup 1 0x41f183ed17a6051c0018149007e001c0048079000a07640d880fb00490016003802b07da00145494009800e052401f802b000a00241f6800b03b2) (ReplayFast.packedGroup 0 0xe)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17626 : (runProg 6 (evenMask 217) (s17626,get4 s17626 0) p17626).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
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
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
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
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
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
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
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
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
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
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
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
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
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
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6545 := (m.poolC false [33, 51] [15] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 54] [63] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  intro h50 h66 h67 h69 h73 h77 h82 h83 h89 h98 h116
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u70 := (R u77 (R u69 (R u65 Z225 65) 69) 77)
  have u71 := (R u77 (R u69 (R u65 Z231 65) 69) 77)
  have u85 := (R u77 (R u69 (R u65 Z237 65) 69) 77)
  have u101 := (R u77 (R u69 (R u65 Z238 65) 69) 77)
  have u13 := (R u77 Z618 77)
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
  have good : Claims4 f s17626 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5331,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u96 Z1560 96),(R Z6561 u98 98),(R u96 Z1560 96),(R u96 Z1560 96)⟩,Z2734,Z3863⟩,⟨⟨Z472,Z5440,Z472,Z472⟩,⟨Z1924,(R (R (R Z6963 u70 70) u83 83) u101 101),Z1924,Z1924⟩,Z3031,Z4833⟩,⟨⟨Z941,Z5591,Z941,Z941⟩,⟨(R Z2188 u98 98),(R (R Z7309 u82 82) u89 89),(R Z2188 u98 98),(R Z2188 u98 98)⟩,Z3262,Z4990⟩,⟨⟨Z1312,Z5733,Z1312,Z1312⟩,⟨(R u112 Z2385 112),(R Z7550 u82 82),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3555,Z5138⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5354,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u96 Z1605 96),Z6760,(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R (R Z2810 u51 51) u53 53),Z4738⟩,⟨⟨Z557,Z5463,Z557,Z557⟩,⟨(R Z2024 u101 101),(R (R (R Z7082 u71 71) u82 82) u83 83),(R Z2024 u101 101),(R Z2024 u101 101)⟩,(R Z3100 u116 116),Z4875⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5618,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z2231,(R Z7357 u98 98),Z2231,Z2231⟩,Z3328,Z5020⟩,⟨⟨Z1375,Z5818,Z1375,Z1375⟩,⟨(R u112 Z2429 112),(R (R (R Z7591 u83 83) u98 98) u116 116),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3644,Z5170⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5382,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u96 Z1654 96),(R Z6809 u83 83),(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z2861,Z4786⟩,⟨⟨(R u77 (R u69 Z653 69) 77),Z5482,(R u77 (R u69 Z653 69) 77),(R u77 (R u69 Z653 69) 77)⟩,⟨(R u112 Z2064 112),(R (R Z7134 u71 71) u98 98),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3157,Z4941⟩,⟨⟨Z1161,Z5656,Z1161,Z1161⟩,⟨(R u112 Z2269 112),(R (R (R Z7506 u82 82) u85 85) u116 116),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3433,Z5082⟩,⟨⟨(R u32 Z1430 32),Z6207,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2465 48),(R (R Z7688 u89 89) u98 98),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3703,Z5233⟩⟩,⟨⟨⟨Z356,Z5419,Z356,Z356⟩,⟨(R Z1812 u97 97),(R (R Z6907 u70 70) u98 98),(R Z1812 u97 97),(R Z1812 u97 97)⟩,Z2973,Z4807⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5520,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z7231 u85 85),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,Z3207,Z4965⟩,⟨⟨(R u32 Z1219 32),Z5687,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u77 Z2331 77),(R (R (R Z7525 u82 82) u98 98) u116 116),(R u77 Z2331 77),(R u77 Z2331 77)⟩,Z3467,Z5114⟩,⟨⟨(R u77 Z1508 77),(R Z6393 u82 82),(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨(R u50 (R u49 Z2525 49) 50),(R Z7766 u98 98),(R u50 (R u49 Z2525 49) 50),(R u50 (R u49 Z2525 49) 50)⟩,Z3764,Z5312⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5335,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u32 Z1575 32),(R (R Z6717 u70 70) u82 82),(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z2768,Z3875⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z5445,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨Z1945,(R (R (R Z6976 u70 70) u85 85) u116 116),Z1945,Z1945⟩,Z3035,Z4842⟩,⟨⟨Z989,Z5599,Z989,Z989⟩,⟨Z2201,(R (R Z7314 u82 82) u116 116),Z2201,Z2201⟩,(R u48 (R u32 Z3284 32) 48),Z4995⟩,⟨⟨Z1321,Z5746,Z1321,Z1321⟩,⟨Z2401,(R (R Z7555 u82 82) u116 116),Z2401,Z2401⟩,Z3566,Z5143⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5362,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u32 Z1636 32),(R (R Z6794 u82 82) u85 85),(R u32 Z1636 32),(R u32 Z1636 32)⟩,Z2818,Z4744⟩,⟨⟨Z567,Z5467,Z567,Z567⟩,⟨Z2030,(R (R (R Z7087 u71 71) u82 82) u101 101),Z2030,Z2030⟩,Z3105,Z4907⟩,⟨⟨Z1100,Z5625,Z1100,Z1100⟩,⟨Z2241,(R (R Z7371 u101 101) u116 116),Z2241,Z2241⟩,Z3339,Z5041⟩,⟨⟨Z1383,Z5862,Z1383,Z1383⟩,⟨(R u112 Z2433 112),(R (R (R Z7606 u83 83) u101 101) u116 116),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3654,Z5177⟩⟩,⟨⟨⟨Z262,Z5389,Z262,Z262⟩,⟨(R u50 Z1724 50),(R Z6836 u89 89),(R u50 Z1724 50),(R u50 Z1724 50)⟩,Z2870,Z4791⟩,⟨⟨(R u77 (R Z667 u73 73) 77),Z5489,(R u77 (R Z667 u73 73) 77),(R u77 (R Z667 u73 73) 77)⟩,⟨(R u112 Z2071 112),(R (R Z7202 u82 82) u83 83),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3184,Z4945⟩,⟨⟨Z1172,Z5663,Z1172,Z1172⟩,⟨(R u112 Z2279 112),(R (R (R Z7512 u82 82) u89 89) u98 98),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3439,Z5089⟩,⟨⟨(R u96 Z1445 96),(R (R Z6353 u82 82) u85 85),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2473 112),(R Z7716 u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3719,Z5250⟩⟩,⟨⟨⟨Z379,Z5423,Z379,Z379⟩,⟨Z1821,(R (R (R Z6946 u70 70) u82 82) u83 83),Z1821,Z1821⟩,(R Z2993 u114 114),Z4812⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5530,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z2144,(R (R Z7242 u89 89) u116 116),Z2144,Z2144⟩,Z3222,Z4969⟩,⟨⟨(R u96 Z1236 96),Z5697,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2348,(R (R Z7529 u82 82) u98 98),Z2348,Z2348⟩,Z3503,Z5119⟩,⟨⟨(R u32 Z1521 32),(R Z6525 u89 89),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u50 (R u49 Z2530 49) 50),(R Z7835 u116 116),(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩,Z3824,Z5316⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5343,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u32 Z1579 32),(R (R Z6734 u71 71) u82 82),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R Z2782 u114 114),Z3882⟩,⟨⟨(R Z511 u66 66),Z5449,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R (R (R Z1975 u70 70) u98 98) u101 101),(R (R Z6999 u70 70) u98 98),(R (R (R Z1975 u70 70) u98 98) u101 101),(R (R (R Z1975 u70 70) u98 98) u101 101)⟩,Z3044,Z4851⟩,⟨⟨Z1002,Z5603,Z1002,Z1002⟩,⟨Z2209,(R Z7319 u82 82),Z2209,Z2209⟩,(R u112 (R u96 Z3310 96) 112),Z5005⟩,⟨⟨Z1327,Z5773,Z1327,Z1327⟩,⟨(R u48 Z2405 48),(R Z7562 u82 82),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3591,Z5156⟩⟩,⟨⟨⟨Z160,Z5367,Z160,Z160⟩,⟨(R u96 Z1643 96),(R (R Z6798 u82 82) u101 101),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2822,Z4755⟩,⟨⟨Z591,Z5472,Z591,Z591⟩,⟨(R u48 Z2039 48),(R (R Z7092 u71 71) u82 82),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3134,Z4914⟩,⟨⟨Z1105,Z5632,Z1105,Z1105⟩,⟨(R u48 Z2248 48),(R (R Z7492 u82 82) u83 83),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3388,Z5071⟩,⟨⟨(R Z1411 u83 83),(R Z6005 u116 116),(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨(R u112 Z2437 112),(R (R Z7643 u85 85) u98 98),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3665,Z5186⟩⟩,⟨⟨⟨Z307,Z5396,Z307,Z307⟩,⟨(R u50 Z1731 50),(R Z6845 u98 98),(R u50 Z1731 50),(R u50 Z1731 50)⟩,(R Z2892 u116 116),Z4798⟩,⟨⟨(R Z695 u13 13),Z5502,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨Z2083,(R (R Z7209 u82 82) u116 116),Z2083,Z2083⟩,Z3193,Z4953⟩,⟨⟨Z1201,Z5670,Z1201,Z1201⟩,⟨(R u112 Z2286 112),(R (R (R Z7516 u82 82) u89 89) u116 116),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3455,Z5093⟩,⟨⟨(R u96 Z1456 96),(R (R Z6362 u82 82) u98 98),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2481 112),(R (R (R Z7742 u98 98) u101 101) u116 116),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3741,Z5277⟩⟩,⟨⟨⟨(R u1 Z414 1),Z5432,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1840,(R (R (R Z6951 u70 70) u82 82) u101 101),Z1840,Z1840⟩,Z3005,Z4817⟩,⟨⟨Z894,Z5544,Z894,Z894⟩,⟨Z2156,(R Z7254 u98 98),Z2156,Z2156⟩,Z3234,Z4978⟩,⟨⟨(R u96 Z1244 96),Z5711,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2359 48),(R Z7538 u82 82),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3519,Z5126⟩,⟨⟨(R u32 Z1533 32),(R Z6543 u98 98),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u113 Z2613 113),Z3831,Z5320⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z5347,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u96 Z1599 96),(R Z6753 u89 89),(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z2795,Z3886⟩,⟨⟨Z522,Z5456,Z522,Z522⟩,⟨Z1990,(R (R Z7039 u71 71) u82 82),Z1990,Z1990⟩,Z3073,Z4861⟩,⟨⟨(R (R (R Z1037 u82 82) u83 83) u116 116),Z5610,(R (R (R Z1037 u82 82) u83 83) u116 116),(R (R (R Z1037 u82 82) u83 83) u116 116)⟩,⟨Z2214,(R (R Z7343 u89 89) u98 98),Z2214,Z2214⟩,Z3321,Z5013⟩,⟨⟨(R (R Z1355 u82 82) u89 89),Z5797,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u48 Z2409 48),(R (R (R Z7578 u83 83) u89 89) u98 98),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3616,Z5160⟩⟩,⟨⟨⟨Z186,Z5375,Z186,Z186⟩,⟨(R u96 Z1648 96),(R Z6803 u82 82),(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z2833,Z4768⟩,⟨⟨Z617,Z5476,Z617,Z617⟩,⟨(R u48 Z2048 48),(R (R (R Z7101 u71 71) u83 83) u116 116),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3147,Z4937⟩,⟨⟨Z1117,Z5642,Z1117,Z1117⟩,⟨(R u48 Z2255 48),(R (R (R Z7501 u82 82) u85 85) u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3395,Z5078⟩,⟨⟨(R u32 Z1419 32),(R Z6081 u70 70),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2461 48),(R (R Z7649 u85 85) u98 98),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3680,Z5202⟩⟩,⟨⟨⟨Z320,Z5403,Z320,Z320⟩,⟨Z1774,Z6855,Z1774,Z1774⟩,(R u113 Z2930 113),Z4802⟩,⟨⟨(R Z747 u13 13),Z5513,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R (R Z2109 u33 33) u57 57),(R (R Z7217 u83 83) u98 98),(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,Z3203,Z4958⟩,⟨⟨(R u32 Z1210 32),Z5675,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2312,(R (R Z7521 u82 82) u89 89),Z2312,Z2312⟩,Z3462,Z5101⟩,⟨⟨Z1484,(R (R Z6377 u82 82) u116 116),Z1484,Z1484⟩,⟨(R u113 Z2515 113),(R (R Z7756 u98 98) u116 116),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3760,Z5296⟩⟩,⟨⟨⟨(R u1 Z426 1),Z5436,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1873,(R (R Z6957 u70 70) u82 82),Z1873,Z1873⟩,Z3026,Z4828⟩,⟨⟨(R u50 Z901 50),Z5571,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨Z2172,(R Z7279 u116 116),Z2172,Z2172⟩,Z3250,Z4982⟩,⟨⟨Z1266,Z5719,Z1266,Z1266⟩,⟨(R u48 Z2364 48),(R (R Z7545 u82 82) u101 101),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3528,Z5131⟩,⟨⟨(R u96 Z1549 96),(R (R Z6548 u98 98) u116 116),(R u96 Z1549 96),(R u96 Z1549 96)⟩,Z2647,Z3859,Z5326⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5332,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u96 Z1561 96),(R Z6603 u101 101),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u50 Z2746 50),Z3866⟩,⟨⟨Z475,Z5442,Z475,Z475⟩,⟨Z1929,(R (R (R Z6971 u70 70) u85 85) u89 89),Z1929,Z1929⟩,Z3032,Z4837⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z5592,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨Z2189,(R (R Z7310 u82 82) u98 98),Z2189,Z2189⟩,(R u48 (R u32 Z3274 32) 48),Z4991⟩,⟨⟨Z1315,Z5737,Z1315,Z1315⟩,⟨(R u112 Z2386 112),(R (R Z7552 u82 82) u116 116),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3559,Z5139⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5356,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u96 Z1608 96),Z6761,(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R (R Z2813 u51 51) u53 53),Z4739⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z5464,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R (R Z2025 u71 71) u101 101),(R (R (R Z7083 u71 71) u82 82) u85 85),(R (R Z2025 u71 71) u101 101),(R (R Z2025 u71 71) u101 101)⟩,Z3101,Z4878⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5619,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z2235,(R Z7358 u98 98),Z2235,Z2235⟩,Z3333,Z5022⟩,⟨⟨Z1376,Z5822,Z1376,Z1376⟩,⟨(R u112 Z2430 112),(R (R Z7592 u83 83) u98 98),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3645,Z5171⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5383,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1656 96),(R (R Z6812 u83 83) u116 116),(R u96 Z1656 96),(R u96 Z1656 96)⟩,Z2864,Z4788⟩,⟨⟨(R u77 Z654 77),Z5483,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u112 Z2065 112),(R (R Z7162 u71 71) u116 116),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3168,Z4942⟩,⟨⟨Z1164,Z5657,Z1164,Z1164⟩,⟨(R u112 Z2273 112),(R (R Z7507 u82 82) u85 85),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3434,Z5083⟩,⟨⟨(R u32 Z1431 32),Z6221,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2469 48),(R (R Z7690 u89 89) u98 98),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3708,Z5238⟩⟩,⟨⟨⟨Z357,Z5420,Z357,Z357⟩,⟨(R (R Z1815 u67 67) u97 97),(R (R Z6909 u70 70) u101 101),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,Z2978,Z4808⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5522,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z2134 u73 73) u97 97),(R Z7235 u85 85),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,Z3208,Z4966⟩,⟨⟨(R u32 Z1221 32),Z5691,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u77 Z2337 77),(R (R Z7526 u82 82) u98 98),(R u77 Z2337 77),(R u77 Z2337 77)⟩,Z3495,Z5115⟩,⟨⟨(R (R Z1514 u85 85) u89 89),(R (R Z6409 u83 83) u98 98),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u50 (R u49 Z2526 49) 50),(R Z7767 u98 98),(R u50 (R u49 Z2526 49) 50),(R u50 (R u49 Z2526 49) 50)⟩,Z3820,Z5313⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5339,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u32 Z1576 32),(R (R Z6718 u70 70) u83 83),(R u32 Z1576 32),(R u32 Z1576 32)⟩,Z2774,Z3878⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z5446,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨Z1950,(R (R Z6992 u70 70) u98 98),Z1950,Z1950⟩,Z3037,Z4847⟩,⟨⟨Z992,Z5600,Z992,Z992⟩,⟨Z2203,(R Z7316 u82 82),Z2203,Z2203⟩,(R u112 (R u96 Z3300 96) 112),Z4996⟩,⟨⟨Z1322,Z5754,Z1322,Z1322⟩,⟨(R u48 Z2402 48),(R (R Z7556 u82 82) u116 116),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3572,Z5147⟩⟩,⟨⟨⟨Z141,Z5363,Z141,Z141⟩,⟨(R u32 Z1638 32),(R (R Z6795 u82 82) u89 89),(R u32 Z1638 32),(R u32 Z1638 32)⟩,Z2819,Z4745⟩,⟨⟨Z581,Z5468,Z581,Z581⟩,⟨(R u48 Z2032 48),(R (R Z7088 u71 71) u82 82),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3121,Z4908⟩,⟨⟨Z1101,Z5626,Z1101,Z1101⟩,⟨Z2242,Z7391,Z2242,Z2242⟩,Z3372,Z5061⟩,⟨⟨Z1385,(R Z5973 u82 82),Z1385,Z1385⟩,⟨(R u112 Z2434 112),(R Z7615 u83 83),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3656,Z5179⟩⟩,⟨⟨⟨Z263,Z5390,Z263,Z263⟩,⟨Z1725,(R Z6841 u98 98),Z1725,Z1725⟩,(R Z2887 u116 116),Z4792⟩,⟨⟨Z688,Z5493,Z688,Z688⟩,⟨(R u112 Z2073 112),(R (R Z7204 u82 82) u89 89),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3189,Z4946⟩,⟨⟨Z1173,Z5665,Z1173,Z1173⟩,⟨(R u112 Z2280 112),(R (R Z7513 u82 82) u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3451,Z5090⟩,⟨⟨(R u96 Z1446 96),(R (R Z6357 u82 82) u89 89),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2474 112),(R (R Z7720 u89 89) u116 116),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3733,Z5256⟩⟩,⟨⟨⟨(R (R Z403 u70 70) u71 71),Z5424,(R (R Z403 u70 70) u71 71),(R (R Z403 u70 70) u71 71)⟩,⟨Z1822,(R (R (R Z6947 u70 70) u82 82) u85 85),Z1822,Z1822⟩,(R Z2996 u114 114),Z4813⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5531,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z2145,(R Z7245 u89 89),Z2145,Z2145⟩,Z3223,Z4970⟩,⟨⟨(R u96 Z1238 96),Z5701,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2349 48),(R (R Z7530 u82 82) u98 98),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3505,Z5120⟩,⟨⟨(R u32 Z1522 32),(R Z6533 u98 98),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u50 (R u49 Z2531 49) 50),(R Z7837 u116 116),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,Z3826,Z5317⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5344,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u32 Z1580 32),(R (R Z6738 u71 71) u98 98),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R Z2783 u114 114),Z3883⟩,⟨⟨Z512,Z5453,Z512,Z512⟩,⟨(R (R Z1976 u70 70) u98 98),(R (R Z7000 u70 70) u98 98),(R (R Z1976 u70 70) u98 98),(R (R Z1976 u70 70) u98 98)⟩,Z3046,Z4854⟩,⟨⟨Z1005,Z5607,Z1005,Z1005⟩,⟨Z2210,(R (R Z7322 u83 83) u98 98),Z2210,Z2210⟩,Z3317,Z5006⟩,⟨⟨Z1328,Z5777,Z1328,Z1328⟩,⟨(R u48 Z2406 48),(R Z7565 u82 82),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3596,Z5157⟩⟩,⟨⟨⟨Z161,Z5372,Z161,Z161⟩,⟨(R u96 Z1644 96),(R Z6799 u82 82),(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2823,Z4757⟩,⟨⟨Z593,Z5473,Z593,Z593⟩,⟨(R u48 Z2041 48),(R (R Z7094 u71 71) u82 82),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3137,Z4915⟩,⟨⟨Z1107,Z5633,Z1107,Z1107⟩,⟨(R u48 Z2249 48),(R (R Z7494 u82 82) u83 83),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3392,Z5072⟩,⟨⟨Z1413,(R Z6035 u70 70),Z1413,Z1413⟩,⟨(R u48 Z2456 48),(R (R Z7645 u85 85) u98 98),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3668,Z5192⟩⟩,⟨⟨⟨Z308,Z5397,Z308,Z308⟩,⟨(R u50 Z1732 50),(R Z6846 u98 98),(R u50 Z1732 50),(R u50 Z1732 50)⟩,(R u113 Z2921 113),Z4799⟩,⟨⟨Z697,Z5509,Z697,Z697⟩,⟨Z2084,(R Z7212 u82 82),Z2084,Z2084⟩,Z3194,Z4954⟩,⟨⟨(R u32 Z1203 32),Z5671,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2287 112),(R (R Z7518 u82 82) u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3456,Z5095⟩,⟨⟨(R u96 Z1457 96),(R (R Z6363 u82 82) u98 98),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2487 112),(R (R Z7748 u98 98) u116 116),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3756,Z5286⟩⟩,⟨⟨⟨(R u1 Z415 1),Z5433,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1843,(R (R Z6952 u70 70) u82 82),Z1843,Z1843⟩,Z3006,Z4819⟩,⟨⟨(R u50 Z896 50),Z5550,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨Z2158,(R Z7255 u98 98),Z2158,Z2158⟩,Z3235,Z4979⟩,⟨⟨(R u96 Z1245 96),Z5716,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2360 48),(R (R Z7539 u82 82) u101 101),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3521,Z5127⟩,⟨⟨(R u32 Z1535 32),(R (R Z6545 u98 98) u116 116),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u113 Z2615 113),Z3832,Z5321⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z5351,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u96 Z1602 96),(R Z6754 u98 98),(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z2796,Z4735⟩,⟨⟨Z531,Z5457,Z531,Z531⟩,⟨Z1993,(R (R Z7054 u71 71) u82 82),Z1993,Z1993⟩,Z3077,Z4862⟩,⟨⟨(R (R Z1040 u83 83) u116 116),Z5611,(R (R Z1040 u83 83) u116 116),(R (R Z1040 u83 83) u116 116)⟩,⟨Z2228,(R Z7353 u98 98),Z2228,Z2228⟩,Z3323,Z5014⟩,⟨⟨(R Z1359 u82 82),Z5801,(R Z1359 u82 82),(R Z1359 u82 82)⟩,⟨(R u48 Z2410 48),(R (R Z7588 u83 83) u98 98),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3618,Z5164⟩⟩,⟨⟨⟨Z187,Z5376,Z187,Z187⟩,⟨(R u96 Z1649 96),(R Z6804 u82 82),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2835,Z4782⟩,⟨⟨(R u77 (R u69 Z646 69) 77),Z5477,(R u77 (R u69 Z646 69) 77),(R u77 (R u69 Z646 69) 77)⟩,⟨(R u48 Z2050 48),(R (R (R Z7112 u71 71) u85 85) u116 116),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3152,Z4938⟩,⟨⟨Z1121,Z5646,Z1121,Z1121⟩,⟨(R u48 Z2259 48),(R (R (R Z7502 u82 82) u85 85) u98 98),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3397,Z5079⟩,⟨⟨(R u32 Z1420 32),(R (R Z6131 u71 71) u98 98),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2462 48),(R (R Z7667 u85 85) u116 116),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3684,Z5209⟩⟩,⟨⟨⟨(R Z323 u5 5),Z5407,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨(R (R Z1788 u33 33) u51 51),Z6878,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,(R u113 Z2933 113),Z4803⟩,⟨⟨(R Z748 u13 13),Z5514,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨Z2110,(R Z7220 u83 83),Z2110,Z2110⟩,Z3204,Z4959⟩,⟨⟨(R u32 Z1212 32),Z5679,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z2317 u13 13),(R (R Z7522 u82 82) u98 98),(R Z2317 u13 13),(R Z2317 u13 13)⟩,Z3463,Z5102⟩,⟨⟨(R Z1489 u13 13),(R (R Z6378 u82 82) u116 116),(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R Z7757 u98 98) u116 116),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩,Z3761,Z5299⟩⟩,⟨⟨⟨Z459,Z5437,Z459,Z459⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R Z6958 u70 70) u82 82),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,Z3028,Z4829⟩,⟨⟨(R u50 Z902 50),Z5587,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨(R Z2183 u98 98),(R Z7280 u116 116),(R Z2183 u98 98),(R Z2183 u98 98)⟩,Z3252,Z4983⟩,⟨⟨(R (R Z1278 u17 17) u57 57),Z5724,(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,⟨(R u112 Z2375 112),(R (R Z7546 u82 82) u116 116),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3533,Z5132⟩,⟨⟨(R u96 Z1556 96),(R Z6553 u98 98),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u113 Z2708 113),Z3860,Z5327⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5333,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u32 Z1573 32),Z6641,(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z2750,Z3868⟩,⟨⟨Z478,Z5443,Z478,Z478⟩,⟨Z1931,(R (R (R Z6972 u70 70) u85 85) u98 98),Z1931,Z1931⟩,Z3033,Z4839⟩,⟨⟨(R (R Z960 u17 17) u51 51),Z5597,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨Z2192,(R Z7311 u82 82),Z2192,Z2192⟩,(R u48 (R u32 Z3280 32) 48),Z4992⟩,⟨⟨Z1316,Z5738,Z1316,Z1316⟩,⟨(R u112 Z2388 112),(R (R Z7553 u82 82) u116 116),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3560,Z5140⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5357,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u32 Z1633 32),(R Z6769 u98 98),(R u32 Z1633 32),(R u32 Z1633 32)⟩,Z2815,Z4741⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z5465,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R (R Z2026 u71 71) u101 101),(R (R (R Z7084 u71 71) u82 82) u89 89),(R (R Z2026 u71 71) u101 101),(R (R Z2026 u71 71) u101 101)⟩,(R Z3103 u116 116),Z4905⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5620,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z2239,(R Z7359 u98 98),Z2239,Z2239⟩,Z3335,Z5028⟩,⟨⟨Z1380,Z5841,Z1380,Z1380⟩,⟨(R u112 Z2431 112),(R (R Z7594 u83 83) u98 98),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3649,Z5172⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5384,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u96 Z1658 96),(R (R Z6819 u85 85) u98 98),(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z2865,Z4789⟩,⟨⟨(R u77 (R u69 Z659 69) 77),Z5487,(R u77 (R u69 Z659 69) 77),(R u77 (R u69 Z659 69) 77)⟩,⟨(R u112 Z2067 112),(R Z7174 u82 82),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3179,Z4943⟩,⟨⟨Z1167,Z5658,Z1167,Z1167⟩,⟨(R u112 Z2274 112),(R (R Z7508 u82 82) u85 85),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3436,Z5087⟩,⟨⟨(R u32 Z1432 32),(R (R Z6349 u82 82) u83 83),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2471 48),(R (R (R Z7691 u89 89) u98 98) u116 116),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3710,Z5240⟩⟩,⟨⟨⟨Z377,Z5421,Z377,Z377⟩,⟨(R (R Z1817 u67 67) u97 97),(R Z6916 u70 70),(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,Z2984,Z4809⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5523,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z2135 u73 73) u97 97),(R (R Z7238 u89 89) u98 98),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,Z3210,Z4967⟩,⟨⟨(R u96 Z1229 96),Z5692,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u77 Z2340 77),(R (R Z7527 u82 82) u98 98),(R u77 Z2340 77),(R u77 Z2340 77)⟩,Z3500,Z5117⟩,⟨⟨Z1519,(R (R Z6411 u83 83) u98 98),Z1519,Z1519⟩,⟨(R u50 (R u49 Z2528 49) 50),(R Z7768 u98 98),(R u50 (R u49 Z2528 49) 50),(R u50 (R u49 Z2528 49) 50)⟩,Z3821,Z5314⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5340,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u32 Z1577 32),(R (R Z6721 u70 70) u98 98),(R u32 Z1577 32),(R u32 Z1577 32)⟩,Z2775,Z3880⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z5447,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R (R (R Z1972 u70 70) u98 98) u101 101),(R (R (R Z6995 u70 70) u98 98) u116 116),(R (R (R Z1972 u70 70) u98 98) u101 101),(R (R (R Z1972 u70 70) u98 98) u101 101)⟩,Z3038,Z4848⟩,⟨⟨Z993,Z5601,Z993,Z993⟩,⟨Z2204,(R Z7317 u82 82),Z2204,Z2204⟩,(R u112 (R u96 Z3306 96) 112),Z4997⟩,⟨⟨Z1324,Z5760,Z1324,Z1324⟩,⟨(R u48 Z2403 48),(R Z7559 u82 82),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3575,Z5150⟩⟩,⟨⟨⟨Z158,Z5364,Z158,Z158⟩,⟨(R u32 Z1640 32),(R (R Z6796 u82 82) u98 98),(R u32 Z1640 32),(R u32 Z1640 32)⟩,Z2820,Z4750⟩,⟨⟨Z588,Z5469,Z588,Z588⟩,⟨(R u48 Z2035 48),(R (R (R Z7089 u71 71) u82 82) u116 116),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3132,Z4911⟩,⟨⟨Z1102,Z5627,Z1102,Z1102⟩,⟨(R u48 Z2243 48),(R (R (R Z7490 u82 82) u83 83) u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3384,Z5066⟩,⟨⟨(R (R Z1407 u83 83) u89 89),(R Z5977 u83 83),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨(R u112 Z2435 112),(R (R Z7622 u83 83) u116 116),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3658,Z5181⟩⟩,⟨⟨⟨Z267,Z5391,Z267,Z267⟩,⟨(R u50 Z1726 50),(R (R Z6842 u98 98) u116 116),(R u50 Z1726 50),(R u50 Z1726 50)⟩,Z2890,Z4793⟩,⟨⟨(R Z692 u13 13),Z5494,(R Z692 u13 13),(R Z692 u13 13)⟩,⟨(R u112 Z2074 112),(R (R Z7205 u82 82) u98 98),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3191,Z4951⟩,⟨⟨(R (R Z1198 u71 71) u85 85),Z5666,(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R u112 Z2281 112),(R (R (R Z7514 u82 82) u89 89) u101 101),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3452,Z5091⟩,⟨⟨(R u96 Z1450 96),(R (R Z6359 u82 82) u89 89),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2477 112),(R (R Z7735 u98 98) u116 116),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3735,Z5271⟩⟩,⟨⟨⟨(R Z404 u71 71),Z5430,(R Z404 u71 71),(R Z404 u71 71)⟩,⟨Z1828,(R (R (R Z6948 u70 70) u82 82) u89 89),Z1828,Z1828⟩,(R Z2997 u114 114),Z4814⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5537,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z2146,(R Z7250 u98 98),Z2146,Z2146⟩,Z3225,Z4971⟩,⟨⟨(R u96 Z1241 96),Z5703,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2350 48),(R (R Z7533 u82 82) u116 116),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3506,Z5121⟩,⟨⟨(R u32 Z1530 32),(R Z6535 u98 98),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u50 (R u49 Z2532 49) 50),(R Z7841 u116 116),(R u50 (R u49 Z2532 49) 50),(R u50 (R u49 Z2532 49) 50)⟩,Z3829,Z5318⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z5345,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u32 Z1581 32),(R Z6750 u82 82),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R Z2785 u114 114),Z3884⟩,⟨⟨Z518,Z5454,Z518,Z518⟩,⟨Z1977,(R (R Z7011 u70 70) u101 101),Z1977,Z1977⟩,Z3049,Z4859⟩,⟨⟨Z1010,Z5608,Z1010,Z1010⟩,⟨Z2211,(R (R Z7335 u85 85) u101 101),Z2211,Z2211⟩,Z3319,Z5011⟩,⟨⟨Z1333,Z5778,Z1333,Z1333⟩,⟨(R u48 Z2407 48),(R Z7566 u82 82),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3614,Z5158⟩⟩,⟨⟨⟨Z184,Z5373,Z184,Z184⟩,⟨(R u96 Z1645 96),(R (R Z6800 u82 82) u116 116),(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z2827,Z4761⟩,⟨⟨Z614,Z5474,Z614,Z614⟩,⟨(R u48 Z2045 48),(R (R (R Z7097 u71 71) u83 83) u98 98),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3138,Z4920⟩,⟨⟨Z1112,Z5637,Z1112,Z1112⟩,⟨(R u48 Z2253 48),(R (R (R Z7495 u82 82) u83 83) u116 116),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3393,Z5073⟩,⟨⟨(R u32 Z1414 32),(R (R Z6045 u70 70) u82 82),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2457 48),(R (R (R Z7646 u85 85) u98 98) u116 116),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3672,Z5196⟩⟩,⟨⟨⟨Z309,Z5398,Z309,Z309⟩,⟨Z1765,(R Z6847 u98 98),Z1765,Z1765⟩,(R u113 Z2924 113),Z4800⟩,⟨⟨(R Z723 u70 70),Z5511,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R (R Z2107 u33 33) u57 57),(R Z7213 u82 82),(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,Z3201,Z4956⟩,⟨⟨(R u32 Z1206 32),Z5673,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2295,(R (R Z7519 u82 82) u89 89),Z2295,Z2295⟩,Z3458,Z5096⟩,⟨⟨(R u96 Z1458 96),(R (R Z6364 u82 82) u98 98),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u113 Z2511 113),(R (R Z7754 u98 98) u116 116),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3758,Z5290⟩⟩,⟨⟨⟨(R u1 Z420 1),Z5434,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1844,(R (R (R Z6953 u70 70) u82 82) u116 116),Z1844,Z1844⟩,Z3009,Z4825⟩,⟨⟨(R u50 Z898 50),Z5552,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨Z2159,(R Z7272 u116 116),Z2159,Z2159⟩,Z3236,Z4980⟩,⟨⟨(R u96 Z1247 96),Z5717,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2361 48),(R (R (R Z7540 u82 82) u101 101) u116 116),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3522,Z5128⟩,⟨⟨(R u96 Z1546 96),(R (R Z6546 u98 98) u116 116),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u50 Z2644 50),Z3854,Z5322⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z5352,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u96 Z1603 96),Z6755,(R u96 Z1603 96),(R u96 Z1603 96)⟩,Z2797,Z4736⟩,⟨⟨Z544,Z5458,Z544,Z544⟩,⟨Z1996,(R (R Z7056 u71 71) u85 85),Z1996,Z1996⟩,Z3081,Z4867⟩,⟨⟨Z1044,Z5616,Z1044,Z1044⟩,⟨Z2229,(R (R Z7354 u98 98) u101 101),Z2229,Z2229⟩,Z3325,Z5015⟩,⟨⟨Z1360,Z5806,Z1360,Z1360⟩,⟨(R u48 Z2411 48),(R (R (R Z7589 u83 83) u98 98) u101 101),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3619,Z5166⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5377,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u96 Z1651 96),(R Z6805 u82 82),(R u96 Z1651 96),(R u96 Z1651 96)⟩,Z2839,Z4784⟩,⟨⟨(R u77 Z647 77),Z5480,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u112 Z2058 112),(R (R (R Z7118 u71 71) u89 89) u98 98),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3153,Z4939⟩,⟨⟨Z1148,Z5653,Z1148,Z1148⟩,⟨(R u48 Z2260 48),(R (R Z7503 u82 82) u85 85),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3399,Z5080⟩,⟨⟨(R u32 Z1424 32),(R Z6193 u98 98),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2463 48),(R Z7670 u85 85),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3699,Z5212⟩⟩,⟨⟨⟨(R Z326 u5 5),Z5411,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R (R Z1789 u33 33) u51 51),(R (R (R Z6887 u70 70) u71 71) u82 82),(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,(R u113 Z2936 113),Z4804⟩,⟨⟨Z749,Z5515,Z749,Z749⟩,⟨(R Z2130 u97 97),(R Z7224 u83 83),(R Z2130 u97 97),(R Z2130 u97 97)⟩,Z3205,Z4960⟩,⟨⟨(R u32 Z1215 32),Z5685,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2318 u13 13),(R (R (R Z7523 u82 82) u98 98) u101 101),(R Z2318 u13 13),(R Z2318 u13 13)⟩,Z3464,Z5109⟩,⟨⟨(R Z1490 u13 13),(R (R Z6380 u82 82) u116 116),(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨(R u50 (R u49 Z2523 49) 50),(R (R Z7758 u98 98) u116 116),(R u50 (R u49 Z2523 49) 50),(R u50 (R u49 Z2523 49) 50)⟩,Z3762,Z5301⟩⟩,⟨⟨⟨Z469,Z5438,Z469,Z469⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z6960 u70 70) u83 83) u89 89),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,Z3029,Z4831⟩,⟨⟨(R u50 Z903 50),Z5588,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨(R Z2184 u98 98),(R Z7282 u116 116),(R Z2184 u98 98),(R Z2184 u98 98)⟩,Z3260,Z4984⟩,⟨⟨(R (R Z1279 u17 17) u57 57),Z5725,(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,⟨(R u112 Z2376 112),(R Z7548 u82 82),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3536,Z5136⟩,⟨⟨(R u96 Z1557 96),(R Z6555 u98 98),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u113 Z2712 113),Z3861,Z5328⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z5334,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u32 Z1574 32),Z6701,(R u32 Z1574 32),(R u32 Z1574 32)⟩,Z2762,Z3874⟩,⟨⟨Z479,Z5444,Z479,Z479⟩,⟨Z1937,(R (R (R Z6974 u70 70) u85 85) u101 101),Z1937,Z1937⟩,Z3034,Z4840⟩,⟨⟨(R (R Z962 u17 17) u51 51),Z5598,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨Z2199,(R Z7313 u82 82),Z2199,Z2199⟩,(R u48 (R u32 Z3283 32) 48),Z4993⟩,⟨⟨Z1317,Z5742,Z1317,Z1317⟩,⟨(R u112 Z2390 112),(R (R Z7554 u82 82) u116 116),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3564,Z5141⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5361,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u32 Z1635 32),(R (R Z6793 u82 82) u83 83),(R u32 Z1635 32),(R u32 Z1635 32)⟩,Z2816,Z4742⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z5466,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R (R Z2029 u71 71) u101 101),(R (R (R Z7085 u71 71) u82 82) u98 98),(R (R Z2029 u71 71) u101 101),(R (R Z2029 u71 71) u101 101)⟩,(R Z3104 u116 116),Z4906⟩,⟨⟨Z1095,Z5624,Z1095,Z1095⟩,⟨Z2240,(R Z7361 u98 98),Z2240,Z2240⟩,Z3337,Z5036⟩,⟨⟨Z1382,Z5846,Z1382,Z1382⟩,⟨(R u112 Z2432 112),(R (R Z7596 u83 83) u98 98),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3651,Z5173⟩⟩,⟨⟨⟨Z261,Z5385,Z261,Z261⟩,⟨Z1723,(R (R Z6829 u89 89) u98 98),Z1723,Z1723⟩,Z2866,Z4790⟩,⟨⟨(R u77 Z660 77),Z5488,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u112 Z2070 112),(R Z7178 u98 98),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3182,Z4944⟩,⟨⟨Z1169,Z5662,Z1169,Z1169⟩,⟨(R u112 Z2275 112),(R (R Z7509 u82 82) u85 85),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3437,Z5088⟩,⟨⟨(R u96 Z1444 96),(R (R Z6351 u82 82) u83 83),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2472 112),(R (R Z7694 u89 89) u98 98),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3716,Z5248⟩⟩,⟨⟨⟨Z378,Z5422,Z378,Z378⟩,⟨Z1818,(R (R Z6922 u70 70) u98 98),Z1818,Z1818⟩,Z2985,Z4810⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5525,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z2136,(R Z7241 u89 89),Z2136,Z2136⟩,Z3211,Z4968⟩,⟨⟨(R u96 Z1235 96),Z5693,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2342 u101 101),(R (R Z7528 u82 82) u98 98),(R Z2342 u101 101),(R Z2342 u101 101)⟩,Z3501,Z5118⟩,⟨⟨(R u32 Z1520 32),(R (R Z6425 u83 83) u116 116),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u50 (R u49 Z2529 49) 50),(R Z7819 u116 116),(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,Z3823,Z5315⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5342,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u32 Z1578 32),(R (R Z6725 u70 70) u116 116),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R Z2781 u114 114),Z3881⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z5448,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R (R (R Z1973 u70 70) u98 98) u101 101),(R (R Z6997 u70 70) u98 98),(R (R (R Z1973 u70 70) u98 98) u101 101),(R (R (R Z1973 u70 70) u98 98) u101 101)⟩,Z3042,Z4850⟩,⟨⟨Z999,Z5602,Z999,Z999⟩,⟨Z2205,(R Z7318 u82 82),Z2205,Z2205⟩,(R u112 (R u96 Z3309 96) 112),Z5001⟩,⟨⟨Z1325,Z5768,Z1325,Z1325⟩,⟨(R u48 Z2404 48),(R Z7560 u82 82),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3578,Z5151⟩⟩,⟨⟨⟨Z159,Z5365,Z159,Z159⟩,⟨(R u32 Z1642 32),(R Z6797 u82 82),(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z2821,Z4752⟩,⟨⟨Z590,Z5470,Z590,Z590⟩,⟨(R u48 Z2038 48),(R (R Z7091 u71 71) u82 82),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3133,Z4912⟩,⟨⟨Z1103,Z5631,Z1103,Z1103⟩,⟨(R u48 Z2247 48),(R (R (R Z7491 u82 82) u83 83) u98 98),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3385,Z5067⟩,⟨⟨(R (R Z1408 u83 83) u89 89),(R Z5991 u98 98),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R u112 Z2436 112),(R (R (R Z7633 u85 85) u89 89) u98 98),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3663,Z5182⟩⟩,⟨⟨⟨(R Z270 u5 5),Z5392,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u50 Z1728 50),(R Z6844 u98 98),(R u50 Z1728 50),(R u50 Z1728 50)⟩,(R Z2891 u116 116),Z4794⟩,⟨⟨(R Z694 u13 13),Z5498,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R u112 Z2076 112),(R Z7208 u82 82),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3192,Z4952⟩,⟨⟨(R (R Z1199 u71 71) u83 83),Z5667,(R (R Z1199 u71 71) u83 83),(R (R Z1199 u71 71) u83 83)⟩,⟨(R u112 Z2285 112),(R (R Z7515 u82 82) u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3454,Z5092⟩,⟨⟨(R u96 Z1452 96),(R (R Z6361 u82 82) u98 98),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2478 112),(R Z7740 u98 98),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3739,Z5275⟩⟩,⟨⟨⟨(R u1 Z408 1),Z5431,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1834,(R (R (R Z6949 u70 70) u82 82) u98 98),Z1834,Z1834⟩,Z2999,Z4816⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5542,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z2153,(R (R Z7251 u98 98) u116 116),Z2153,Z2153⟩,Z3226,Z4972⟩,⟨⟨(R u96 Z1242 96),Z5707,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2352 48),(R Z7535 u82 82),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3510,Z5122⟩,⟨⟨(R u32 Z1531 32),(R Z6541 u98 98),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u113 Z2612 113),Z3830,Z5319⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z5346,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u32 Z1582 32),(R Z6751 u83 83),(R u32 Z1582 32),(R u32 Z1582 32)⟩,Z2787,Z3885⟩,⟨⟨Z519,Z5455,Z519,Z519⟩,⟨Z1989,(R (R Z7024 u70 70) u116 116),Z1989,Z1989⟩,Z3051,Z4860⟩,⟨⟨Z1015,Z5609,Z1015,Z1015⟩,⟨Z2212,(R Z7338 u85 85),Z2212,Z2212⟩,Z3320,Z5012⟩,⟨⟨(R (R Z1354 u82 82) u89 89),Z5796,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨(R u48 Z2408 48),(R (R (R Z7568 u83 83) u85 85) u98 98),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3615,Z5159⟩⟩,⟨⟨⟨Z185,Z5374,Z185,Z185⟩,⟨(R u96 Z1647 96),(R Z6802 u82 82),(R u96 Z1647 96),(R u96 Z1647 96)⟩,Z2828,Z4767⟩,⟨⟨Z616,Z5475,Z616,Z616⟩,⟨(R u48 Z2047 48),(R (R Z7098 u71 71) u83 83),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3141,Z4921⟩,⟨⟨Z1114,Z5638,Z1114,Z1114⟩,⟨(R u48 Z2254 48),(R (R Z7500 u82 82) u83 83),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3394,Z5075⟩,⟨⟨(R u32 Z1418 32),(R (R Z6063 u70 70) u98 98),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2459 48),(R (R Z7647 u85 85) u98 98),(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3675,Z5199⟩⟩,⟨⟨⟨Z310,Z5402,Z310,Z310⟩,⟨Z1770,Z6851,Z1770,Z1770⟩,(R u113 Z2927 113),Z4801⟩,⟨⟨Z724,Z5512,Z724,Z724⟩,⟨(R (R Z2108 u33 33) u57 57),(R Z7214 u82 82),(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,Z3202,Z4957⟩,⟨⟨(R u32 Z1209 32),Z5674,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2309,(R (R Z7520 u82 82) u89 89),Z2309,Z2309⟩,Z3460,Z5097⟩,⟨⟨Z1466,(R Z6373 u82 82),Z1466,Z1466⟩,⟨(R u113 Z2512 113),(R (R Z7755 u98 98) u116 116),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3759,Z5292⟩⟩,⟨⟨⟨(R u1 Z421 1),Z5435,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R (R Z1865 u98 98) u116 116),(R (R Z6955 u70 70) u82 82),(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,Z3018,Z4826⟩,⟨⟨(R u50 Z899 50),Z5558,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨Z2162,Z7275,Z2162,Z2162⟩,Z3248,Z4981⟩,⟨⟨Z1255,Z5718,Z1255,Z1255⟩,⟨(R u48 Z2363 48),(R (R Z7542 u82 82) u101 101),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3524,Z5129⟩,⟨⟨(R u96 Z1548 96),(R (R Z6547 u98 98) u116 116),(R u96 Z1548 96),(R u96 Z1548 96)⟩,Z2645,Z3858,Z5323⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z5353,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u96 Z1604 96),(R Z6758 u116 116),(R u96 Z1604 96),(R u96 Z1604 96)⟩,Z2807,Z4737⟩,⟨⟨Z545,Z5459,Z545,Z545⟩,⟨Z2002,(R Z7064 u71 71),Z2002,Z2002⟩,(R Z3099 u116 116),Z4871⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z5617,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z2230,(R (R Z7356 u98 98) u116 116),Z2230,Z2230⟩,Z3326,Z5016⟩,⟨⟨Z1374,Z5810,Z1374,Z1374⟩,⟨(R u112 Z2428 112),(R (R Z7590 u83 83) u98 98),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3620,Z5167⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5381,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u96 Z1652 96),(R (R Z6808 u83 83) u98 98),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2840,Z4785⟩,⟨⟨(R u77 Z648 77),Z5481,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u112 Z2061 112),(R (R (R Z7131 u71 71) u98 98) u116 116),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3156,Z4940⟩,⟨⟨Z1160,Z5654,Z1160,Z1160⟩,⟨(R u48 Z2261 48),(R (R Z7505 u82 82) u85 85),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3432,Z5081⟩,⟨⟨(R u32 Z1425 32),Z6205,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2464 48),(R (R Z7677 u85 85) u116 116),(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3701,Z5215⟩⟩,⟨⟨⟨Z354,Z5418,Z354,Z354⟩,⟨(R (R Z1791 u33 33) u51 51),(R (R Z6903 u70 70) u82 82),(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,Z2946,Z4806⟩,⟨⟨(R Z775 u71 71),Z5516,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R (R Z2131 u73 73) u97 97),(R (R Z7228 u85 85) u98 98),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,Z3206,Z4961⟩,⟨⟨(R u32 Z1218 32),Z5686,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2319 u13 13),(R (R Z7524 u82 82) u98 98),(R Z2319 u13 13),(R Z2319 u13 13)⟩,Z3465,Z5113⟩,⟨⟨(R u77 Z1502 77),(R Z6381 u82 82),(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨(R u50 (R u49 Z2524 49) 50),(R Z7762 u98 98),(R u50 (R u49 Z2524 49) 50),(R u50 (R u49 Z2524 49) 50)⟩,Z3763,Z5302⟩⟩,⟨⟨⟨Z471,Z5439,Z471,Z471⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z6961 u70 70) u83 83) u98 98),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,Z3030,Z4832⟩,⟨⟨(R Z904 u17 17),Z5589,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z2185,(R (R Z7308 u82 82) u85 85),Z2185,Z2185⟩,Z3261,Z4985⟩,⟨⟨(R (R Z1280 u17 17) u57 57),Z5732,(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,⟨(R u112 Z2377 112),(R Z7549 u82 82),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3543,Z5137⟩,⟨⟨(R u96 Z1558 96),(R Z6557 u98 98),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u113 Z2718 113),Z3862,Z5330⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17626 ok17626)
