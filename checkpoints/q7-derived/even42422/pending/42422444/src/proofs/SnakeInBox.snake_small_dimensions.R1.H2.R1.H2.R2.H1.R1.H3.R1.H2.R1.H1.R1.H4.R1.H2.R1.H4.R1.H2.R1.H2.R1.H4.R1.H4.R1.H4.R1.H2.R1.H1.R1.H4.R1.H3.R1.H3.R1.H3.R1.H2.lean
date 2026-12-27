import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1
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
private def s23732 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 927848736225869854) (lf 1106053) (lf 1106053)) (node (lf 1062952877763625100) (lf 9372026969911710318676) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 131405532684431) (lf 111061681422372) (lf 131405532684431) (lf 131405532684431)) (lf 140203907735759)) (node (node (lf 112711552966797) (lf 9372080975723843518480) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819292327) (lf 1157552657516003348) (lf 12819292327) (lf 12819292327)) (node (lf 119311441748167) (lf 130851950936086) (lf 119311441748167) (lf 119311441748167)) (lf 2040041)) (node (node (lf 30238650343447) (lf 9298122869240100470812) (lf 30238650343447) (lf 30238650343447)) (node (lf 516157) (lf 1157552660871446598) (lf 516157) (lf 516157)) (node (lf 8523604059) (lf 129756465823826) (lf 8523604059) (lf 8523604059)) (lf 3383707)) (node (node (lf 99517145063557) (lf 8855364991469339918380) (lf 99517145063557) (lf 99517145063557)) (node (lf 57729259970569) (lf 945866981549686792) (lf 57729259970569) (lf 57729259970569)) (lf 62129453998121) (lf 3227975))) (node (node (node (lf 13221798021) (lf 1080973874818842696) (lf 13221798021) (lf 13221798021)) (node (lf 1071961176664227982) (lf 725160912994074632) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14027448525) (lf 1062964970310697042) (lf 14027448525) (lf 14027448525)) (lf 62129856946281)) (node (node (lf 927837190414786694) (lf 7822176175558769311768) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 12416639129) (lf 13153894433) (lf 12416639129) (lf 12416639129)) (node (lf 8120901719) (lf 8560181045397803286550) (lf 8120901719) (lf 8120901719)) (lf 140204713140459)) (node (node (lf 7896026205551489900690) (lf 7822239229252087496734) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 2105529) (lf 1157555961956515948) (lf 2105529) (lf 2105529)) (node (lf 778321) (lf 9224254832549881741348) (lf 778321) (lf 778321)) (lf 3293463)) (node (node (lf 100616656707719) (lf 8855337970971087274030) (lf 100616656707719) (lf 100616656707719)) (node (lf 7969930299079227113608) (lf 11007000612) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 8855486620552901755048) (lf 3539291))) (node (node (node (lf 40134926082057) (lf 5829873768000938803216) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879653521) (lf 1319052) (lf 11879653521) (lf 11879653521)) (node (lf 120410819158163) (lf 115458653700116) (lf 120410819158163) (lf 120410819158163)) (lf 16711852213)) (node (node (lf 10134659219) (lf 9298059816646293913624) (lf 10134659219) (lf 10134659219)) (node (lf 4094074925) (lf 891802896977936420) (lf 4094074925) (lf 4094074925)) (node (lf 1794139) (lf 13557334052) (lf 1794139) (lf 1794139)) (lf 14020102025499227422780)) (node (node (lf 1279072875734892573) (lf 9372026940224896368670) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 125907840344261) (lf 8559955857719852957704) (lf 125907840344261) (lf 125907840344261)) (node (lf 2105553) (lf 909835989533900868) (lf 2105553) (lf 2105553)) (lf 3227941)) (node (node (lf 128104447402149) (lf 9371873831031705026614) (lf 128104447402149) (lf 128104447402149)) (node (lf 1495245659191222340) (lf 945864782794866758) (lf 1495245659191222340) (lf 1495245659191222340)) (lf 1639378441600868428) (lf 3162479))) (node (node (node (lf 110512261177481) (lf 9371765723749927010320) (lf 110512261177481) (lf 110512261177481)) (node (lf 12685058213) (lf 91270270795814) (lf 12685058213) (lf 12685058213)) (node (lf 14832804051) (lf 945866982354993172) (lf 14832804051) (lf 14832804051)) (lf 16711868599)) (node (node (lf 99516339626131) (lf 8855148809891132719132) (lf 99516339626131) (lf 99516339626131)) (node (lf 8523341883) (lf 1157552658723962918) (lf 8523341883) (lf 8523341883)) (node (lf 8389369941) (lf 127556503011396) (lf 8389369941) (lf 8389369941)) (lf 2105473)) (node (node (lf 1318945) (lf 9371846801737359360040) (lf 1318945) (lf 1318945)) (node (lf 118211393167559) (lf 7231862342004387381256) (lf 118211393167559) (lf 118211393167559)) (node (lf 1876165) (lf 1071972173591986258) (lf 1876165) (lf 1876165)) (lf 3506487)) (node (node (lf 8560118009301034107016) (lf 9372062984415078187066) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8707854109071898083468) (lf 111060741898262) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 8855504637150434525356) (lf 3187075)))) (node (node (node (node (lf 1597575) (lf 1135014319756378152) (lf 1597575) (lf 1597575)) (node (lf 4228243495) (lf 9298239996915272777818) (lf 4228243495) (lf 4228243495)) (node (lf 8781587041621250719886) (lf 1125990076326559780) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 140203773485231)) (node (node (lf 918828892453732493) (lf 7379400274593406222360) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1499303) (lf 1157516373765963798) (lf 1499303) (lf 1499303)) (node (lf 122609976631495) (lf 8560027923010472411158) (lf 122609976631495) (lf 122609976631495)) (lf 16712016057)) (node (node (lf 1252047977422454807) (lf 9372080982320913285148) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 96718788214909369626001440) (lf 141301338685522) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6375989279) (lf 137454523727976) (lf 6375989279) (lf 6375989279)) (lf 3293449)) (node (node (lf 1026919682631073957) (lf 8855419034664868462636) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 128106595147973) (lf 1163404) (lf 128106595147973) (lf 128106595147973)) (lf 1621357445551554600) (lf 3457353))) (node (node (node (lf 11208302727) (lf 981897981551394894) (lf 11208302727) (lf 11208302727)) (node (lf 3288702993) (lf 10805641224) (lf 3288702993) (lf 3288702993)) (node (lf 14027432137) (lf 1126029658745159788) (lf 14027432137) (lf 14027432137)) (lf 111225898279994892218925104)) (node (node (lf 1225005489071464456) (lf 7379508360984463310872) (lf 1225005489071464456) (lf 1225005489071464456)) (node (lf 12416524441) (lf 1654945) (lf 12416524441) (lf 12416524441)) (node (lf 8120901705) (lf 945866982489210902) (lf 8120901705) (lf 8120901705)) (lf 139105067032763)) (node (node (lf 1253401) (lf 8043618172535514284062) (lf 1253401) (lf 1253401)) (node (lf 9445588753034933305504) (lf 945832896689225736) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1827037) (lf 9224263839749136498724) (lf 1827037) (lf 1827037)) (lf 3375389)) (node (node (lf 1035927981128999046) (lf 8855419035764380090414) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 8560262142083443753096) (lf 1654924) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16040960235) (lf 3440993))) (node (node (node (lf 84122371432583) (lf 7822122127965194256400) (lf 84122371432583) (lf 84122371432583)) (node (lf 12282405011) (lf 141300398653508) (lf 12282405011) (lf 12282405011)) (node (lf 981902380672499858) (lf 137448886583316) (lf 981902380672499858) (lf 981902380672499858)) (lf 15369674933)) (node (node (lf 14161207443) (lf 7896161310237346398232) (lf 14161207443) (lf 14161207443)) (node (lf 8389107741) (lf 1157552658589745188) (lf 8389107741) (lf 8389107741)) (node (lf 138003542139083) (lf 130852890460196) (lf 138003542139083) (lf 138003542139083)) (lf 16980599005)) (node (node (lf 990895282853224588) (lf 9371720700947792756776) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 8412670172896167502018) (lf 7748308125674411048968) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925349) (lf 1044946177378549828) (lf 1925349) (lf 1925349)) (lf 3162407)) (node (node (lf 128104447402121) (lf 9372062982216054931510) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912724082829) (lf 1044950571666964562) (lf 114912724082829) (lf 114912724082829)) (lf 132507057873101) (lf 3408241))) (node (node (node (lf 7379454313395251101828) (lf 9371783738148436525072) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1482901) (lf 108862456840262) (lf 1482901) (lf 1482901)) (node (lf 14564368581) (lf 8707809040083765051412) (lf 14564368581) (lf 14564368581)) (lf 15503909047)) (node (node (lf 117108525703317) (lf 7379454319987958022172) (lf 117108525703317) (lf 117108525703317)) (node (lf 8523341871) (lf 1157533969039278148) (lf 8523341871) (lf 8523341871)) (node (lf 8389369885) (lf 13557612614) (lf 8389369885) (lf 8389369885)) (lf 1056881)) (node (node (lf 270353) (lf 9372062974519473537064) (lf 270353) (lf 270353)) (node (lf 118210990497927) (lf 8781388844198808289288) (lf 118210990497927) (lf 118210990497927)) (node (lf 1908967) (lf 8781713144053909782610) (lf 1908967) (lf 1908967)) (lf 3408193)) (node (node (lf 7315234853) (lf 9298122893429356281928) (lf 7315234853) (lf 7315234853)) (node (lf 114912858300615) (lf 11141234726) (lf 114912858300615) (lf 114912858300615)) (lf 1957999) (lf 3441021)))) (node (node (node (node (lf 10000343173) (lf 963877534855512118) (lf 10000343173) (lf 10000343173)) (node (lf 131403519221903) (lf 9372081028500401651824) (lf 131403519221903) (lf 131403519221903)) (node (lf 5436465225) (lf 945863683417456708) (lf 5436465225) (lf 5436465225)) (lf 140203773255855)) (node (node (lf 96216999387271) (lf 7379409281792660979736) (lf 96216999387271) (lf 96216999387271)) (node (lf 3825655833) (lf 1157552657650221078) (lf 3825655833) (lf 3825655833)) (node (lf 118211661586583) (lf 909818394260586518) (lf 118211661586583) (lf 118211661586583)) (lf 69827377979451)) (node (node (lf 118207768879251) (lf 8043555122140730982430) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564833) (lf 141303217733742) (lf 1564833) (lf 1564833)) (node (lf 17114587355) (lf 7305658340891777351716) (lf 17114587355) (lf 17114587355)) (lf 3440913)) (node (node (lf 1368103) (lf 7379535394676855488558) (lf 1368103) (lf 1368103)) (node (lf 119310502125705) (lf 137448484077690) (lf 119310502125705) (lf 119310502125705)) (lf 132506789388489) (lf 3162451))) (node (node (node (lf 13355835527) (lf 1144046259834699888) (lf 13355835527) (lf 13355835527)) (node (lf 7583703057) (lf 1157533965012746248) (lf 7583703057) (lf 7583703057)) (node (lf 14027399313) (lf 7305586274501646270484) (lf 14027399313) (lf 14027399313)) (lf 132507057856689)) (node (node (lf 10035389090458612408328) (lf 7896026202248525037592) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 8254890043) (lf 15570575464) (lf 8254890043) (lf 8254890043)) (node (lf 16711885015) (lf 1126010967584358422) (lf 16711885015) (lf 16711885015)) (lf 1144052860663447770)) (node (node (lf 84628054252200188107194376) (lf 7896107270340352737310) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1728707) (lf 111060204978184) (lf 1728707) (lf 1728707)) (node (lf 1826977) (lf 8781596025174830497828) (lf 1826977) (lf 1826977)) (lf 3490077)) (node (node (lf 57727112241189) (lf 9372026949020989390894) (lf 57727112241189) (lf 57727112241189)) (node (lf 129207314800843) (lf 15973056622) (lf 129207314800843) (lf 129207314800843)) (lf 16040943819) (lf 3211625))) (node (node (node (lf 110511187370119) (lf 9150287701274697891856) (lf 110511187370119) (lf 110511187370119)) (node (lf 12483723410) (lf 141302814572648) (lf 12483723410) (lf 12483723410)) (node (lf 51132995625029) (lf 8707601874500905631764) (lf 51132995625029) (lf 51132995625029)) (lf 136354744402100)) (node (node (lf 46731190542357) (lf 9372080980121890029592) (lf 46731190542357) (lf 46731190542357)) (node (lf 16980091067) (lf 1157562554194542628) (lf 16980091067) (lf 16980091067)) (node (lf 138003407855819) (lf 13557350438) (lf 138003407855819) (lf 138003407855819)) (lf 9445872513899808129212)) (node (node (lf 1288063580436160534) (lf 8855220874082240544808) (lf 1288063580436160534) (lf 1288063580436160534)) (node (lf 8412670172895966150788) (lf 108860778528776) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 128658297356482) (lf 9224434994127162933316) (lf 128658297356482) (lf 128658297356482)) (lf 3309863)) (node (node (lf 128104447385737) (lf 8855355991966666555450) (lf 128104447385737) (lf 128104447385737)) (node (lf 130306960629963) (lf 1126029658610942060) (lf 130306960629963) (lf 130306960629963)) (lf 130307900154029) (lf 3252619))) (node (node (node (lf 86321394720901) (lf 9298059812248247402512) (lf 86321394720901) (lf 86321394720901)) (node (lf 12148056213) (lf 115459526606930) (lf 12148056213) (lf 12148056213)) (node (lf 14295802005) (lf 90170020102166) (lf 14295802005) (lf 14295802005)) (lf 136354878636214)) (node (node (lf 117110136283269) (lf 7896026204447548293148) (lf 117110136283269) (lf 117110136283269)) (node (lf 12819325087) (lf 1157554859760517188) (lf 12819325087) (lf 12819325087)) (node (lf 14832853149) (lf 130855172161606) (lf 14832853149) (lf 14832853149)) (lf 2105585)) (node (node (lf 1319057) (lf 9371729710346070769708) (lf 1319057) (lf 1319057)) (node (lf 7896134315035445444742) (lf 8560036922513145774088) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 16040911047) (lf 3178821)) (node (node (lf 103915460010125) (lf 9298140910026889052236) (lf 103915460010125) (lf 103915460010125)) (node (lf 131405666967695) (lf 14094024786) (lf 131405666967695) (lf 131405666967695)) (lf 69826438094895) (lf 3383707)))) (node (node (node (node (lf 11074117765) (lf 927851487487967304) (lf 11074117765) (lf 11074117765)) (node (lf 1071961176731410598) (lf 141303082745889) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 5436448785) (lf 127556905975912) (lf 5436448785) (lf 5436448785)) (lf 9372026984762365821102)) (node (node (lf 113810124955783) (lf 9297870665461944008728) (lf 113810124955783) (lf 113810124955783)) (node (lf 8120639529) (lf 11007172644) (lf 8120639529) (lf 8120639529)) (node (lf 14430036119) (lf 7748515298953851863062) (lf 14430036119) (lf 14430036119)) (lf 8523833435)) (node (node (lf 118209782210711) (lf 8855220868584682405918) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548449) (lf 1157555960211685458) (lf 1548449) (lf 1548449)) (node (lf 14967038111) (lf 909834887874773028) (lf 14967038111) (lf 14967038111)) (lf 3277077)) (node (node (lf 161631833538599) (lf 9150422825756193669166) (lf 161631833538599) (lf 161631833538599)) (node (lf 128106595131529) (lf 1125981280099319828) (lf 128106595131529) (lf 128106595131529)) (lf 132506789159081) (lf 3391829))) (node (node (node (lf 1122313) (lf 6715299469142098378768) (lf 1122313) (lf 1122313)) (node (lf 16174686383) (lf 10805690508) (lf 16174686383) (lf 16174686383)) (node (lf 5839167571) (lf 91269397528596) (lf 5839167571) (lf 5839167571)) (lf 1007699)) (node (node (lf 114908697059465) (lf 8043618169236979400728) (lf 114908697059465) (lf 114908697059465)) (node (lf 16845889723) (lf 15973228654) (lf 16845889723) (lf 16845889723)) (node (lf 14564368537) (lf 8707908120375079010326) (lf 14564368537) (lf 14564368537)) (lf 1144052309766652090)) (node (node (lf 7969822190145161576584) (lf 8855419026968287068190) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 178125984563269) (lf 81372987424776) (lf 178125984563269) (lf 178125984563269)) (node (lf 1810593) (lf 8560172046994641551398) (lf 1810593) (lf 1810593)) (lf 3490079)) (node (node (lf 89464347826477860678565896) (lf 9372080995515052818484) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1053962173263995074) (lf 1125990076192342052) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 68727060930637) (lf 3195245))) (node (node (node (lf 92919001325701) (lf 8043555114444149587984) (lf 92919001325701) (lf 92919001325701)) (node (lf 11363464596172608667668) (lf 88520753528854) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 12544200349672429617172) (lf 909834886801031188) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 17114800343)) (node (node (lf 1243039680132481045) (lf 7379409283991684235292) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 12684992669) (lf 1157533967026012198) (lf 12684992669) (lf 12684992669)) (node (lf 1126021967399051466) (lf 137450094542886) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 17114816751)) (node (node (lf 855771900802154638) (lf 9371765736944066543656) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1468220762757857351) (lf 129751499767816) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 15638241445) (lf 1071967775277039686) (lf 15638241445) (lf 15638241445)) (lf 3195179)) (node (node (lf 8560118009301034123428) (lf 8855419042361449857082) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 130306960629957) (lf 111060607680532) (lf 130306960629957) (lf 130306960629957)) (lf 130307497500845) (lf 3449251))) (node (node (node (lf 112710479126669) (lf 8855419019271705673744) (lf 112710479126669) (lf 112710479126669)) (node (lf 11437260579666835849238) (lf 141303217242222) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 48934106587159) (lf 13557219350) (lf 48934106587159) (lf 48934106587159)) (lf 1693423836756508728)) (node (node (lf 7822230218758660702340) (lf 8043681221830785957916) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 17114325175) (lf 1157562556342026308) (lf 17114325175) (lf 17114325175)) (node (lf 16980353229) (lf 15839346796) (lf 16980353229) (lf 16980353229)) (lf 3449251)) (node (node (lf 160531650773029) (lf 8855274919476792344620) (lf 160531650773029) (lf 160531650773029)) (node (lf 1646665) (lf 8560172030501967134728) (lf 1646665) (lf 1646665)) (lf 15503777959) (lf 3293509)) (node (node (lf 846773498580074636) (lf 9372026966613175435342) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 131406606491851) (lf 16778379386) (lf 131406606491851) (lf 131406606491851)) (lf 1648386740299874350) (lf 981891930814890000))))) (node (node (node (node (node (lf 1204357) (lf 981891931754414110) (lf 1204357) (lf 1204357)) (node (lf 8707709976289488437388) (lf 9372081013107238862932) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 131406606491791) (lf 945846091231412260) (lf 131406606491791) (lf 131406606491791)) (lf 140203907735727)) (node (node (lf 774704907479523460) (lf 5829873772398985314328) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12819292311) (lf 1157554856539291668) (lf 12819292311) (lf 12819292311)) (node (lf 14564384979) (lf 137449020801046) (lf 14564384979) (lf 14564384979)) (lf 2040025)) (node (node (lf 47830836387863) (lf 9371909845535072895004) (lf 47830836387863) (lf 47830836387863)) (node (lf 516145) (lf 1157554859894734918) (lf 516145) (lf 516145)) (node (lf 6376087583) (lf 130855977467986) (lf 6376087583) (lf 6376087583)) (lf 3178761)) (node (node (lf 125906229469349) (lf 9371873825534146887724) (lf 125906229469349) (lf 125906229469349)) (node (lf 99135754527527676485861384) (lf 1044946173352017928) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 66527500509225) (lf 3260743))) (node (node (node (lf 7231862348606289805445) (lf 1135017070347386952) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1450033) (lf 1157506477221642248) (lf 1450033) (lf 1450033)) (node (lf 14027448521) (lf 1071972169565454418) (lf 14027448521) (lf 14027448521)) (lf 111225898279995991999184944)) (node (node (lf 927837191354318991) (lf 7895963151853741735960) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12416622761) (lf 13154656324) (lf 12416622761) (lf 12416622761)) (node (lf 5973385289) (lf 8707754997987748134934) (lf 5973385289) (lf 5973385289)) (lf 140204713140411)) (node (node (lf 7896026202252887867526) (lf 9297978755151535980574) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1450145) (lf 1157562559026380908) (lf 1450145) (lf 1450145)) (node (lf 761937) (lf 909835987386417188) (lf 761937) (lf 761937)) (lf 3408153)) (node (node (lf 100617059360903) (lf 9150485876150976970798) (lf 100617059360903) (lf 100617059360903)) (node (lf 8560226109437932765320) (lf 11141218342) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 9150634525732254580904) (lf 3318163))) (node (node (node (lf 1188972293469110281) (lf 6346382602065745772560) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 16174686377) (lf 1147009) (lf 16174686377) (lf 16174686377)) (node (lf 981902380739748034) (lf 127553281785876) (lf 981902380739748034) (lf 981902380739748034)) (lf 16980418773)) (node (node (lf 1220755) (lf 9371846792941266337816) (lf 1220755) (lf 1220755)) (node (lf 8389107765) (lf 111061681578020) (lf 8389107765) (lf 8389107765)) (node (lf 1558312547588472923) (lf 115459727441956) (lf 1558312547588472923) (lf 1558312547588472923)) (lf 114852675792889672121417788)) (node (node (lf 10478164998020239958036) (lf 9372080983420424912926) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 117111478853765) (lf 82472499068936) (lf 117111478853765) (lf 117111478853765)) (node (lf 1712289) (lf 7748524331441874059332) (lf 1712289) (lf 1712289)) (lf 3260709)) (node (node (lf 128104984289447) (lf 9371900852629469298742) (lf 128104984289447) (lf 128104984289447)) (node (lf 12249124504285802504260) (lf 1126008767890014278) (lf 12249124504285802504260) (lf 12249124504285802504260)) (lf 1639378441600868396) (lf 3211631))) (node (node (node (lf 110512261243017) (lf 7379535378184181071888) (lf 110512261243017) (lf 110512261243017)) (node (lf 1548469) (lf 141298385403942) (lf 1548469) (lf 1548469)) (node (lf 14295916741) (lf 1044946174157324308) (lf 14295916741) (lf 14295916741)) (lf 17114652887)) (node (node (lf 117108525670547) (lf 9150296715071022415900) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228309023) (lf 1157554857747251238) (lf 4228309023) (lf 4228309023)) (node (lf 6241820701) (lf 129755526299716) (lf 6241820701) (lf 6241820701)) (lf 1056895)) (node (node (lf 270367) (lf 9371864816135868874792) (lf 270367) (lf 270367)) (node (lf 127007486189767) (lf 7305649318299359805448) (lf 127007486189767) (lf 127007486189767)) (node (lf 1876133) (lf 1126027463748436072) (lf 1876133) (lf 1876133)) (lf 3359035)) (node (node (lf 385069) (lf 9371864833728054919240) (lf 385069) (lf 385069)) (node (lf 1695823) (lf 945838394650017814) (lf 1695823) (lf 1695823)) (lf 9298240007368015970476) (lf 3219847)))) (node (node (node (node (lf 1597587) (lf 900827139535339566) (lf 1597587) (lf 1597587)) (node (lf 7449468967) (lf 9372026973210245202010) (lf 7449468967) (lf 7449468967)) (node (lf 8781650092566125297806) (lf 882796795959738406) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 140203773452495)) (node (node (lf 918828892453707908) (lf 7895909108658213191704) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1499287) (lf 882794047717539862) (lf 1499287) (lf 1499287)) (node (lf 14967038163) (lf 8707601875600417259542) (lf 14967038163) (lf 14967038163)) (lf 2056315)) (node (node (lf 1252047979033067543) (lf 6715371534432717832222) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 1564861) (lf 127556906131560) (lf 1564861) (lf 1564861)) (node (lf 8523603999) (lf 137454792163436) (lf 8523603999) (lf 8523603999)) (lf 3326217)) (node (node (lf 1026915284316102788) (lf 9298140892434703007788) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 110514274869385) (lf 90169484083236) (lf 110514274869385) (lf 110514274869385)) (lf 1621361843598065704) (lf 3490121))) (node (node (node (lf 13355786375) (lf 1135020368882270286) (lf 13355786375) (lf 13355786375)) (node (lf 7583703085) (lf 882794046778015752) (lf 7583703085) (lf 7583703085)) (node (lf 16174948557) (lf 1126030758256787566) (lf 16174948557) (lf 16174948557)) (lf 132507192107241)) (node (node (lf 1225023081257508872) (lf 7379517368183718068248) (lf 1225023081257508872) (lf 1225023081257508872)) (node (lf 16711622825) (lf 2105546) (lf 16711622825) (lf 16711622825)) (node (lf 8120901657) (lf 1044946174291542038) (lf 8120901657) (lf 8120901657)) (lf 140204578791643)) (node (node (lf 13745439023113) (lf 8855274911780210950174) (lf 13745439023113) (lf 13745439023113)) (node (lf 1614019) (lf 1125976881784373256) (lf 1614019) (lf 1614019)) (node (lf 1827033) (lf 945866983428735012) (lf 1827033) (lf 1827033)) (lf 3391773)) (node (node (lf 1035927981531652230) (lf 9298140893534214635566) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 120410416455883) (lf 14094008402) (lf 120410416455883) (lf 120410416455883)) (lf 16846266603) (lf 3473761))) (node (node (node (lf 92918464454791) (lf 7895909104260166680592) (lf 92918464454791) (lf 92918464454791)) (node (lf 12550840467) (lf 108862456823878) (lf 12550840467) (lf 12550840467)) (node (lf 1744981) (lf 6125057704176870785044) (lf 1744981) (lf 1744981)) (lf 138555109966036)) (node (node (lf 1728659) (lf 9298122867041077215256) (lf 1728659) (lf 1728659)) (node (lf 12685107381) (lf 1157554857613033508) (lf 12685107381) (lf 12685107381)) (node (lf 122610245066955) (lf 137449960325156) (lf 122610245066955) (lf 122610245066955)) (lf 16980598973)) (node (node (lf 8117414157133615890572) (lf 6862972514117985091624) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 7822338331541218279556) (lf 90169080578056) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876163) (lf 1126010970671366212) (lf 1876163) (lf 1876163)) (lf 3211559)) (node (node (lf 128104984289445) (lf 9372080996614564446262) (lf 128104984289445) (lf 128104984289445)) (node (lf 121509793849541) (lf 1062964970176479314) (lf 121509793849541) (lf 121509793849541)) (lf 132507057873069) (lf 3441009))) (node (node (node (lf 7379454317793297612932) (lf 7822320286348798918672) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12416622757) (lf 141300532887622) (lf 12416622757) (lf 12416622757)) (node (lf 119311307415701) (lf 8781596016378737475604) (lf 119311307415701) (lf 119311307415701)) (lf 139654621610198)) (node (node (lf 99516071190661) (lf 7822176177757792567324) (lf 99516071190661) (lf 99516071190661)) (node (lf 8523341855) (lf 141300801765444) (lf 8523341855) (lf 8523341855)) (node (lf 14832853205) (lf 115462009143366) (lf 14832853205) (lf 14832853205)) (lf 2105599)) (node (node (lf 1319071) (lf 9372080988917983051816) (lf 1319071) (lf 1319071)) (node (lf 127007083520135) (lf 9224110701968642834440) (lf 127007083520135) (lf 127007083520135)) (node (lf 15638257863) (lf 9224435013918372233320) (lf 15638257863) (lf 15638257863)) (lf 3440961)) (node (node (lf 97318390243469) (lf 9372026963314640552008) (lf 97318390243469) (lf 97318390243469)) (node (lf 131405666967755) (lf 13154500676) (lf 131405666967755) (lf 131405666967755)) (lf 69826572574799) (lf 3473789)))) (node (node (node (node (lf 11074084997) (lf 1144021519950659638) (lf 11074084997) (lf 11074084997)) (node (lf 105015105872015) (lf 9372081032898448162936) (lf 105015105872015) (lf 105015105872015)) (node (lf 7583965263) (lf 1071964472984059972) (lf 7583965263) (lf 7583965263)) (lf 9372026984762366017742)) (node (node (lf 113809185431687) (lf 7600770210677578252312) (lf 113809185431687) (lf 113809185431687)) (node (lf 3825639449) (lf 1157554856673509398) (lf 3825639449) (lf 3825639449)) (node (lf 14430134423) (lf 7748380190965030502422) (lf 14430134423) (lf 14430134423)) (lf 8389615707)) (node (node (lf 100615582834823) (lf 9297933719155262193694) (lf 100615582834823) (lf 100615582834823)) (node (lf 2105535) (lf 141304023040122) (lf 2105535) (lf 2105535)) (node (lf 14967070879) (lf 8560036937906308562980) (lf 14967070879) (lf 14967070879)) (lf 3457297)) (node (node (lf 30239724216359) (lf 7600896323561772761134) (lf 30239724216359) (lf 30239724216359)) (node (lf 128106595147913) (lf 9933258772) (lf 128106595147913) (lf 128106595147913)) (lf 136904835899561) (lf 3195219))) (node (node (node (lf 11208417415) (lf 1144052856904466556) (lf 11208417415) (lf 11208417415)) (node (lf 11879702701) (lf 111061480046600) (lf 11879702701) (lf 11879702701)) (node (lf 16174948497) (lf 909809598033215508) (lf 16174948497) (lf 16174948497)) (lf 9445818464107209818288)) (node (node (lf 79724190736521) (lf 9297978751853001097240) (lf 79724190736521) (lf 79724190736521)) (node (lf 8254906427) (lf 17248878696) (lf 8254906427) (lf 8254906427)) (node (lf 14564384921) (lf 8560235088593331830806) (lf 14564384921) (lf 14564384921)) (lf 1144052860663447738)) (node (node (lf 6789122479188201341064) (lf 8043708244528061857822) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1613893) (lf 945833996200853512) (lf 1613893) (lf 1613893)) (node (lf 1810649) (lf 9224416962136467374116) (lf 1810649) (lf 1810649)) (lf 3522845)) (node (node (lf 57727112241161) (lf 9372080992216517935150) (lf 57727112241161) (lf 57727112241161)) (node (lf 8634058124478226456770) (lf 16778363002) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 16846250187) (lf 3309929))) (node (node (node (lf 110512261111943) (lf 9297861653864642740240) (lf 110512261111943) (lf 110512261111943)) (node (lf 12483739794) (lf 141303083008108) (lf 12483739794) (lf 12483739794)) (node (lf 51132995624981) (lf 8781388850795878055956) (lf 51132995624981) (lf 51132995624981)) (lf 138553767657652)) (node (node (lf 46732801155093) (lf 6641539521041959993372) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685058221) (lf 882796797234806822) (lf 12685058221) (lf 12685058221)) (node (lf 9224371956933029675210) (lf 115459861659686) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2089087)) (node (node (lf 1288081174635479071) (lf 9150368779262130241576) (lf 1288081174635479071) (lf 1288081174635479071)) (node (lf 1630279) (lf 13557104648) (lf 1630279) (lf 1630279)) (node (lf 15906709733) (lf 9224444001326417690692) (lf 15906709733) (lf 15906709733)) (lf 3326247)) (node (node (lf 128104984289417) (lf 8855364999165921312826) (lf 128104984289417) (lf 128104984289417)) (node (lf 121509793849485) (lf 1126030758122569838) (lf 121509793849485) (lf 121509793849485)) (lf 139104396091597) (lf 3375481))) (node (node (node (lf 95117487743109) (lf 9371864802941729341456) (lf 95117487743109) (lf 95117487743109)) (node (lf 1499191) (lf 141301338194002) (lf 1499191) (lf 1499191)) (node (lf 8117540287063797563540) (lf 91269531746326) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 139653413519542)) (node (node (lf 6641530511650192507012) (lf 9297978754052024352796) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 17114325179) (lf 1157555959272161348) (lf 17114325179) (lf 17114325179)) (node (lf 14832804045) (lf 137452242026566) (lf 14832804045) (lf 14832804045)) (lf 3318163)) (node (node (lf 1351717) (lf 9297978762848117375020) (lf 1351717) (lf 1351717)) (node (lf 8486430125394151096454) (lf 8781397851398063046664) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16040911015) (lf 3195205)) (node (node (lf 130304812884133) (lf 9372026965513663807564) (lf 130304812884133) (lf 130304812884133)) (node (lf 122609439695047) (lf 15570419816) (lf 122609439695047) (lf 122609439695047)) (lf 1648386740367253582) (lf 3539327)))) (node (node (node (node (lf 13221601413) (lf 954873085252239432) (lf 13221601413) (lf 13221601413)) (node (lf 1071953480082833550) (lf 88520082391048) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 7583965257) (lf 129755929231468) (lf 7583965257) (lf 7583965257)) (lf 9372026984762097385646)) (node (node (lf 113811198697607) (lf 9371657641756916432920) (lf 113811198697607) (lf 113811198697607)) (node (lf 8120639513) (lf 17248321572) (lf 8120639513) (lf 8120639513)) (node (lf 8191327264458147414166) (lf 9224254824853300346902) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 8523833403)) (node (node (lf 118209782145159) (lf 8855247890182446678046) (lf 118209782145159) (lf 118209782145159)) (node (lf 2105533) (lf 1157554862176436328) (lf 2105533) (lf 2105533)) (node (lf 17114587343) (lf 7748515306650433257508) (lf 17114587343) (lf 17114587343)) (lf 3293461)) (node (node (lf 100617059377319) (lf 9297996778346138517550) (lf 100617059377319) (lf 100617059377319)) (node (lf 128107132035209) (lf 10067476502) (lf 128107132035209) (lf 128107132035209)) (lf 136904835670185) (lf 3490133))) (node (node (node (lf 22541666230281) (lf 7379382255796850196496) (lf 22541666230281) (lf 22541666230281)) (node (lf 11879686313) (lf 88520619294740) (lf 11879686313) (lf 11879686313)) (node (lf 1522266157846528083) (lf 107762072190996) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 16980582613)) (node (node (lf 114910844559497) (lf 8855274908481676066840) (lf 114910844559497) (lf 114910844559497)) (node (lf 137451705696443) (lf 17248927854) (lf 137451705696443) (lf 137451705696443)) (node (lf 16711885001) (lf 91270471270436) (lf 16711885001) (lf 16711885001)) (lf 2072701)) (node (node (lf 7969822190145161560200) (lf 9298140884738121613342) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 178126521434181) (lf 6051198663690790535176) (lf 178126521434181) (lf 178126521434181)) (node (lf 1777873) (lf 8707745999584586399782) (lf 1777873) (lf 1777873)) (lf 3522847)) (node (node (lf 97318121824421) (lf 7896107283534492270646) (lf 97318121824421) (lf 97318121824421)) (node (lf 1053962173398212802) (lf 882796795825520678) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 68727060930605) (lf 3244397))) (node (node (node (lf 110511187370117) (lf 9297933711458680799248) (lf 110511187370117) (lf 110511187370117)) (node (lf 12416622757) (lf 141297311662102) (lf 12416622757) (lf 12416622757)) (node (lf 119311307530437) (lf 909835986312675348) (lf 119311307530437) (lf 119311307530437)) (lf 17114800311)) (node (node (lf 1243039680132513813) (lf 7822131141761518780444) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 16980091053) (lf 111061815795750) (lf 16980091053) (lf 16980091053)) (node (lf 6241869909) (lf 108864805060676) (lf 6241869909) (lf 6241869909)) (lf 17114816735)) (node (node (lf 999903581619609750) (lf 8043618178033072422952) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 179225630408775) (lf 130851011411976) (lf 179225630408775) (lf 179225630408775)) (node (lf 1941733) (lf 1126010970805583942) (lf 1941733) (lf 1941733)) (lf 3244331)) (node (node (lf 8560081976655523119240) (lf 9298140900131284402234) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 130305886822541) (lf 1044916486940721172) (lf 130305886822541) (lf 130305886822541)) (lf 139104127393965) (lf 3473785))) (node (node (node (lf 112711552868493) (lf 9298140877041540218896) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416639143) (lf 10805739540) (lf 12416639143) (lf 12416639143)) (node (lf 52232641470535) (lf 115458787917846) (lf 52232641470535) (lf 52232641470535)) (lf 1693423836756377656)) (node (node (lf 7822230220957683957892) (lf 9371864809538799108124) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819226783) (lf 111063963279430) (lf 12819226783) (lf 12819226783)) (node (lf 14832738461) (lf 15973564526) (lf 14832738461) (lf 14832738461)) (lf 3482023)) (node (node (lf 160532187643941) (lf 8855337969871575646252) (lf 160532187643941) (lf 160532187643941)) (node (lf 57729259987013) (lf 9224254817156718952456) (lf 57729259987013) (lf 57729259987013)) (lf 1908841) (lf 3342661)) (node (node (lf 1062952877965025444) (lf 9372081009808703979598) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 122609439694991) (lf 747687707626749988) (lf 122609439694991) (lf 122609439694991)) (lf 140203907735787) (lf 900827138058944536))))) (node (node (node (node (node (lf 1597573) (lf 1080971123556745246) (lf 1597573) (lf 1597573)) (node (lf 1433647) (lf 9372026971011221946454) (lf 1433647) (lf 1433647)) (node (lf 8781650092566125297862) (lf 1044925283033743396) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 132507191861423)) (node (node (lf 918820095555379332) (lf 6198808653873847435288) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1564855) (lf 738678859641421846) (lf 1564855) (lf 1564855)) (node (lf 14564384967) (lf 909817294748942358) (lf 14564384967) (lf 14564384967)) (lf 2039993)) (node (node (lf 47832447000599) (lf 9371927859933582409756) (lf 47832447000599) (lf 47832447000599)) (node (lf 499761) (lf 1157555959406379078) (lf 499761) (lf 499761)) (node (lf 6376054863) (lf 137453047332946) (lf 6376054863) (lf 6376054863)) (lf 3211529)) (node (node (lf 99517413499013) (lf 7896161321232462676012) (lf 99517413499013) (lf 99517413499013)) (node (lf 114912455614661) (lf 1126010966644834312) (lf 114912455614661) (lf 114912455614661)) (lf 1621361844068098120) (lf 3293511))) (node (node (node (lf 9597689991) (lf 1144026468625399884) (lf 9597689991) (lf 9597689991)) (node (lf 3288719377) (lf 725162012505718792) (lf 3288719377) (lf 3288719377)) (node (lf 16174948559) (lf 1062977064938602600) (lf 16174948559) (lf 16174948559)) (lf 111225898279995991998988336)) (node (node (lf 927837191354310790) (lf 7379472332187444281368) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 12416622745) (lf 13154394180) (lf 12416622745) (lf 12416622745)) (node (lf 8120901717) (lf 8781541974282720559126) (lf 8120901717) (lf 8120901717)) (lf 139105067163867)) (node (node (lf 7896026205551489900678) (lf 9371765731446508404766) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 2105521) (lf 1157562559160598638) (lf 2105521) (lf 2105521)) (node (lf 729169) (lf 7748524313849688014884) (lf 729169) (lf 729169)) (lf 3424537)) (node (node (lf 1035927981531660455) (lf 9371846805035894243374) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 8560262138234951729288) (lf 13154484292) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 9150666052579047833768) (lf 3375457))) (node (node (node (lf 1188989886728896521) (lf 6715317483540607893520) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 16174686353) (lf 2105484) (lf 16174686353) (lf 16174686353)) (node (lf 963886882651390098) (lf 129752305074196) (lf 963886882651390098) (lf 963886882651390098)) (lf 16980418741)) (node (node (lf 14161191059) (lf 9371864807339775852568) (lf 14161191059) (lf 14161191059)) (node (lf 4094009373) (lf 141300801503268) (lf 4094009373) (lf 4094009373)) (node (lf 121510733439179) (lf 127554355527716) (lf 121510733439179) (lf 121510733439179)) (lf 14020102025498287898684)) (node (node (lf 103914386137229) (lf 6420241649148895789096) (lf 103914386137229) (lf 103914386137229)) (node (lf 125908377247941) (lf 7305586267904576503816) (lf 125908377247941) (lf 125908377247941)) (node (lf 9445732885817342951584) (lf 9224263857341322543172) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3309861)) (node (node (lf 101716168335497) (lf 9371909859828724056118) (lf 101716168335497) (lf 101716168335497)) (node (lf 114912724082885) (lf 115462278053970) (lf 114912724082885) (lf 114912724082885)) (lf 1639371844329504812) (lf 3244399))) (node (node (node (lf 6198790635083801870468) (lf 8043618164838932889616) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12148056213) (lf 107762945212484) (lf 12148056213) (lf 12148056213)) (node (lf 117112149942421) (lf 1062960572666839060) (lf 117112149942421) (lf 117112149942421)) (lf 17114652855)) (node (node (lf 117110136283283) (lf 9297870667660967264284) (lf 117110136283283) (lf 117110136283283)) (node (lf 8523341879) (lf 1157562554328760358) (lf 8523341879) (lf 8523341879)) (node (lf 8389369933) (lf 130855037943876) (lf 8389369933) (lf 8389369933)) (lf 1056893)) (node (node (lf 270365) (lf 7896161319033439420456) (lf 270365) (lf 270365)) (node (lf 113812943986823) (lf 909817293809418248) (lf 113812943986823) (lf 113812943986823)) (node (lf 15369543845) (lf 1126029662771691628) (lf 15369543845) (lf 15369543845)) (lf 3350935)) (node (node (lf 163831125229612) (lf 8855365006862502707272) (lf 163831125229612) (lf 163831125229612)) (node (lf 61028331806791) (lf 1044917586452348950) (lf 61028331806791) (lf 61028331806791)) (lf 9298226494919463764140) (lf 3391869)))) (node (node (node (node (lf 106662426886276) (lf 963877534318641198) (lf 106662426886276) (lf 106662426886276)) (node (lf 97318524477583) (lf 9372081016405773746266) (lf 97318524477583) (lf 97318524477583)) (node (lf 8781650092566125265038) (lf 945847190743040038) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 140203773452463)) (node (node (lf 7527046286980976582788) (lf 6198817661073102192664) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 12819292327) (lf 1157533965952270358) (lf 12819292327) (lf 12819292327)) (node (lf 122609976631447) (lf 8781388851895389683734) (lf 122609976631447) (lf 122609976631447)) (lf 8523849851)) (node (node (lf 1252047979033116695) (lf 7895963155152276619294) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 1564857) (lf 141302815080552) (lf 1564857) (lf 1564857)) (node (lf 14967070935) (lf 137454926381166) (lf 14967070935) (lf 14967070935)) (lf 3375377)) (node (node (lf 1026919682362613892) (lf 9372026947921477763116) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 128107132035271) (lf 115458251522130) (lf 128107132035271) (lf 128107132035271)) (lf 136905372803303) (lf 3391821))) (node (node (node (lf 10134610055) (lf 1144034165206794330) (lf 10134610055) (lf 10134610055)) (node (lf 3288670225) (lf 1157532865501102088) (lf 3288670225) (lf 3288670225)) (node (lf 14027432081) (lf 82473304375316) (lf 14027432081) (lf 14027432081)) (lf 132507191877809)) (node (node (lf 1225023082331373585) (lf 7600878297068635340824) (lf 1225023082331373585) (lf 1225023082331373585)) (node (lf 16711622809) (lf 14094180434) (lf 16711622809) (lf 16711622809)) (node (lf 14564384981) (lf 1062960572801056790) (lf 14564384981) (lf 14564384981)) (lf 140204578791611)) (node (node (lf 84628054252200188107210772) (lf 9297996769550045495326) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1630403) (lf 9530572808) (lf 1630403) (lf 1630403)) (node (lf 1827025) (lf 1071967772995338276) (lf 1827025) (lf 1827025)) (lf 3440925)) (node (node (lf 1384489) (lf 9371927869829187059758) (lf 1384489) (lf 1384489)) (node (lf 129206509478091) (lf 15570403432) (lf 129206509478091) (lf 129206509478091)) (lf 15906726091) (lf 3514795))) (node (node (node (lf 110510650499207) (lf 8043483056850111528976) (lf 110510650499207) (lf 110510650499207)) (node (lf 12483739828) (lf 17248632972) (lf 12483739828) (lf 12483739828)) (node (lf 48933972369477) (lf 909817294614724628) (lf 48933972369477) (lf 48933972369477)) (lf 138555109966004)) (node (node (lf 1220629) (lf 9371909843336049639448) (lf 1220629) (lf 1220629)) (node (lf 12685107373) (lf 1157555957124677668) (lf 12685107373) (lf 12685107373)) (node (lf 138003676356819) (lf 107763280150566) (lf 138003676356819) (lf 138003676356819)) (lf 16980484317)) (node (node (lf 1302559) (lf 7379481348182792060968) (lf 1302559) (lf 1302559)) (node (lf 8412634141899923931268) (lf 91268592222216) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925351) (lf 8707809066472044118084) (lf 1925351) (lf 1925351)) (lf 3227943)) (node (node (lf 101716168319113) (lf 8043681238323460374586) (lf 101716168319113) (lf 101716168319113)) (node (lf 130305886871749) (lf 1071972169431236690) (lf 130305886871749) (lf 130305886871749)) (lf 139104127639757) (lf 3457393))) (node (node (node (lf 7379454317793767399558) (lf 7896107262643771342864) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 12685058213) (lf 13557309582) (lf 12685058213) (lf 12685058213)) (node (lf 14564368533) (lf 9224434967738883866644) (lf 14564368533) (lf 14564368533)) (lf 139654621610166)) (node (node (lf 117110136316053) (lf 7895990175650529263644) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819325111) (lf 1044942876494856260) (lf 12819325111) (lf 12819325111)) (node (lf 14832853197) (lf 127556637229126) (lf 14832853197) (lf 14832853197)) (lf 2105597)) (node (node (lf 1319069) (lf 7600842279266732589100) (lf 1319069) (lf 1319069)) (node (lf 127008023109831) (lf 7231871349203642138632) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638257831) (lf 9224444023316650246252) (lf 15638257831) (lf 15638257831)) (lf 3473729)) (node (node (lf 130304007577765) (lf 9372081006510169096264) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912858300559) (lf 13288718406) (lf 114912858300559) (lf 114912858300559)) (lf 69826572574767) (lf 3506557)))) (node (node (node (node (lf 13221568645) (lf 981891933633462330) (lf 13221568645) (lf 13221568645)) (node (lf 131403384938639) (lf 141296371245064) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436465169) (lf 945864782929084486) (lf 5436465169) (lf 5436465169)) (lf 9372026984762366017710)) (node (node (lf 96217938927759) (lf 7822131139562495524888) (lf 96217938927759) (lf 96217938927759)) (node (lf 8120639541) (lf 1157555956185153558) (lf 8120639541) (lf 8120639541)) (node (lf 14967038151) (lf 7305793441184017317910) (lf 14967038151) (lf 14967038151)) (lf 8389615675)) (node (node (lf 118207768879239) (lf 6862972508620426952734) (lf 118207768879239) (lf 118207768879239)) (node (lf 1548473) (lf 1157552661676752978) (lf 1548473) (lf 1548473)) (node (lf 14967038159) (lf 8781397866791225835556) (lf 14967038159) (lf 14967038159)) (lf 3490065)) (node (node (lf 161631296618535) (lf 8043618181331607306286) (lf 161631296618535) (lf 161631296618535)) (node (lf 128107132035269) (lf 945837295004172308) (lf 128107132035269) (lf 128107132035269)) (lf 128108474212521) (lf 3277139))) (node (node (node (lf 13355901063) (lf 5756068777307456864272) (lf 13355901063) (lf 13355901063)) (node (lf 11879702697) (lf 1157552656710696968) (lf 11879702697) (lf 11879702697)) (node (lf 1728595) (lf 8781325800401094754324) (lf 1728595) (lf 1728595)) (lf 9445818464106941382832)) (node (node (lf 97316511015053) (lf 9371765728147973521432) (lf 97316511015053) (lf 97316511015053)) (node (lf 1414197357364871227) (lf 15839010924) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 14564368585) (lf 8707809041183276679190) (lf 14564368585) (lf 14564368585)) (lf 1144052860663316666)) (node (node (lf 7969714099905612644488) (lf 8855364983772758523934) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 46734412161093) (lf 1044913188003184648) (lf 46734412161093) (lf 46734412161093)) (node (lf 1810641) (lf 9224434976534976888868) (lf 1810641) (lf 1810641)) (lf 3359007)) (node (node (lf 57728185999397) (lf 9371765743541136310324) (lf 57728185999397) (lf 57728185999397)) (node (lf 981897982156300482) (lf 945846091097194532) (lf 981897982156300482) (lf 981897982156300482)) (lf 1126030764565946570) (lf 3342697))) (node (node (node (lf 92918464454789) (lf 7822176171160722800656) (lf 92918464454789) (lf 92918464454789)) (node (lf 1482805) (lf 88520619311124) (lf 1482805) (lf 1482805)) (node (lf 46734814781461) (lf 9224110708565712601108) (lf 46734814781461) (lf 46734814781461)) (lf 1135043460841767092)) (node (node (lf 46732801187861) (lf 6715326497336932417564) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685058205) (lf 1157532867514368038) (lf 12685058205) (lf 12685058205)) (node (lf 999920078253867210) (lf 127554489745446) (lf 999920078253867210) (lf 999920078253867210)) (lf 14093889002893577273406)) (node (node (lf 10551960982613844549654) (lf 9371756729744811786280) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 47834058006599) (lf 115457848393736) (lf 47834058006599) (lf 47834058006599)) (node (lf 1908965) (lf 945866985710436422) (lf 1908965) (lf 1908965)) (lf 3424553)) (node (node (lf 128105521160329) (lf 9371873833230728282170) (lf 128105521160329) (lf 128105521160329)) (node (lf 130305886871693) (lf 9933275156) (lf 130305886871693) (lf 130305886871693)) (lf 139104396091565) (lf 3408249))) (node (node (node (lf 112709673787525) (lf 8043735258429244735504) (lf 112709673787525) (lf 112709673787525)) (node (lf 31339772698647) (lf 141302814589032) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761367) (lf 107762206408726) (lf 1761367) (lf 1761367)) (lf 2039929)) (node (node (lf 7822122132367603810436) (lf 9371765730346996776988) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12819292335) (lf 1126007667169984545) (lf 12819292335) (lf 12819292335)) (node (lf 16980353237) (lf 14094516306) (lf 16980353237) (lf 16980353237)) (lf 3350935)) (node (node (lf 29140078370853) (lf 9371765739143089799212) (lf 29140078370853) (lf 29140078370853)) (node (lf 8486466154191170060422) (lf 909834885995724808) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1892551) (lf 3227973)) (node (node (lf 130303739076749) (lf 9372062994310682837068) (lf 130303739076749) (lf 130303739076749)) (node (lf 131405532717255) (lf 15838855276) (lf 131405532717255) (lf 131405532717255)) (lf 1648386740367253550) (lf 878285499884830736)))) (node (node (node (node (lf 11074183301) (lf 963880284506996808) (lf 11074183301) (lf 11074183301)) (node (lf 1071961176731410574) (lf 88520216608776) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 5436416017) (lf 137452510625914) (lf 5436416017) (lf 5436416017)) (lf 9372022478413690945710)) (node (node (lf 783713206245908614) (lf 6715371531134182948888) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 12416639157) (lf 11141390374) (lf 12416639157) (lf 12416639157)) (node (lf 1777753) (lf 909835986446893078) (lf 1777753) (lf 1777753)) (lf 69827243499579)) (node (node (lf 6715326495144419672198) (lf 7379517371482252951582) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1515697) (lf 1157555961688080488) (lf 1515697) (lf 1515697)) (node (lf 14966972575) (lf 8560172045895129923620) (lf 14966972575) (lf 14966972575)) (lf 3326229)) (node (node (lf 96218610196615) (lf 9371783754641110941742) (lf 96218610196615) (lf 96218610196615)) (node (lf 128107668906121) (lf 945838394515800086) (lf 128107668906121) (lf 128107668906121)) (lf 9150666052579048063176) (lf 3539285))) (node (node (node (lf 40133852274697) (lf 7895891089861657165840) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879686289) (lf 88520753512470) (lf 11879686289) (lf 11879686289)) (node (lf 120410953392339) (lf 108861583835156) (lf 120410953392339) (lf 120410953392339)) (lf 16980582581)) (node (node (lf 7674638256168252850312) (lf 7896107267041817853976) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4094124085) (lf 16778535034) (lf 4094124085) (lf 4094124085)) (node (lf 14564270233) (lf 107763145932836) (lf 14564270233) (lf 14564270233)) (lf 68727732019261)) (node (node (lf 1286173) (lf 9371927861033094037534) (lf 1286173) (lf 1286173)) (node (lf 178126521466949) (lf 6124985639985762959368) (lf 178126521466949) (lf 178126521466949)) (node (lf 2105561) (lf 8781532975879558823974) (lf 2105561) (lf 2105561)) (lf 3178789)) (node (node (lf 101716168335525) (lf 9371846809433940754486) (lf 101716168335525) (lf 101716168335525)) (node (lf 1679437) (lf 945863683283238980) (lf 1679437) (lf 1679437)) (lf 62129722466349) (lf 3309933))) (node (node (node (lf 110512261111941) (lf 7379508356586416799760) (lf 110512261111941) (lf 110512261111941)) (node (lf 12416622741) (lf 1319054) (lf 12416622741) (lf 12416622741)) (node (lf 14564368595) (lf 8781541973183208931348) (lf 14564368595) (lf 14564368595)) (lf 16711999703)) (node (node (lf 99516071190675) (lf 7895918118056491204636) (lf 99516071190675) (lf 99516071190675)) (node (lf 16980091037) (lf 141300801519654) (lf 16980091037) (lf 16980091037)) (node (lf 8389369947) (lf 13557596228) (lf 8389369947) (lf 8389369947)) (lf 17114816703)) (node (node (lf 999903581619609742) (lf 7822320299542938452008) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 179226167279687) (lf 137448081276936) (lf 179226167279687) (lf 179226167279687)) (node (lf 15906676933) (lf 1044950575827714130) (lf 15906676933) (lf 15906676933)) (lf 3391797)) (node (node (lf 8560118005452542083208) (lf 9371927876426256826426) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8707854109071898132676) (lf 10067492886) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 9298240007368016167116) (lf 3506553))) (node (node (node (lf 95118293049477) (lf 9371927853336512643088) (lf 95118293049477) (lf 95118293049477)) (node (lf 1515703) (lf 1157532866306408468) (lf 1515703) (lf 1515703)) (node (lf 52232641470487) (lf 127553416003606) (lf 52232641470487) (lf 52232641470487)) (lf 13872528070709319761976)) (node (node (lf 7822230220957885309060) (lf 7896134290838605381660) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 17114325167) (lf 141300801781830) (lf 17114325167) (lf 17114325167)) (node (lf 16980353181) (lf 16778870906) (lf 16980353181) (lf 16980353181)) (lf 3514795)) (node (node (lf 160532187676709) (lf 8043699245025388494892) (lf 160532187676709) (lf 160532187676709)) (node (lf 40136939708425) (lf 909835985507368968) (lf 40136939708425) (lf 40136939708425)) (lf 66528037642313) (lf 3162439)) (node (node (lf 1062946280693858444) (lf 9298122900026426048596) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 131405532717199) (lf 882795696448110628) (lf 131405532717199) (lf 131405532717199)) (lf 140203907735783) (lf 878288799225069596))))) (node (node (node (node (node (lf 1204359) (lf 963877533915988008) (lf 1204359) (lf 1204359)) (node (lf 3288719399) (lf 9372081014206750490710) (lf 3288719399) (lf 3288719399)) (node (lf 8191291231262545068174) (lf 1071946880798015524) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 140203773485263)) (node (node (lf 918828891648401540) (lf 6715317487938654404632) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12282290327) (lf 1157515274254319638) (lf 12282290327) (lf 12282290327)) (node (lf 119311441649815) (lf 7748371183765775745046) (lf 119311441649815) (lf 119311441649815)) (lf 16712016089)) (node (node (lf 47832447049751) (lf 9372026939125384740892) (lf 47832447049751) (lf 47832447049751)) (node (lf 466993) (lf 1157562556476244038) (lf 466993) (lf 466993)) (node (lf 6376054815) (lf 130857453863016) (lf 6376054815) (lf 6376054815)) (lf 3260681)) (node (node (lf 810742502202318980) (lf 9298122878036193493036) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 119310502125765) (lf 8781695088973470040072) (lf 119310502125765) (lf 119310502125765)) (lf 1621361844068098088) (lf 3342663))) (node (node (node (lf 10134560903) (lf 954876383787122766) (lf 10134560903) (lf 10134560903)) (node (lf 7583703087) (lf 1157507576733286408) (lf 7583703087) (lf 7583703087)) (node (lf 14027448465) (lf 1126027459721904232) (lf 14027448465) (lf 14027448465)) (lf 111225898279995991730552880)) (node (node (lf 1187857) (lf 7895990173451506008088) (lf 1187857) (lf 1187857)) (node (lf 16711622837) (lf 13288874054) (lf 16711622837) (lf 16711622837)) (node (lf 5973385241) (lf 9224263832052555104278) (lf 5973385241) (lf 5973385241)) (lf 139105067163835)) (node (node (lf 7896026205551422750854) (lf 7600896314765679738910) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 2105505) (lf 9396355080) (lf 2105505) (lf 2105505)) (node (lf 106390194915959185433296928) (lf 8560181053094384680996) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3490073)) (node (node (lf 1035923583082487942) (lf 7896161322331974303790) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8560262142083443769480) (lf 13288702022) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 9150666052578913616040) (lf 3408225))) (node (node (node (lf 1188989886728962057) (lf 7379400270195359711248) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 12550856885) (lf 107762945196100) (lf 12550856885) (lf 12550856885)) (node (lf 981901281160872082) (lf 130851816718356) (lf 981901281160872082) (lf 981901281160872082)) (lf 16980287669)) (node (node (lf 1237139) (lf 7896134288639582126104) (lf 1237139) (lf 1237139)) (node (lf 8389107757) (lf 1157540563961659428) (lf 8389107757) (lf 8389107757)) (node (lf 138003542139091) (lf 129753378816036) (lf 138003542139091) (lf 138003542139091)) (lf 16980599021)) (node (node (lf 990895282853224596) (lf 8855211866882985787432) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 117111747289221) (lf 909809597227909128) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892581) (lf 945866985576218692) (lf 1892581) (lf 1892581)) (lf 3326245)) (node (node (lf 128105521160359) (lf 9372026953419035902006) (lf 128105521160359) (lf 128105521160359)) (node (lf 130306155323595) (lf 137452510609530) (lf 130306155323595) (lf 130306155323595)) (lf 1639378441399271468) (lf 3285391))) (node (node (node (lf 7379382255801213173892) (lf 9297996761853464100880) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1482917) (lf 141300398669892) (lf 1482917) (lf 1482917)) (node (lf 14295916693) (lf 1126010967450140692) (lf 14295916693) (lf 14295916693)) (lf 17114521783)) (node (node (lf 99516339658901) (lf 9371657643955939688476) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228243487) (lf 891820489163980868) (lf 4228243487) (lf 4228243487)) (node (lf 6241755165) (lf 137452107808836) (lf 6241755165) (lf 6241755165)) (lf 1056889)) (node (node (lf 270361) (lf 9372026945722454507560) (lf 270361) (lf 270361)) (node (lf 127008023060679) (lf 8560027915313891016712) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040927463) (lf 1126030762283319406) (lf 16040927463) (lf 16040927463)) (lf 3375425)) (node (node (lf 1417261) (lf 9371873840927309676616) (lf 1417261) (lf 1417261)) (node (lf 61029271330887) (lf 11007016996) (lf 61029271330887) (lf 61029271330887)) (lf 9298240007367613317292) (lf 3416479)))) (node (node (node (node (lf 9463472261) (lf 1135014320159031342) (lf 9463472261) (lf 9463472261)) (node (lf 131403519221927) (lf 9372063014101892137072) (lf 131403519221927) (lf 131403519221927)) (node (lf 8781650092016033906830) (lf 111063828906052) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 131407143362735)) (node (node (lf 87420906365063) (lf 6420178589958019465240) (lf 87420906365063) (lf 87420906365063)) (node (lf 12282290327) (lf 141300801388566) (lf 12282290327) (lf 12282290327)) (node (lf 14430134471) (lf 9224110709665224228886) (lf 14430134471) (lf 14430134471)) (lf 69827377979483)) (node (node (lf 100615582834835) (lf 6862963501421172195358) (lf 100615582834835) (lf 100615582834835)) (node (lf 1564849) (lf 141303083516012) (lf 1564849) (lf 1564849)) (node (lf 14967070927) (lf 7231871364596804927524) (lf 14967070927) (lf 14967070927)) (lf 3408145)) (node (node (lf 1026919682631049348) (lf 9372080991117006307372) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 128107668906183) (lf 129751902683244) (lf 128107668906183) (lf 128107668906183)) (lf 128108608430249) (lf 3457357))) (node (node (node (lf 11208351879) (lf 1135039060579942512) (lf 11208351879) (lf 11208351879)) (node (lf 7583703081) (lf 891801246032773128) (lf 7583703081) (lf 7583703081)) (node (lf 16174948553) (lf 6051207677487115059220) (lf 16174948553) (lf 16174948553)) (lf 132507057856721)) (node (node (lf 10035389090458612408328) (lf 7822239225953552613400) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 1531963) (lf 17248698450) (lf 1531963) (lf 1531963)) (node (lf 14564384969) (lf 1071967772055814166) (lf 14564384969) (lf 14564384969)) (lf 140204578660539)) (node (node (lf 84628054252200188107210760) (lf 9371783745845017919518) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1663171) (lf 738668413341433864) (lf 1663171) (lf 1663171)) (node (lf 2105567) (lf 1126010968523882532) (lf 2105567) (lf 2105567)) (lf 3473693)) (node (node (lf 22542605918217) (lf 9150666020136072118318) (lf 22542605918217) (lf 22542605918217)) (node (lf 129207314784459) (lf 15838838892) (lf 129207314784459) (lf 129207314784459)) (lf 16846282987) (lf 3178857))) (node (node (node (lf 92919001325703) (lf 8855139796094808195088) (lf 92919001325703) (lf 92919001325703)) (node (lf 12215287954) (lf 127554154496104) (lf 12215287954) (lf 12215287954)) (node (lf 48933972369429) (lf 8560027921910960783380) (lf 48933972369429) (lf 48933972369429)) (lf 138555109834932)) (node (node (lf 29139004497941) (lf 9372026936926361485336) (lf 29139004497941) (lf 29139004497941)) (node (lf 12685107357) (lf 1125990077601628196) (lf 12685107357) (lf 12685107357)) (node (lf 138003676356811) (lf 108862791794726) (lf 138003676356811) (lf 138003676356811)) (lf 16980484285)) (node (node (lf 52231030431767) (lf 7822203205952626606120) (lf 52231030431767) (lf 52231030431767)) (node (lf 8412670170696942895236) (lf 107761266884616) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892547) (lf 9224416979728653418564) (lf 1892547) (lf 1892547)) (lf 3260711)) (node (node (lf 128105521160357) (lf 9371846811632964010042) (lf 128105521160357) (lf 128105521160357)) (node (lf 112713566560397) (lf 1126027459587686504) (lf 112713566560397) (lf 112713566560397)) (lf 139104127639725) (lf 3482023))) (node (node (node (lf 7379454317793767399556) (lf 9150485859658302554128) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 12685058197) (lf 17248632974) (lf 12685058197) (lf 12685058197)) (node (lf 14832804037) (lf 9224443974938138624020) (lf 14832804037) (lf 14832804037)) (lf 139654621479094)) (node (node (lf 117110136348821) (lf 7379517370382741323804) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819325103) (lf 1157552660737228868) (lf 12819325103) (lf 12819325103)) (node (lf 16980353243) (lf 129755660517446) (lf 16980353243) (lf 16980353243)) (lf 2105593)) (node (node (lf 1319065) (lf 8855220876281263800364) (lf 1319065) (lf 1319065)) (node (lf 8486466157489772093634) (lf 7305658325498614562824) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 1958119) (lf 3547567)) (node (node (lf 130304007577741) (lf 8855419052257054507084) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912858267791) (lf 1654926) (lf 114912858267791) (lf 114912858267791)) (lf 62129856700463) (lf 3359103)))) (node (node (node (node (lf 10000375941) (lf 1144021520219095098) (lf 10000375941) (lf 10000375941)) (node (lf 855780697969049742) (lf 1319041) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 7583965261) (lf 115462278070354) (lf 7583965261) (lf 7583965261)) (lf 8855513644349823500462)) (node (node (lf 113811198713999) (lf 8855148807692109463576) (lf 113811198713999) (lf 113811198713999)) (node (lf 3825541145) (lf 1157562553255018518) (lf 3825541145) (lf 3825541145)) (node (lf 122609976533143) (lf 909834886935248918) (lf 122609976533143) (lf 122609976533143)) (lf 68727731871803)) (node (node (lf 100615985488019) (lf 8043564129339985739806) (lf 100615985488019) (lf 100615985488019)) (node (lf 1548465) (lf 1157554860700041298) (lf 1548465) (lf 1548465)) (node (lf 17114587351) (lf 7305793448880598712356) (lf 17114587351) (lf 17114587351)) (lf 3522833)) (node (node (lf 161631833489447) (lf 8855274920576303972398) (lf 161631833489447) (lf 161631833489447)) (node (lf 119310502109321) (lf 1044916486806503444) (lf 119310502109321) (lf 119310502109321)) (lf 136905372803241) (lf 3375445))) (node (node (node (lf 13356032135) (lf 5829855753602429288464) (lf 13356032135) (lf 13356032135)) (node (lf 11879702673) (lf 1157554855733985288) (lf 11879702673) (lf 11879702673)) (node (lf 50033618231379) (lf 90169885884436) (lf 50033618231379) (lf 50033618231379)) (lf 9445818463007429755056)) (node (node (lf 97316511015049) (lf 7379535382582227583000) (lf 97316511015049) (lf 97316511015049)) (node (lf 16845873339) (lf 17248911468) (lf 16845873339) (lf 16845873339)) (node (lf 16711885013) (lf 8781596017478249103382) (lf 16711885013) (lf 16711885013)) (lf 1135045110511911098)) (node (node (lf 7969822190145161576596) (lf 9298086841542593069086) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1459212463857270853) (lf 1125977981296001032) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 2105565) (lf 9224443983734231646244) (lf 2105565) (lf 2105565)) (lf 3473695)) (node (node (lf 57727112224777) (lf 9372026952319524274228) (lf 57727112224777) (lf 57727112224777)) (node (lf 1053955576194228418) (lf 1071946880663797796) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 1941613) (lf 3178861))) (node (node (node (lf 110510650499205) (lf 6862963493724590800912) (lf 110510650499205) (lf 110510650499205)) (node (lf 1387141674337476628) (lf 141297177444372) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 12544200349672429731860) (lf 8560036929110215540756) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 17114800359)) (node (node (lf 1243022086335823893) (lf 6862900449926877265948) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 16980091061) (lf 891803996489564198) (lf 16980091061) (lf 16980091061)) (node (lf 1126021967399051474) (lf 129753513033766) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 14093889002892771967038)) (node (node (lf 122606218043535) (lf 7896026211044618059816) (lf 122606218043535) (lf 122606218043535)) (node (lf 1468220762757857351) (lf 127552476479496) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 15638241477) (lf 1044946177512767558) (lf 15638241477) (lf 15638241477)) (lf 3457321)) (node (node (lf 6789194545579406164104) (lf 8855401027962940342330) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 130306155323589) (lf 738671712278970388) (lf 130306155323589) (lf 130306155323589)) (lf 132507057627309) (lf 3424633))) (node (node (node (lf 95118293082253) (lf 9298122862643030704144) (lf 95118293082253) (lf 95118293082253)) (node (lf 34638307581975) (lf 141303083024492) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106587207) (lf 108861718052886) (lf 48934106587207) (lf 48934106587207)) (lf 1693423836756508760)) (node (node (lf 7822230220957885309074) (lf 8043618171436002656284) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12819292319) (lf 1126007667640188996) (lf 12819292319) (lf 12819292319)) (node (lf 14832803997) (lf 15570911336) (lf 14832803997) (lf 14832803997)) (lf 3416479)) (node (node (lf 1315079681447624741) (lf 8043618180232095678508) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 8486466157489704943750) (lf 7748515291257270468616) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1892519) (lf 3260741)) (node (node (lf 130304812884109) (lf 9372081008709192351820) (lf 130304812884109) (lf 130304812884109)) (node (lf 113813078204559) (lf 15973073006) (lf 113813078204559) (lf 113813078204559)) (lf 1648379043718479918) (lf 900827137522073616)))) (node (node (node (node (lf 13221666949) (lf 981894683016511560) (lf 13221666949) (lf 13221666949)) (node (lf 8781505959783715618958) (lf 141296774742024) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7583965201) (lf 1044950571801182290) (lf 7583965201) (lf 7583965201)) (lf 1974385)) (node (node (lf 927828394321764486) (lf 7379454317788934766616) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 12416639145) (lf 17248337958) (lf 12416639145) (lf 12416639145)) (node (lf 5973401685) (lf 7748524306153106620438) (lf 5973401685) (lf 5973401685)) (lf 8255135803)) (node (node (lf 7895918115861830975622) (lf 7600878300367170224158) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1515681) (lf 1157562558757945448) (lf 1515681) (lf 1515681)) (node (lf 17114587295) (lf 8781532974780047196196) (lf 17114587295) (lf 17114587295)) (lf 3277079)) (node (node (lf 127005338443943) (lf 7600959373956556062766) (lf 127005338443943) (lf 127005338443943)) (node (lf 8560262142083443769540) (lf 1125982379610947606) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 9150666052579048063144) (lf 3359067))) (node (node (node (lf 40134926016521) (lf 8043465042451602014224) (lf 40134926016521) (lf 40134926016521)) (node (lf 16174686381) (lf 1146913) (lf 16174686381) (lf 16174686381)) (node (lf 118211795902611) (lf 13557202964) (lf 118211795902611) (lf 118211795902611)) (lf 16711983285)) (node (node (lf 7674638256168252833928) (lf 8855337958876459368472) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4094124061) (lf 17249026170) (lf 4094124061) (lf 4094124061)) (node (lf 16711884953) (lf 108862657576996) (lf 16711884953) (lf 16711884953)) (lf 14020102025499227553884)) (node (node (lf 1279072873855819796) (lf 9298239963929923944478) (lf 1279072873855819796) (lf 1279072873855819796)) (node (lf 117111747322053) (lf 909808497716264968) (lf 117111747322053) (lf 117111747322053)) (node (lf 1777825) (lf 8781695105466144456742) (lf 1777825) (lf 1777825)) (lf 3195173)) (node (node (lf 92919941079177) (lf 9371864823832450269238) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928820162629) (lf 1126007668378386500) (lf 59928820162629) (lf 59928820162629)) (lf 68726792233005) (lf 3342701))) (node (node (node (lf 110511187435657) (lf 8043591143241168617488) (lf 110511187435657) (lf 110511187435657)) (node (lf 1515701) (lf 90170759168036) (lf 1515701) (lf 1515701)) (node (lf 121510330785989) (lf 9224263830953043476500) (lf 121510330785989) (lf 121510330785989)) (lf 16711999671)) (node (node (lf 117108257235091) (lf 8043492070646436053020) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228341791) (lf 1157540564095877158) (lf 4228341791) (lf 4228341791)) (node (lf 6241869853) (lf 115461874925636) (lf 6241869853) (lf 6241869853)) (lf 9445881521099197104318)) (node (node (lf 8191210140627843072142) (lf 7896107275837910876200) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 179226167328839) (lf 6125057697579801018376) (lf 179226167328839) (lf 179226167328839)) (node (lf 15906676901) (lf 1062964974337228882) (lf 15906676901) (lf 15906676901)) (lf 3424565)) (node (node (lf 8560118009301034123400) (lf 9298239979323086733370) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8117504253868195217548) (lf 738672811790598166) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 9298240007368016167084) (lf 3539321))) (node (node (node (lf 112711552835717) (lf 9372026932528314974224) (lf 112711552835717) (lf 112711552835717)) (node (lf 12416639143) (lf 891801246838079508) (lf 12416639143) (lf 12416639143)) (node (lf 47834326425623) (lf 129752439291926) (lf 47834326425623) (lf 47834326425623)) (lf 13872528070709319761976)) (node (node (lf 1237015) (lf 7896161312436369653788) (lf 1237015) (lf 1237015)) (node (lf 17114325151) (lf 1044943976006484038) (lf 17114325151) (lf 17114325151)) (node (lf 1826911) (lf 127557442535506) (lf 1826911) (lf 1826911)) (lf 3547567)) (node (node (lf 99517413531813) (lf 9371864818334892130348) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729259986953) (lf 9224263824355973709832) (lf 57729259986953) (lf 57729259986953)) (lf 66528037642281) (lf 3211591)) (node (node (lf 1062952877965025420) (lf 9371909876321398472788) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 122609439662223) (lf 891802895702868004) (lf 122609439662223) (lf 122609439662223)) (lf 132507192058063) (lf 878304192522305566))))))
set_option maxRecDepth 524288 in
private def p23732 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12a425589c3137a22d419f847301da1932074c307019a16dc37586ed13961b8407488f50fd3059427482c90d8a1fb437e8731028503a618380cd0de21bb471885dd0bbe1fa42db86eb0dde27244e386e11c6619fc3ea87d70fba1bdc37c86fd0fca1f2c39380e9116a059c09880390eaa2184118841f0c5103a637686eb13961b8407480e7138626d427082c30d8938ce14d8295116a039c4da43078de21bb471885dd0bbe1bac29b832706360c1c6f8c8f50102052a183c7e90b6e1bac37789c90de2271c37689cb0dc214f4193832109d20b243628ac90fca0c1c14c829b0dee256445a87c9027618a4031841b13792b2616484e90cfe1b143ea83678fce1f920bec6f10dda38c42ee85df0fd216dc37586ef1392271c4e586e10a6e0c9c18d8ac912b20a64117817d019a0d9c33f87d50fae1bdc37c87e50f9618a4291841f0d8a2184164807b1c690d9e0be80cd0dd61bbc4e488130a7a0c9c19084a1094a12a425589c5138626f445a843f027638a402d800c82fb1bac37789c91592256414c84350dda1fa44e586e11b2605f471983670cfd1d562a08327064a37c21b3c6e10dda1bac4e586ef13921fa421a8ac912b20a646c9817d13861bc44e3822f1c6217742db88130a8214f429284a1095218a44e289bd0f960cfc37c85510eaa0d9c0dc8039074138ce37586f1138e08bc37789c905321bb471885dd0bbe1fa42db86e10a820c9c19287d70fb61be437d87cb0eae18a40dc841f007221846f8c07b017d364e25284e10cfe115e22b8df10fa905f656486f10dda38c42ee85df03ce1fa437589c302fa119c540417d8dd6270c37783bd0dda1bc42d38379067e05f453ec2550c9905f60be8d9314f905f619b877b1b3e05f2564c6f10dda38c42ee83bd0bbe079c3f486eb10261bbc0d6864b0c9a1544225846304aa05fc2b481768deb369c0cb417795922bbc37a81768ef31d143a3c7a30ef11bd63a386f506791fa671886eb0dde272437889c710261bb42a0853d0af615fc2be8959137a156c2ef85dd0c9638cc19f839e8ebf1d7c3ec87e89c6b052c47a4e338dde1bb419283210aa219342bc817f03b138c6377854d0dd619b2717c2710c9938b6238864a9c57270428489248c370cfc32546198c36153430c4e298a7a0c9c1908137004e04ea713c537064e0c6c0a44e259642082c5714d8f8ac6363a711c56f0c2538862b883769c3f150429e801b001e0ea26cdc7490e071f8438147538ea6366c1ae4d878662361a70ec49106ed386e31c8b189c331bac28d85449c2f08ec0bf81d69c2b0c2433e8dfb0ed50dde19683769c2310a47084dff8a5e1bac6ff4e13862614bc0ae47a58dc6136c34e82d58a4e1b543f787a481c30b540b680e1028d384619f83a09c070cac211850f1c16380c2a283ab096a0d4231bc6f1085e18da524ca4714920ca2707c52f0a620ca2706c6f10c6d382e27584ed06a11da63b483089c1318842fb4e038846380c2a24e0786560d3a702c17f03c1380e1c384069c030cb41b2800c9bff101c20685b10c2937f633e8dfb8df21f5a6fcc19d042d37de2aa83509beb16c42a84df382da13ec04081489be31f9c3cc47ef8fe21fba6f7c3ab09a937b60ef8037074d37ae37b87d50cf537a62ab834e85030ae4140824c9bcf15e42a84de58b5617926f1c5770aa1378615c828104a5377e11d82d302fe07e2567cacf15a20ca26eec16f1b9214f41944ddb8ada15426ecc5530aa1375e169823b065104ce0b781329bab144c26a4dc58b5e37126e9c33108c6111a6e8c2670499373e25c8dc89b9b15842a84dcb84ce093a6e4c16f027105660b582f102b1371e2d7847c9b8b15c42a8447d8ade154223cc47d08f2149a6e1c467088d370636c856f0ce51d8e3f8876286df0cb41b746d78dc61b5a6dfc32b07120dba6dec5630aa136ee061800c8f6f1f843db4db984e2063a6dbc5750ce11d3e3a7871f8f8e1c7a6dac5370a5e032c26b4db3864a0c4c2d882189b63150429b8027001a005400783e09b5b0c9418d80210036080a4a3c1910de21bac1928313128e16bc6d686130c2a085c1fe8aaa8f271e4c1ad4daf8f461e126d6c56f128d36ae012809e9b5306540bd8da78e7a1d2237ac6f50ef5369637a87529b471d4c1af8d9b8dea1e1a6c5c6f10dde16742cf8379035a0d6c0ca87938f0a1e8c3a8477f8efe1f8c3c949478dda1bac6c586b11b36251c55d4d9f8dea1d1a4a3c5550ab6158c18d832503f60c840c881d90de22adc54d89471565366e6cf85370a5e366c26a832f1b1615424a3c1b103d218844a34da1865e006c1e783509b3f362c37685470a6e14bc6cd84d50dde14f4193831b0c9619346c78269028e11cc52286f10dda0c9418d801b079e17740fd808a8f231dc43c847958f8e1e526cec0c10019366e2688aaa9b33006c0064d978a8e1bc437785410a7a15ac1d085a69b2b118c325473d8fc21cf26c9c6ef0dda119c3254d91816600940504d8f8dde1bb4133864c9b1b00c40064d8b8b662aaa3b8c7e10ee1362637786eb091e19aa6c3c46306a1361606582529b07031c016800c9b0300940064acd83d22b326bfc2470c9935f63f1877e8eb71f443ad4d7b8516126a6bcc491089135de2de85bf14111d663ac874b8fc61d2a54ac20b152935d61058b1c9ae70a246b8c5770cd935be58c820b15bd) (ReplayFast.packedGroup 6 0xcd21e1c6eb0de2271c37789c9012a26f42be84a908361b8414d867f0fae1be41e181670e2223d403b8861046202c21e1c6eb0de2271c37789c9012a26f42be84a90dda272c3708ac90c4616e4430807b137d0cd629e8327064204dc714817d818e00320bbc14f08961bac37889c70dde272404a89bd0afa12a407486ed1396150429b8b1b0b7616e44ba89bf02fa0f8403d808110c223d43118299052a25644da817f02ed05f637586f1138e1bb44e580e90dde272404a89bd0afa2c6c2dc89bf0b7625d40a784a9102614f4193832108e205f403d808110c223d4311829b116a04ec09b80c71b6105f637586f1138e1bbc4e48095137a15f4528414f8dd61bc44e386ef139202544de857d01d21bb44e58813029e05f46d68975037216ec58d417d8ac20d3a0a7c6eb138606e429b854101d21bac37689cb0de2271c04a89bd029e26fc1f086ef139215f4409853d064e0c941908b1b0b7625d403d807f0102218447a8df105320a6c14a8959116a26d40bf81e1009e003406e80c7026d053e2dc833515e1025637786ed0a8214f40a78039012a025c3ab83a8812f1bbc37685610c9502562a0814f007214f404a83a70af61e6419986eb0de2271c0be89bf082e1bb44e585b909ca1b841e1878d0f1e1bdc37d87c90fd618a418286c4812b1e641a1833301d21bac37889c70dda272c0be89bf0b72286420b84e5029e00e437789c90dc20c9419083890caa2c6c2bf895903be15e40d583c31c6a1e3437b870f0f4e149c04a8861046202b204ac6eb0a820c9c19280bd012e025471547998dd605f44df8e310f32053c01c853d0a820e8432a86eb0de2271c37689cb02fa26fc2dc80e90a6e0c9c1908a83027611cc45a812b1526032424881228f33053c01c853d0a820e8432a83a90af61bac37889c70dda272c0be89bf0b7238da32ac6eb0de2271c37689cb02fa26fc2dc814f007203a42978327064a0c8418d8313006200d41b4815f1bba2a4c4e28925020622d20bec14f00721bc437785410a7a05f432a833f0752365c3aac5550b3d195637586f1138e1bbc4e4817d12b215fc14c814f007203a437689cb10261b842a0853d0a6e0c9c19089c3094a138433f87d50dee1e6432a85bb12ea1d54430803b116a04ec6e480cd0182116419983e1074201fc71946558dd61bbc4e486f1138e05f44ac857f01d22c6c0dcc5551c8505f60a7803901d21bac37786ed0a8214f429b8327064a0c8418d817d138215ec1d481e1067e0d044e1865504e22a0c09d88b501a206e24e0c17d01d2150429b8b1b0b2a390c19f89c107c1390e37786ed0c952706074817d163616542c7814f00721bac40985410a7a14dc1938321067e38441ee89c11c6e2a0c09d8473116a04ac2a88a93075a387271bc6eb0dde272437689cb10261b8400b8e35001a039407189b511ea0a5456449c181d200c453b417d829e00e407486eb0de2271c37689cb0a8214f429b85bb138225d43aa886102fa0f841d483a100fe02042bd88f51be2270c3118e35829e00e437586ef1392204c29e83270642128425589c5116a0da409d80df0019188e37686eb13960b2427481690dde272437086229be31bb437589cb059213a40b486ef13921b8425286238cfe390c3ea417d8dd61bc44e386ed139616ec4ba89c1029e00e437789c90dc214f429b832706420c6c199833f13861294270817d0af619fc3ea86f70f321164066813b116a03446f8417d8dda1bac4e5833f0dde0d0437889c7029e00e42dd8975064a0c8431181e0829f03a437586ef13921bc44e386ed1396150429e8325064205f42bd857f12b2053c51b83a903c216ec2dc856512ea26fc0bf833f0ca938c637586f1138e1bb44e585b901d2294a0a7c6eb0de2271c37789c902fa15fc4ac806110c2018c45a8e371c6a053a311c17f0ca9053e37586f1138e107c37789c90956059c29b8327063602c438887130df21bec392876d0f5604c409780cd029e06e60a388f4829f03fc37686eb13961b842978327062613a416485270612053c0ad892482fb03a437586f1138e1bb44e585410a6e188c2dd85b912ea26fc4e081b91c620f8403d808110c223d40b4823109d20b240be870f1c871bdc720c72b028138fe6d8813693831bac37889c70dda272c2dd89750dde2724409853d064e0c8414c829b052a38dc4ac88b5136a385c09d8dc901d600cc6ce41b98dde1bb40dc8a350eaf155432541b98dd61bbc4e489c3094a1bb44e586e10cfe1f6c37d87570fae1be438886f1138e188c2dc89bf0b7625d407485410a6e0c9418d8e3502fa0f84101834102e606e432a817f12b105f603d886102d205f2311c0e90dd61bbc4e486f1138e1b8451b8b1b07260e6471a86230f961be43eb8e371382270c252867e93831bac37789c901d228dc71b8b1b07260e645788b0306f2112c4e084a11c7b0d7471dc33b1c731dc43be4e3785320a6c4ac8063116927060748a3716360e4c1cc86eb0de2271c71a86230f961be43eb86ef13921b8433f462381d21bac37889c70dc2150429b852f0c52188c20b8413083e17a44df89c110c20f84059840c9c6b08bc118895900c22182719c035001938c607486eb0de2271c37689cb067e26fc2dc8a3707322c6a183c23102fb107c05840e98ab638c437586ef13921bc4376853d0a6e17740be80e9094a)) (q (ReplayFast.packedGroup 6 0x14f4297832706261f543ee86f70dfa1cac39389b5025a241c0ad89410206281424d84351b261f6c50080ef136d1e6e2a0853d064a0c840ef83a71189115e37586f10a5e046c189832702be250402788cf08ae1dae502810314b5115e37586f10a5e03343778a0f009e233c14d84ab0dc214f4307849b086a119c33d845714011c8e37e879a8c1f1bc43758541064e0c940158369017a27ac43f803d143d046e06686eb0dde1bc4507804f119e0a6c25581670dc2150429e852f064e0c9419080ff0066009c0168035025a02f4391872510fe1bdc37c878d0ed61ea47098941022a149c28185090a0e282c4fc8a05080e10341d5811b00ba02541e082e306660c241d0822513d623144d8814f03ae183c2ac859c822b1bac3788541064a0c9c05e887f0a7a14bc20a841d083227e44f5805d080e0f3c1d0404f8dd61bbc02789f50226045433749f5809e27d437586ef0222043c33749f580a21bc437588310019014629e83270642005c007813a809f0c94190831b0626377400786f10dd620c43778a0f13ea00340278051004a25860bb896114e927d619383210a7a04dc37686ef01be0374327470f83c21c3c01c80b093e70a6c33d813113c71f743d68726939327244e5837b1aea2b824e5cad904162c124e4caf304162b524c7c581131d271e37886eb0ae6085430a49c5851e19b24dac2c9028523d60628444829f23d40a78ae906fe2bba4b0c6f10dd625842be89b492c31bc4375896113d5270e19283211c091e3e2bf878e93831bc4376855b0bbd26fe37d871292d31fc439a49558a7a14bc06280c10935252600f8df68bcf179c3e7c26901861d7e144824e8bcf033402e86ef0dda1bac37083250642363c13489bd0bce1f3c2aa80f103b22c6c5718acb036225a44b589551292139416082950d8a1d7c12b49258dde1bb449249598aaa26f247ac14f070223d2412c53d0a820e8437886ef0dda15540bb8e2f0bc503c637886ed0dd620944ac8a1081cb193432580f101c926f637786ed04d21932075c0eb001926d62c1896690c325ac2be886081cb039400649618afe25824c7c03f146925fe37686eb0dde284c3788a110a8214f41d489ed0afa00f451a49758a8e1bbc37686eb0a7a14bc134864f08ce258e24d866a92b316f44c7492584e223ee2b1864c87871bb437586ef14261bc450885410a7a0c9c19283c3017a25ac0188091012615fc1d089b30c3227ec0bb85ef1639209637886eb104923d61be8b00918b1bc437781770dd6283c467896713d6160c430c041146920962dc85bf1319178e37886ef0a8214f4192832103ae0e842b6859c80bb363c2f186eb0de227cc37689f700ba16ec3e7897e8787150419383250642012c1e181d68fb70b0c12b875d8cfe01ce3ae87e70fa901c63bc833880bb178c6c78acb00e2017437588250dde1bb43ed85550c9a192c12a844b00e606b44308af110e70e641a64861867a1de63bc817a80e701743ed85550dde1bb432682690c9601cc03886eb104a1bc429e853702ee0e64409c4730fd7032c00647df8de21bbc2b681c90b3d1f6e03980710dd620940be85e3146e01cc03886eb104a0c94190831b06262a4c6ee88c5025600340618a8280e71f6c0398033005e1f7a039c5e3146e363c56586eb064a0c8403947df80ba15ec37886eb13e615041928327017a21cc11886e1083e18a43e586f90fae1bbc4fa832106360c4c6ee88c509560a6c33f47db8bc6009453b407383ae2b8c0d7896280e3363c2f186eb0dda27dc37889f3064a0c6c3ed807100ba15ec2f186ef0dd627d437689f70de227cc370853d064e0c840078017146e285409d85bb118a25fc255829b00e619fc43987df0462107c05887178dfe1c5a038c05d0af61bbc37589f50dda27dc37889f30dc214f4193832100721fac00b813b118a12ac14d881310e601cc038897f11f616ec56448138dde1bac4fa8327064200e429e87eb002e04ec462829b095601742bd86ed13ee1bc44f98231083e204c4bf831b0bc60c946c781fa90271b842dd86291bfa1f2a3f5c3251b1e1bac2f186ed13ee1bc44f9831b0fb7080c4bf85bb14a501766c785e300ba1f3e18d832503f51e3e01d8a34811b1e3c388405d9b1e178c37586ef13ea1bb44fb86f113e60c94190897f0b762c6c2be857f13c6258c0f0806100ba023447d80871c4d1f362b4859e8f93158c0c64799805a02f23c7c6f90fae19ea3c4c5410a7a0c9419080531bd91d5e2ac86f10dde15b40e0859e8943128433f46558672188e3bc81788bc7178c2f3c6ef0dda156c32645e38dda16dc37586ef0a6e0c9c18d855b0c96178c47d80ef028d178e37586ed13ee1b840b284e905921b143f686fd0e6205022d3c6fb0f990f0e01780bc8457179c2a485e2827b0c9418d800d030a003c101408d827a079c2dd808d14a505de2d385470b49053e5188a2d06f628d2074c67f07061f6c3e7878881c30c9419081d903be004c6c04095829e1bac37889c70dde272404a89bd0afa12a420d80e90dda272c40986e10a7a14dc193832102ee155432683c312ea08ac2dd82c70c521f243e586f70df21f943eb86c50cfe13a4272829b11ea26fc45a80ef01c238fc09d43c382ee155437786ed0de202542ce864d0ada169c0a780e90dd6204c19283210636385c0bf80390406003c1e188b501da) (q (ReplayFast.packedGroup 6 0x284c41985370a5e0c941908509001a031426a8a0d09be04fc559872b0afe1f9c387896a8a131bb437586ef1426013c192832102721394014802503b225ac2bf8a7489cb013c37686eb0a8214f4192832103c20e9c4b5898f13d904e637686eb0dde284c02783270a7a0c941908037006a00ac0ec813912d61e3c46844578ac636e220ec32d148a106600b8dba869f07a456342e7865a00541c5834c8587150429b83df07c216b44e0408f8ac2023a096c167053612ac09689e30cfd09663d68730845b15ac1d442258de21bbc2b5859e8413150429b89c10aa215841f04203864a0c6c2b1855b0405081e19680c91af105fe37686eb0a6e14bc26c85ab0d6504c637f873a809f013c522411b859213a43608deb0fc903be37886ed00ba08ac07741158ad21542077c0f114a5038623980c9001902ae2b2834e81530164006404f809e025637786eb1ae5023e37786ed1b2901de29783270626031c0ad404f8dd61bc402788cf0dde283c14d84ab0dc237ac37686eb0de2284418d808f015201dc418800d0a6e0c9c0608147120e0b24274804f119e059c720408f809e023c37586f1119e01dc41880a9001a030c04a86ef0dda14f429b864f0c9a15840658472812b1bc4375852f064e0c4c124809502b604044a040a98de2013c37785410a7a0c941908019001e006c0eb88c51c3e0e842b587548133155c2ce408f811e2a2437886eb14b602644d88a950802186204cca5b0dd61bc41928313043210042b880a8811f296c5448a8d009e0264102808f00ee1bac37786f1141e013c467829b0956059c01c800f016604bc43f806500ce1c940d683790df20654388875101561bcc20a878506b5023e1898325043208145448a8d0de21bac3cd808f0ace15646c583e30153184c6d98a8e81332a2437586ef0de2283c02788cf053612ac0b386ed14221b844d880990f3615ec54a8209040e159c30a85a90b5e2a4c54b86bd1c29026637586ef0de2283c02788cf053612ac0b38039016604bc43f8725044a05fa047ca2715121bc437583250642075c54381af12cd01de37586f100ee013c4678099011e250404989f90a1202444d882e700620094017879b0af61bbc507829b0956059c370867d0fa61c0439a815281331bac37786f1141e15041938325017a0134025896080ef1bac37886ef064a0c4c43f811b00ee00e4012802900a627ac20e80990af602a44d8821f0ace15542ce40a98dd61bc43778a0f009e233c14d84ab02ce1b84112809b826202c204cc6eb0de201dc012831300520c9410b89b10132298c105856f14f1026637886eb00ee00a41928313004a21fc08d805313d6107410b89b1005615046ff8099045a272204cc6f10dd615046ff861880ef046c37586f110fe013c467807713d600f450f80070de21bac41886ef064a0c8401780e103ae156403cc5690b3901de08d80ef0dd61bc443f8077009e233c29b832706420c6c3c4857b022a00bc04c89f9082a026c114898d1c2e26dc067807881371bac378804f119e059c12c80ac8133045408d87890af61bac378804f119e21fc07786ef141e0a6c25581670dc2026404d894113620b9c1128259015a02a4290812b02aa1cd438087d30cfd096637586ef0de2283c14d84ab0dc204c66fe8710822b1bac378804f119e046c098853d0a820e843c4858f064a0c4c08a822d1bf237fa116c11b0dd61bc443f86ef141e013c46784ab02ce1bb450886e113f206744d88619044a29e453580ad07ce1c4c53786fb079e1eac02e84e50a4d067619283131bf104c637886eb0a5e0c9c18980350062057c4a0860f0ed5046e37586f110fe013c467816712ce00ec116811b118a04c40bfc6f90e2202a2098c03b0dd61bbc3788a0f053612ac37085410a7a1f5c098817f074d04c60188a1e82371bac378887f12ce08b402788cf007600043778a0f053612ac0b386e1004a00ac037811b011b0234058411b8dd61bc437785410a7a14bc20c841500ba27e4203840d079e0e7c2b3875481df1bac378887f00ee001c00086ef141e013c467829b0956059c37085410a7a14bc077811b0832105420e805d13f227ac700819d12ce00ec0988a230e4e009437e84070fba0f3c0bf839e833b00040038e010dda1bbc29e80530f1238442ca864a81df01dc37586f1009e233c1928313044a08b411489b112ce26340ce80ef1446009410b417f8af619f208dc6eb0de221fc03b86ef141e013c467829b09560c9419086f7007200ec4b3811b1b1e075a077c03906420c9437586f10076259c08d81d702e600f44f587890af61bbc507829b09561b840778e17136e1d7412c411b805e295a077c6ed0dd61bc45088537064e0c6c1648079828e241a03bc6eb0dde1bc4507804f119e0a6c25586ed142220c4190831b019a01e418282c905860b1c48389b7131a03bc6f9807700ba21fc20c86f7007200f401d89eb12ce1e2470b817f1292165401b85e280f3033437586ef0de2283c02788cf053612ac3768a110dc2046c29184e909ca241c02e808100f2263443f822908ae19fc2bd86f7007a00ec4f5878912cd1bde0b3813101621c943ec871088af059c3eb86f90e2202b208dc6eb0dde1bc4507804f119e0a6c25586e10236115c0188025005e1e6c2bd867f019a1bac37786f1141e013c467829b0956059c3768a110dc2) (ReplayFast.packedGroup 6 0x38a4468829b00c615ec37084ab0cfe1f5c3ec87cb0e22059c02780571102024404989b313f6089c20985ef0c4d015e118841f015901562f789b280a3018c03c805707320154028807b0dda1bac3778833064e14f429b832100b2234409b80e10c95016603c803900c615ec37686eb0dde284c02786e102ce0a6c255867f0fae1f643888059060e220202cc6ef00f2018c02b80510de201843e6405780f61bb402a86eb1066015c19a88d080af01ec03180790dde1bb40dc86eb13da015401c8a131066013c370853d0a6e0a6c07483331025015603c803900c615ec03d86ed0dd61bbc509804f0de21b8419385370636003c0a5890902ca015c4f68177083612a402c805511a2220414d82310135015e37686eb063601ec29b8327001e052c48481650072018c2bd86ef1426013c370805b00ae2344440829b095608c420f809a80f3018c2bd805100f61bb437586ef14261b8419385410a7a14dc19283210276234403c808d01fe04b404b83a1148a089406080030032075c143864b0246124423940c18dd61bb44688833064e14f429b831b028e242406880e11405025e37686eb0dde284c193832100f614f409d88d109560a6c031857b0dc219fc03c87d50fce1e341998097067e27dc02784170dda1bac19385370636051c48484e70781025e37686eb0dc2018c2bd8327064201ec29e813b11a21bbc509808d01fe04b429b831b01ca280a046c0790a8214f404680c107420d0c04b40c1811a0c840318051064a29141128019012a075a046c0790dda1bac377807b0a7a018c02888330a6e02341c480c10c9611cc21f800c8183018c046856b011f1bac377866a811b01e429e80630a8214bc1d0808f09361bbc37585690cd501e6377806300a21bc403c406380f60c9c29b831b028e01ec37686eb0dde284c02783270a820c940318e2911a203ac060808d13da02fc3c488810f1e25aa075c6ed0dd61bbc50980631212013c015802501d627b42be8a7481d7150429e80ef073d023637586ed00f6018c71488d100020c9c2a0853d064a023406089ed074e04bc01880bd0109030637586ed00f638a4468808d06661bbc509829b009e1b841938541064a15f40748a81007a04ac44087991521023637686eb064e150429e8325075225fc4f68881029e00c405e40638dd61bb407589b900f61bbc5098833009e0c9c2a0853d064a0c8409c806302760ea446889ed0afa2a040608a35008204ac4b58a9103c203240c0800c80c71bac376890902ca1bbc509804f0dc200e4031829b09562acc2be857f13da25ac03088810462107c04640a9801e0032031c03902721bb4375890902ca01ec3778a13009e1b8419385410a7a0c84468813701520e7c02f8063110225ac118841f0afe0a6405880c10e2a12443d68a070fba1282054c327064201ec29e86eb0dda234409b813901d626e43778a131066013c37089ed083615f425480c1019202a44b5822f053219fc3eb87d90f9618a42db813d01e236c44fb40a98dd61bb446888330151030637686eb0a7a14dc23980c1140504e637586ed01d626e403d86ef1426013c3708333027227b420d857d095204fc01c83830f161eb43ee8676827f013c37686eb0dde284c2be83270a8214f41928321027628d44688041007a25ac44081e1138602fc0c0808b079e2c3209cc3330dd61bb407589b9121201ec3778a13009e1b84193853d064203bc09d88d1148a0a6c255801b025e27dc045841709ce270c4b5857f0cfe1f543f3878d078104be02886ef0dda186a077c6ed0dd61bbc50980ef05320a6c4b5806311a103be01c86ed0dd61bbc509804f0dc204e446884ab025e15fc4b58061110219ec027841f04620594077412f8dda1bac3778a1302722344255838b0072023c0b2807b009e1b8429e852f15022c5433f80d10fae1f7450187d90f5a0cfc3d4872713ee04bc20b84e701fe11e424d8a06827300e40b286ed0dd61bbc509804f0dc2017c031888112d608c420f857f0cf203be3eb87d90e2202c2074c41b0afa12a407440eb80a21bbc3768a7c80a3158c2aa80ef00a204e407540ef8ac2080c16180ee80a31bb437586ef1426013c19283211c3e014400789ed11a2078443041398aaa158c2b086ed0dd604fc01581390786220209fc6ed0dd61bbc50985550ac2013c2a0853d073e27b40a7857d004a29d2075c0eb0dda032c3758833001903ae2aa856100f61bb437586ef1426013c2a0853d0a6e11cc50180c10afa15fc4f6896b0752018c030803911a22204118804f083e1bb437586ef14260a6c252807b064e14dc18d86f701cb03440a3890881832a045778455162901ee37686eb0dde284c419804f0a8214f42f3807b01d6107407285470a9215842aa8209073e005c4f6800d0afa0314060895516022c54548847f140d039637686eb10660394075c07b0dda1bac1938541064a0c84000845701d600dc018802b03ae02f444081390aaa0892075c0eb12ea26f2075c07b0dda1bac00084570dde0c9c2a08325005a009c01a80bd110213942aa8e2d104901ee03d82031379039637780e481bb0374075407b8bce0c9418d807b07aa24940fd40818aaa045203dc6eb0dda179c03d88810102242400b827112b204fa138c6ef0dda150429b81f504e20f74238864e827f013c20f823102d2033437686eb0dde)))) (q (q (ReplayFast.packedGroup 6 0x1f2e2ad832f0b5a0f0a3e3c37b067238e41ad47c58abe15423e1c0530de21bac2d486148f7716b41db4149859e05223d8c4eb09b11ebe0168d9c8f5b030c13282508f5700841a647a98472139a3d3c03703551e9625a84ad06dd1e8e5328a670a891e7e11b80be8f37146c202476986ce1da23ccc44b088915f62b38550866f15f419b470983ce1c223c7c15b01491e36169823306511e2e2b883728f132abc55683288f0b10ac706476f84aa06323b6c37d16ad1dae21283728ecf1a9c329476588ea0dd23b1c20b0ec62ffc0178d108ec700dc0188bfa8ebb00dc0188c0c8a430e642904759892216041ba842306ea11241c784c68eaf032c1284755810a08cc16c81fa8e771aec36986b08e5715846c344cd8e56111a263c4c7099a15120ecc2a903b11ce600d834c8e6b15841a647338e7a1c52398c463088a1cae00183508e4f109427347258c421622388c0370e211c8604f823704311c7600a838b1c0d1c6e1c283728e3315ac1c483728e2b06bc0bc4521802a1482389c42106991c462b5838906e91c3e19585570aa11c3635d85c08e170dfc1ae4709835a062a370c38116a113f615b825084d709ac0de87c8885b159437042dd885a02f2075c4fd05ba03aa382c1e90df91c0612a86508dff0df41ae46fd836e05e237dc215034d1be636486b68c2f081430f86168def0cac6e646f3859a07fa370c021031d1b7e06382528dab095412845278c4a169c29340f182ca03c2368c2e10f49046e372811a8d8b1b9c4f940fd818e03f2070c6e501c11b0e1518dd68cfb1b9c33e414182ca0502360c6e30da919ee373867a815b05a405646298dd218a235fc6e50d891af637286be8c4b1ba4312467f8ede1cca33cc7ad0e7119de3b2871c8c871d9438546358f461c82319c7a30e35189e3d187088c471fc43cf461b8f8e1c62307c7d10f75179e3f187b08bc71f8c38245a58fc21eba293c7ab0a4d16563d3852686131db4184458f8de2014c37586128b070cac6cc415382c6054a0a8c16302a102be0b480ae82ab058c0aa404d80360132072c33101c901e60b7807881570084055409b8656026a04cc32b0131015e0b480568b0300d470e457f866223d2291c32b1c1514861958de8817f05c405f40bd82e202f20a3c16d028d0d36195834c829305b40a443b7865e0eda0afc16b02bd056e0b5815a8a131bc431a44e78de218ca1a5c32b06950d461958350888b0cc422244438662110a1a4c32b06910dd6196837486e30cb41b84373865a0dca223c331088d1126198844887670cbc1d943bb865e0eea09dc16f027504d60b78134826f05bc09b43b5865e0ed21dcc32f077105760b5815c89cb1bac36f44a98dda1b42060c32b01810ad618482b50ec61d9a252c03106ed103e0598086881302cc04f4221881e14b4204421b84360c3c11044a18eae014c37886ef0b3e1f7c2f144799afa1cfa22bc9c50a5e014c37786eb0a7a258a21fc32f0101023e029808e883b1bbc37580530cd619b429e852f1af5106e1bd84179c760d6a209c63916110f0e0298550878315542a843a580a61bbc375866d0cd60e8e1398475044d0e0e02986f10dde150429e83250642075c1d085a486cb06cc0cb43438dda1bac26886b080bb1bbc02e42258c722c9202ec05d044a254c2be894c866b1bc4376804f14121a444ec432786be17dc182878080df1bc4375806e860f1e4c0cc43058fa21f12161c74b0ee5017637886ef00b90a0e3e887c50bf1014e0298577128e2a7a138c6391add08962bf8581134501764d789510b062682029c577050615ec18d8313057615bc2a786f10dde1bb437583250642086455f820300ba266c4cc8997133a1a3c2bf857d132a252c4c88db503b2077c029822480bb15bc1418575157e0c6c18982bb04e2080c29783270516056c3348aab0a9e1bc4376853d0642272c55d820b00ba2a242f689df13ae24ac347847f0206276456f88bb1b6a111409b80ed04a101762bd86ef0dd6150429e804f13c20174310857d1c4a273c1e6839e853304f437886eb13a617b44ea42718aea1bbc375853d0a5e19bc1388252850715a45594271818e032c24d405d809e012c2a685470de21bb42ee805d0b723892117c7e30f85089e6d18198844b004c00642098d3a1a5c02542038d361a5402541b98a9e151c00d834c833b1bac02589ad0d2e26720bec96f0bd625b20a5c5790809050e2bb8218827f0dec19c413d8be217bc027413993e227bc2dd897c80df267c4f385ed13c901b6037800100d904be3218550825b1d640f240fd8506094c178811c81ef0e8c29d83a481e3054c39a87f10e1a1ca40568305028103be21484ed0a8903ae0b6814a81d3049c0908027054a04ea072c0cb0891038616486c2818300542ab8872816303f400180f6813715741a640998aba0d4204bc4af0a2a108c2a240918b521872046c165058a050a03dc331018a370a03cc4b3026d018e013817c80b71d4c0cb40598de21bbc2b5838901310156311833a80a315d46c4404d879e0212025c6ed0dd61bbc509804f0dc201ec031857b00a238a44688167053612ac33f87d70fb21c443e5805900962204118841f0c4e02c42f4803d007627b44b5804d13f6067402a404d8a8214bc1b2840c80971bc437783270a820c9405e804d009605da02cc6ed0dd61bbc509807b00a2) (q (ReplayFast.packedGroup 6 0x16c41e983b6853316ac6ec41c7838e09fc0d4404b80961e32101c04b0eb104f602584c681df012c07740978096025a09cc04b1c05044602586c2812b012c2a2407780960ca2027c11100f1012e555804b0b660cbc02783c280b313041f183ba80a7082c4ce4051877a0f8c1db404b80a21bbc02986eb0cda19ac101863900962aac197804f012a15446d980771b1e016203bcaab009e0cbc02985510b6202546d986ef0dd619b410180770dda10745718b211c4a2c0c32683a5048e17aa02ccaab009e0cbc029855106360c9403b81fb0dde1bb402c8139027a35fc14c413d955616c456641399556013c19780530aa216c437786ed027a2c64325864d087a091c4bb405995560eb41d8813880a3014458f807716462aac197804f00a61bbc375832506360254336855115ca36cc13985b1164a188410581990e9a0c142fb8d8f07c60c840fd813c80a3013c02986f10dde1bac2cf859d035a0de402c8b07012a19ac336805115c9016602786f100a61bbc2ce83790b3e06b43768d8f00b2192c3268ad115f2112c12a84578ef20cea209c5890e121712207c3f707750e0e24c837685ab142c17582d4869f2374080888a868723540818886864f02cc03342258282015c0d1c9bf0e5d04e637886ed027225f44c585b9131104e60f386f10dda35dc09c41a18042062a028c47504e6016a027c04f0a921bc4375805300a21854102861307c629bc20089c715fa0e9456e41398de21bb409c4183826e019a0a7c28702390176007840e80a301740278051029e104a02ec1830ac601dc027805d0de2150429e8325063607ec56281e90ac215541cf8b0d0d2618844bd418380ee013c5874177806e06a20a7c549009e0144360405d9622013e02e854900a61bc4375804f0b2a060c30a404f829e013c0bb822483071f6c02986ef0dd6115a0a7c04f00ba152402986f10dd62c6430983fd14e5013e02e81a1009e053c2b1834e809f060c0a7805d0346013c31086390aaa2c520d1c05d029e060c0d083270d1a170c2aa81a2864f1bbc02986eb0cda09cc02e87b90e96134c2aa8563162a05fc5634313840a02920d1c6211629068631c81838dd61bb42a481830d622afa0c1c05d0a6e14bc26b8177928e025454f414f80ee017458b86391646251c04a8ae280bb01dc02e8ab6815306bc02d405d8152017431085551565017602e854906860c6c18982bb029e0eac0bb820300ba15241a180a900a20f8c02986ef0dd62c1c335809508ea2b94105832682ef01dc37886ed064a0c6c4ef89d10b7e01bc4bc414f8196111c2a4834306260c6c15d86490ead02a62a480530de21bac0548615157502a62a480950fb5023e014800c80eb1a3c497406f8ac607ea02ec54906860c6c18982bb0ac21d5c6c280510a92032c2c78abb011e0c9418980750a960174054814f00de068c10c40a98de21bbc2ac8383034205da02ec54b0a92163c55d8077064a0c6c1898025005208743e5805d03f602a409e405d8ab2060c02e8ab2815301dc054454b8a92163c55d80770a8214f4192831b06260e7c1d08559004a07ec10e813d01532adc0f48a9a80eb150429e80750aaa0e7a03ac54b00ea02a42a480770a8214dc3eb40758a5e0c4c0ad854900ee150429b80750faf0f841db40758a92163c2a5832506260edc0068075013e155410e814f00dd0a6614c87d68fcb0f3c1db408f8926023a3efc1fb01051b0637686eb0a6e14bc3ef432180ee0c94190831b06262c8c0f48ace85cb0b9436047d38cf60ba43e987ef0d8108260098208883b01dc31c8051162d085e0d88194841306fc0c5407780ee0c9418982090b52025410c42098412025410b841c8fc706543dacda50f69082619882088fc309cc12a824e8fbf1354358476f835a1dba3eec5a90aa1085e03b80530de21bac19283130432085c2d484010c251f6e02986f10dd60c941898219042e0ff430947d9835a01a23e1c3f70fa1165602986f10dd60fd430940778ab601da269c09515bd05fe0d8819680ef05fc2d68077065a0f0a1b3c02b06e90046008800c866b16ac0ce417f82fe16ac03b832d0413014c0cec55b0aa105fe0bf8b12822f045c0ad417f82fe1f0c03b80511c3505fe0ce868b0de21bb418d8313057605fc19a82090d1e277c2f6899a866b1bb419a85ed0fb226520cec68b06260c6c15d819c84e30d9c2ca419d80a61bbc375866d0f861a2c03b85370a5e014414484d304e206723ecc5ed0fb1104e2098b128fb31a444d547d7932617ae37886eb133a17ac4cb47cb8416298a250c35b02fb190c3c3407786361f2c0be87d9064a1f6c0fc85530a821f0c29784050fae2b742508a6f005e160c03b80a48faf1bbc37880530b3e0c9419081910fae075a3edc7cb02fa1bbc37880530aa616742a087c30a5e1014376853d045629341ed87d7074104f637886eb02791f6637786f100a6154c2cf859d0dda150429e81d107421f6411583db14991f660fa8a4c82fb1f2c52687c30f9605f42ae85410a5e101429e801b07b60d341d387d79b2229ba3eac28f03551f360df87cc82fb15043e1852f0f96101429e839f02fa01bc349cb0d15fa0dec575417d8f961f0c588404b8d261a64025413d827a05f44b8413d827a1bc437589810bda260a3e8c5ad07aa0eda3e6c029034d01be37886eb00de04f44d085eb1349) (ReplayFast.packedGroup 6 0x54414487a682a30c8c188821c807b1cb41d583b110e2251c530872d07560ec44a383f505c628e41918311043e10d429f831f02e205b429c804d010a000400c8017001e075c2398a5514be05c401e815110aa06bc50e4151886a0a6a01ec435053605b40b78a1d035e23ac450894f007a25bc0a8403d82de22844a7803d052121c639683ab05c6292c56b84350a7e0c7c0b8816d0a8614e4191816f009a02145738019002e003c0eb8ac114fe11cc51783a1035e11540a78855007a2282436c57b0a7e05c40b6854314960134042839f15ce003c4b1814e8e5b222429f82e314ba21740b8816b013e00b4191886b10e210fc18f802f03be150c1d3816d10da013439648b78db2388a436c53f086a14c424d8a3d149611fc436837f143521b60b8816f10da22f44b8895e8e5b05c40b58a5d013e21bc191886b10e210fc18f802f03be0edc19785430a721cb41f088a98ab611f2396c31902e205ac04f800106461f4439681fb114b099c3e4488990e210fc558487182e205b418c83230b5a0ebc2d8886f14720224042801903f521be0b8816b06460c44051809f005e08623d1c53f0a62150c29c87a290d705c40b58daa90bb05c40b5884780620fdc04f483b891e0dba3b0cda702f11a560d786548cfb05c40b5816d0006001c33e808485c72aa40b8816b02da2974520804d05c61cb43b0820503ce07d400c8085077a0eac04f802500622ab42688abd15462ad439783390eea1d6c30781e50d2a171a3b0c53f02e205b418c85430646013439681fb07aa16b40428947001e0e840a78aa30e5f2a9c1be8a288e5b05c40b5816d01060224000867d8756027a33cc6810c99172e133865285c705c40b5816d013a028c00083ab01090a6e29f85310a8614e43d1845514e1053e0b8816d02de259c5208019001e053c423883b05c60344067886b10ba1904323886f10e20a6c25582c909d205045518a2915321cb44b78dfb036e19f2171ca41002e29ea0a7ca41002e29ec4b38aa31482006454c8a41001e053c51440ad8282068c056414f82de053c5208019000a0c64191867905c60cec3b9877b0bc619dc02380d9035a06dc0d7817515622a7445285550ada15442d085cb03f50b8e000817102d605bc0a7889102da222452e809d013e000c18c83110896138c06a845511522ab4223824711560b8c39781410592230435482ba8e5f05bc0b5889106221ca43978969137e054c02b850b117e230c30286af0f9519e60b7816b112205b44448003116e0b7c15f86790896138c22a8141155a1ca4222896904a6054c2858667118519e619d877b0cee1b5406c41518a7e14c40b8816b0a8614e41028678829f290400780170032259c001800102d605bc0a88a2b025600ec545811f023a09cc0a78475145604ac545853f063e05b429c832315a6075c02d88e915ce0344248847312b919e604e87a2852305c40b58205013a287213cc56912d905460008003148200640078151007628a20a8ca99063e05ac0b6832312de236447481d7032225e40cd88ef02020a4417182790ec219e40a8497982d605c404e8a1d0256053c52c496d8aaa25b24bac7710e7a0cec069817a92e305c40b781ad007601b450d496f81a2033c22b496d8d02168a4b5c6ad09c9259e00d8a4092c70e041bd8a2e92c30adc35942a385460a740d44959803207d40c74955872600ac1b94201859636120fec1fd062e08024a9c31d062a0a740c681870abe07fa4a8c06b00ca12bc2188094891b0cb41978601084a10120afc027024d0566065815f04a60564178815d091a25420afc0cb05ee057c0ae89518a2611220dcc3cf037125362a6894b835606a4127825305de08d4151826300ed252625a84ad06e907ce0f981ed00ed07ae0f581f100ed251e1fb83b68c330ddc3338618924b20c43b58508920f18dc3b58e0c91eb15e401b868d06ee12bc1d446c384721b0c418868c8df700bc2b986fa91ab15b42d048d18b620ff41db48cf8cee1dea462c1ad008922ee2b2818c91170ea41ba488789de12a2055c4bb096e02aa43fc6130c3b187411c8e0c90e70dcc1bb87598a1a1d62430c013039a0632419c38106711a3601b868c906310bc2844825802606fc3f34813805e15cc10a81aa8fe313cc04a47e783160b4c0c647db8932048a3ebc03706ed1f2e28d84e48c87190c3bd47bb86fa0ce23dcc2ab0b2607823d3c5790f4d1e3609580468d271a4c2c547798a1e14542244759895e03ba39cc3cb070e0252399c29f0de1057e17b81190a32057a384c51d0a3e1872378c23b059a01da377c17102de00a400986ee829f05ac0b7814e8ddf06fc03243838aea0e0a376c3bd06791bae0d781950e661d2207ac16d02de030c07a46c3884a181411c85088d830dec2c4835b0d2736bc3d9468d8af20dca324c4ad0c2b145404a45eb8ade1b6433545bf8d5e094a2dcc003000235f42f1874b06ba011c0cb8475025209cc09145958166003c02e80850b1f0b640a3454b8b660ee22a2c5af0a83159c1e0453d8192124c2224537879a1eea297c2db0bb612a2269c4bf055a04ea263c1b30b161ed40cb441d897e12cc33743c384c609321d6c4bf026d05160a2801701e50e0e01a8382824b0b5c2a885af09510486090800702490e9626883b886530f6c39c432589da13cc22343218116021411e80bc8637))) (q (ReplayFast.packedGroup 6 0x2aa40b68ab500de05c418c832305c207fc0268aa3076628a4112850314ba0af442e8aa70f761dd43ad860f03ca171c2e2829300ae1c5c3d0422582da0ecc5148ab502e20c8c18c82e103fe0134551853f0a86297442e8aa70e5e0e843dd88f90eea183c2e385c509d2089415f89cc87670c8c18c82e103fe07ec07a807f14ba07460b68171009a14fc2a1816f10ba0094193806503a20e7a0d1c1a3015d0b86520817102d605b40268083001e053c4238a5c829f2a8c29f85430e5e0e840a742bd82e205ac10280a3013a0ff40178ab904162a72149c4dd0d2e130a07aca4102e205b418c832301e90a062b1847c82c31554340859c824b1554340859e80eb18e43c4406f824a01bc03a816115520cbc36c8ab5157218841848ab082c30af40374075856a01be0b5853106222af4140806f09ca01d434b8691127901d603a892880df05ac55e8ab5050204942dd83190646058414989290ffe243c48a868f00de24ba149c16b06320c8c34b86911006244448b893d00df1834304806e82c305ac55e8ab5050204942dd831906460b8434b86911006244449e8161052624ca170c16b157a2ad414081250b760c6419189290ffe243c3478161125e249c149c60b0c0e01be0378550850305ac55e8539063212a449d869f12590586102817102d60f8c4b4412582d605c418c85430a720c8c09284a9157a05842738281127624b434e82e112850a06191854302d614e418c812509522af40b08e0d09ce0a4c49487ff0d1e0a04497429382d61a5c3488803127a0a062fd808082c324ac49c8697127d04960b583b3056a049430189350c2212ac2804125856a0ecc0b0816b02da14e40b782930b5e0a042058897100a24d449f860b0249170e0688a7a881705ac2a183231c1a180440087b9126d0a4e15a83b302d614c40b885430646139c49a85010d761adc2d9879b0526102a280cab5157205c4369816d0be61f043db85c10b860ef40f380898112290215ac2b50d710ece0b0816b0a860c8c18883e309560ecc4b084e7157225042f8891910de08721d9c3e302e205ac1d9860312d10ece1f1817102d624fc35089690a7205ac49f880502de225c3698ab502da08141d98ab90c1a0496092812f123602c40678a7a87670f8c0b8816d0bea1f043db85c10b860ef40f383b301122ea2255c6bb05790a0635d828082c305ac0b681710a860c8c46b88df0ffa058447084e71c1a1ee44728697157a1ad4170c6030c0225a20b0c16b02da237c46b816111ca1a5c55e82bd8d6e0ad62d98aa8852700c404e416182d605b455a86451572188455881711082107c11887fd02de220c46f88d7142e058418c853909520c2434588e705c2140414988d30c7a191c47188db09561b42149c2bd05260ad2322c16d02e205ac18c85390c8a2394254896112ce18343058969814629724b3c539063212a42d7816d02d61ff40b78883024a04bc46988db0162034c53d464582d605b446f88d70d761a5c1408abc824b191409249638a860c8c30084e692c316bc35c47b9863214e42a284a88c07150c191860309cd164e2d9855086131a8404042818b5e1ada107c9bf0611037e06f8136809f0a242b985af0db2370433689610962258c140824f0006001c00580cb0186031c0d581a90aa2083c155859300ee383c0278171093636f42ad87b9120e019c1b08e2292c70a242d786d912c215cc3368dc1054e259c4b186b10572143431f8551065e002419884d5035614e4107807692cf15cc36c82890c7a19b24b1c2890cda093431e86b292c30adc4b082d70499257e1e7801b0fca0ee44a38139069925764a480948fbf0c8c18c816d02e21f7a37cc4ed0df1253e278858e9117230c44548ef8a1a126a076c2a501da12e409d4119823214640ad48eb88d211bc04a48e9879a0ee246cce210eb21e2a461c37508460dda1acce3b06b123061dc8421077522fe2d586c70d6d22f600a834a91130e040db86fd0b1221c62f3873e8bff17fc212850886cf0e2c1b347c988aa105a399c3cf076908b6295852d06ee08b41b8464985da063c39987c8864b108419284490c92111a436c5b10775215630d87428f47003c6c0477f8a6e143c1dc472d8ad21c3a171c27d04be093201ec5390a620b8c21a803d09a90a6e2b583890aae168210fc17102da0c642a1853906460f7407ac08902a207ea01ec4c105c61cb41d5803d01ea14e40b681710a7e10d410f804d010a005c239421f88960f8c10f8a3d08fe0a4210fc3e3052205ac0b784750516048207ac17102da03d408fc04d148103d608f84c105c61cb41d883ab01ea00f208fc03d06a61cb41d5853f02e205b42a18a39010a003c1d0814f0f460df450e40f587c60cbc0b8816b02da05bc07a847508fe087c0428a3d005a031c08f421f86a614fc0b5854302de0004001811f147a2a2c00783a1144a0df40a740f586a614fc18f83190a860c8c18880f5043e292400783a11456053c1bf808115d9087e1a9853f0a86087c00b800f0742053c1be8a2108aa0a461af877f0875087e1a9853f0a8602041cf8a4f06f6053a07ac17102da0214523835f0f061e5407a843b08aa28ea0a8c17102da0064042403d807a28e442e8a4a807b00f439683ab07620cbc0b8816d06320c8c04480850032054442e886d03f62bfc2a98dda82a31cb401e8a6907ea) (q (ReplayFast.packedGroup 6 0x1b143be8771067611545ec42d5818e030c06585550ac21bb435f8beb01960b545f844bd8c420dec2a487250d821ecc1f18747097a0eda16ac55b0aaa2fb406380c30da2031c06180070a8e2f6c5f28c2508aa11fc14482d503521d140d681e902f11ca619d8e390d891bb62b085550196031c06186bf17d6156c2aa80cb0a92151c3768c0d14e230546108c1f03620dec38b877d0e920d741ad819708ea0f8c13986730ce20eec1db85110d06122238bc37b0e7a1dc42d28179027e16f62de85888ddb2fb406380c317e61b461bd86d1067611545ea46d18ee635f45ee86c588fe0d7235fcc0317fe2f5c5ef8c0517fa1aee22a86b988fe1a7e1bd8e3c897b0ef409f4133826604dc25e80688d3b12b423944fb8106021c27d81468d37143c3d84699836206bc59a4697891202541f483b68d230eec1db850d09da135a16ec3f30911022e04182dd01151a3e1c081b708ad199e0b681710105069614481a48c93183c3a0464585fa19b22b3c2ed00ed12261e48566845b0fcc244822c8b1f163c043463d85da18f2314c5470c5118f617787a68c770b3c0a346298902252422246158776230430a462585de06aa311c6d90d61186601481a88c270a8409b461185fa13920fbc1f703de01da306c0cb0ebd01ae0e4806a8c170fd41dd88d9076d0a4e14382928c07082c10b4601835e011a2f6c0cb049d175627584f3077116462a48547071e164404a85110c25174e1bd835c8b9f005c07c45cd87d60f241db432589a20e9419283ba85ab15246d7874705a9172e27580948b8f00ac1c983748b870dec10b82c3067516ee0d8837b08ad169e37683b88b3f0df40d784568acf0f4c04a452f83d2308207dc759077503ce0798dcf01f50b561af805106790afe0b482be82c7058c16a42038ad6080a0e8c01303a1149e2b886188a07158c3244501870a1ce20b3c1670d890ace21082b289bf0a7c4a944dd879a1dfa193c00f064d136e2b0873082c315a40b041258ad2049206fc4b901bd130e2d688e8863b158c2e541dd8ac2007c2388e0683b7077418e81da895716bc45b41c78ad2071a1d2c5b30749038627480e0846300cc1184225818e08920a9c2f302a5046617b8118891b146c246441f8ad62552205c55f12b102ae19580aa8653157419443b3819611121d6c2ad07590cde27c852e861315943d542eb87020cea164c2a9026d0b1616d82bd89ea12a215ac32d1bcd06262b1826d03110ace21187348563118c22280031c0d0a4e063824e84b30c143a642318aee1f52112c28b049d067e2a68547078a0d340cdc423076d054e357814b8a2213920a1c5750fad05062bb867081eb195c2a840cf83360862057c5a9033901be2b3870e807701bc45f830900de00ec044c5a9115100ee298831109ca00ea03ac48f0891014e1fe886c8077014c03a8abd011202bc01d856f02e205ac52e80a3056603d448b89ad019e26fc285873702a503d655c85310a86082c15e814b1539033e55c8543064615dc2b48a9d0a12082c02b89a8815f022407a8323062217a40a1403b80de16dc18f816b064605bc49488b913ba142c17580cf13b208c420f81530e6e26fc2d380af0c4a18a401c803b0bda15ec4ad8995033e077a067c16d11ee01bc2db80cf12ee17544ed84e905920502067c16d11ee01bc2db80cf058a174c12c89da8113014c037855b044a014c55e82b1011201bc2ad8292811301bc2ad816d0b6e20b448285510112283412cc4e902831afc3f6825902810226037816d02e217342e7808885271a6c112c06f102a0a4c2a8405380de156c55e8225056a1a640294309865e2aa2029c81700a60b862d4847c857f08c420f852680a72a7419183111572086402942b58d3e2af2112c06f0ab60894149c5ad15510896554832f1bc505462d683d50771033e0f3817102da022203ac319157a05c406782e1063e0c8c188815100e9033e0b68abd02e205bc426883f10ca21f4348887b019e191c13485c310e9033e0b78171107e05b4426885f04a2033c0618a7a82a3032c3ab8647088d03d62b78ab880df05b4520817100de079c55a81e905262a62037ca4106320c8c11281fb00de0ef40a8406f86320c8c11281fb1482054418c8323044a07ec07a81710a7201bc2548abd056a0afc170c2e10d2e1a3c43442e190ce1a7444042bf85be14c418882bf09c90b7e2a18539065e0cac1ee42bf8ade158c2a885b115510ad655e8539063212a407a817110ca21ec348887d0ac6099c6e8865b0c9901be1128319064607ec03782b5155203d40b887f9156a16cc1dd896310f20afc55c862101022ac215fc5b301ea05c43fc860b1b7901be1128a4106320c8c0fd80f500de006429f817102da150c554804d14ba2a8c42e81d10e5e0e84431406f80de140c34580f502da05c40b782df057e20d216fc06f0a061a2c52080f502da05c455485b3009a1ae41dd8aa312c60b7c15fc4df057e0b840a042df95520cbc16f85030d1605c40b6884f0612130c3d0813102aa040c080884b0cce2112184cab502e205b426e84db10a6171c42487bd0c760c243a38851066e2ac2112c0f502da01bc0b8885710b2210c281822509be0afc0a0868b05c31ca431184c2844b05c418c853909522af434b885a81eb08941de80f4844b05b455a8171044a079c0f48a9914820a4e00c8082844b) (ReplayFast.packedGroup 6 0x2eb435d8b9280b311542d3805100b112f625e83ba830f077c0c345c58dea05ea189c3bd062504fe1bd87870ef60d6c028813e877f11742214341877a0d020ecc56306a60762148c2410b89016623f829100b20efa2fac25502f517ce1bd8b668b8b069c0d5829f03c116f61c081b70ca911ae033806506f206b432a43978c9217121a0c3bb06270f8c3e3417588d605d216ac85501b105d61cb88bc81b7032c16a80db03b205d42aa85611aaa031c0618d2318b62df464e8d410982355a0bac0db018e030c1a085550ac2156c0ba41d985aa036c06380c3019607641a085f30aaa15842ad831318c22e046548d5d1a8e357c0db837f08a2178c313873f0ee61ecc37e85bd067117ce06180c705aa036c0ec83410aaa15842ad85f50be62d1c6198cab192e32b40db837f08aa17de0f480548be717dc2f98c6318b231940db837f0e2e1df436245f38b8217cc6a445f7967e2e0c35d8b748beb31346428b650b8234622f9c37f08a217ae0be86c48b830df4250c4550e510f76259813486831614294852d0a5616541ac8341073e154c1ee43598166001c00185c083b3036c06380c301960f8c0ec85550ac2156c0ba8313170231841ac8ca888130df41ad43599aba0dfc25084508627032c69541d98ab607641f180db018e030c2aa856102ea17ac1ac831318e90d661ac8c6518c631640db822f0e2e1df21acc47f081235241be845506b117ae59c8b8316ea0dec3e4440988a205f4117431386fa1f2461941d987c6036c06380c30aaa15842ad817516ca34642048455189905d60038003016605d404e851d02b60c2c18781fb09f505d6059800700060c4c21083dd0a6605d41cf821504220c9c0ec80688b830c9c164c2c900d10c4e05980030eaa01720bac5290a6a101206dc0cb01b605d46754133826601920bac0db0626031c06180cb0a9205d43f283bb076e0ef425e855519be31045aa837d06721dcc67f8c7b0bc6114225ec00707a505d606d8313019605d42b08cde82eb030c06585550ab612f40ba8c40897b032c1f180c30a9217042fa84bc8b8333fc1bd835b0efa1cf4680870516a905d606583e30aaa15240ba84bd87720ef43e38cfe82eb032c2ad80c707c60ff42aa8d0307f605d405985c1196632d45a481b70979170667f837b06b61df4381845116a910261be841684b317dc12c821682eb032c00183ab09ae13c404240db8ac2036c0ba8cda87a702cc2c28513013d05d606d83130b8218e42a483b707920f4c1dd867d018e030c06580070a8e17cc20484cf091205d434185eb0cda1b740a9815b07860b8c052809f046e01da2f5c0c7000e0a24142815b0e420292204c00709ae17ac28984088be7155467645eb994e317c2608b7e8b8318e406d83130aaa156c1fe8ced07c6031c0618cf30b8230c46518ca508aa18840f485eb111217d45a245c18aaa33b42e0855b19dd17061fe83e3018617045a885f50be6115461e45f399e217ae31085ea8b83130462e862103d22222260c455036b06dc0b3c12b07020bac321804681b7158418980c702ce036c63a86390a920edc1e480db036a0ef42ad856119ce05d42608ce28b0b001c36044c183d21304362877d0f6e17143108ce4898307a4003800306f20dfc67286210b8a1efc6cf8b4f02f202cc3ec41b58ac2155467040db8a920edc1e483bd0776130431c855b018e06d41bd813f0ee635f4362858518fe0dec1de813f0ee635f436287750c1e19f431c80c7018610ec2678489093a036c61a862103d2171206dc37b027e1dcc6be86c50ef619dc3ba860f0bce031c22a80db190116160ba843b818e320a0dac55508ee1554061847f077e115462141758ab6155408dc5490a8e1b6430e84aa81b7188439285c50b8216140da81750236036a1dfc33d0f2210ea0b3c55b0ac2155406181671876031c0618ce118ea0ff41f18639045e1df43c087030f6e0c146728ce708a22d3c2fa8ce30c4217cc36983be88a30dfc20dc1b70f190efe2a483b90d620ef4386422f88fe0d7a0b3c0c7018608bc22a8c2d045e10e42288455089a0ff41f186390ab615540618c43188e31141af877d0ee204fc1bd87830e3e1e0418285a50e2e0efc0db86210b0a17cc373816702c60422117c3fd07c618e42ad8555018e15242d3822f083632e223dc2b7078508be2aa8357045e11de0638c7c86af031c640422f86f6188419d87731afa179c11783570e4a161470485f308ee11ec0da87d28b4f11fc148c35f05221df426087710b4d0c4e0658cc3062632fa2fac3ab099216522f5c54907720ef419e87730eea08bc30785ea8627158431c8313197917ae2f9873b0b810c4e2ad8555018e030c00385490a8e1afc6448a85185e322c647837b08aa0cec3b98777045e1e5436883bb076e1304267848908761a0c23a86710cd617ac14286d3191a056c31083130be91b461bd83e3082d1afe06380c3000e152423f86d10efa1e0435f87710b4a0c1422a8c4f18a231541bd86ed07760edc26783bd0f762cec360c0b30d823642376c0c3000e151c1f183fd18a638243928205035a069c1058c4a8da311fc00386c506be0df41bd83e316ce34cc1dd8d910166133c360c2fb013d1afe2a4877d0f061dc43ca843b0982169a17dc2fb02b50b5635f82d50ac2303a35fc0cb17e20b5406380c30aaa2fb45ee8c1906f6))))) (q (q (q (ReplayFast.packedGroup 6 0x194c32685d503690c9e36685dc85230a44315847a85ab1b1c32941558aea05520dac4b708e5059e37a817882ab032c0aa816703d206d406d800b0aa216cc2d8800705aa18e4681877f04160fdc42e85190c920dcc1bb8677095e12241da8cff09ae1a0427784eb0c950b560b380db036a0b5407f815503d2002c2a885b30b62001c3db80cd17f2343468283f7041611541b9864906f234245d98055064e06bc5ae4167836a036c00585510b6616c419982d501fe0e5c31c8cd30efe0a240b3439781b606d416a80ff001615442d985b106663364144816717f10b5600585510b661f1c35f41b5819606d20e2c39702f106d667a85750c7233f40aa81b501b607a45f786ed08aa033439080ff0666002c0038dc719f6082c5d4864919ee1a041c783270cfa2d4c12a812b05aa1c520dac72119a233d43aa85e901b60ad42bc81550b6e001c2da86ed08aa07a45f78289155206a40e281ad16a601540da83790cd633da3aac63901b60ad467d85af19f91d0628b84e48e031a043de864d09ea11ca350c37301f60dda335c24906e516162a686810cd61a8432643938eaa19aa124c68102c2168c121872682ab15d40aa41c1818630e20c5c6750e01059e3d3800703520fdc28c821306e6056c27288470cda01842cd81c082ab1eac0c5815502ce0e4a104c4f706410706003837311ea14d4296854308521d041da85b309ad059e06d800b0b26059c0dfc63919b1059e00580db0b26001c0018209049218e43db8b5d0876342422a8167119e0baa0b3c0db0006059a0ddc5350a5a10a426b83b4831705541c98cc1037e16dc06d800700060ccc2c28209031606b40e081bb120e031c3dc8b47195611541c082eb0ee6179c3928007195e11ec5f046d78c7232c22c2c1bf018e32420dfc1bf0dd9104e31c8c6684131bbc10441678256059c3b780d883cb188420941bf88aa16dc06d800700060ccc668818b035a07040df8cf702ce2d4a0aac39303ca16143e441318dae055409887f28f93036c00585510b661f1e31c843a8f770ef41da458583ca1eac1c980db0b0a1eea3dfc0c3188d1ef6340865081f721741fb80fb128d1eee00586390aa216cc3db458581b6121400586390aa216cc6868639001615442d980ff000e000c10588a5035a2fe45d9819507ee14643a883730b0a189c1bc878d16b91ee606380c3186507963d581e507251ede0618c488eb704ac12a80d883cb036c00580030c722aa467e8dc7114a099c67d81ad031e082c0ca81e70e9a2ea43ad81e5055e3744171828503d5190e1c081b305d6190c3c647b1818630da3d5ccc10726036c00586390b26332a3d0c6391a6d1b4631c8d2e872715d41c944858b621b42124c007000607040d4824903190e4e24280cb072633d42db80db001633fc2c9800304ce1e46340818f058b1944162864c8cfb194432686c908e50e4e0658cc2864f001c2e38393064d082641287cd037e08240d4818d04660bd415180768a4f1a0433544f989f20f8223dc401042a149c409418b831a062c3f381a9034e0a8c11981ff05ea087c0f5432788f60c9a305c5b10c151216065867d0aea032c31b80db001615442d88d0301b6032c06680070006330c2428aad19a60a240d4826704d637440c7863d0de11216310800304161dfc5d588a5090a06b43f18588890b1afc07f800706f20e041ba848506b22d5206dc79101b607643cdc0c718ed1e5606380c318591e4606d80c718f21ce45ee4789818e31c23c1c5551a251dfe0658bf081b7036c06581d919d62fc439c86368eef0e043c6477190e21c923afc095027a1184221441b8702106a368c0070c160fd434bc03d07750ffe1ff83ef0129146624a83ff06ed11ee25983588723146404f42dd86f2015206dc2dd0722036c36843918e72036c2ad8bf485bb036c2ad81d919dd036e2b180db19821a5c22a80db05ba15545f7847b19ee033426081e901fe151c0038b5319a20e440d8875e88f7036c660869701b6155467b8bef08aa0b7406680ff09821dc20e2c2890f4e06a4109820d038a11ec03b47718a8e001c5a981e907220a240d481ad0ebf2ea402a837906b10b760ec8ce881b7158c06d873917ce036c39c8b890d2e036c31c85b700061f7c39c85490a8e001c5fc855505ba2fcc1c884c11659036e06d81d9174d1ce62a48547000e1ce234bc5630d2d1cde0618c3c8d2f030c39b42dd85ba133c26486968e6f1dc43bb85b706661524376875f186e311c0f487370c3a30e239bca7b0a921cdc5ea461d8362082c30e477783b230f23b8c0c30aaa310a148c401042a1bec3b8829101411dc620082150df602843b0c06106e50b761dd82dd07710e46242839106e91ce64a383f710ba1ce23a0c3bb0e820eda3afc00700060fd430583b70a72150c3ef83e08eab19c417c87ca8e830eac346875902850e3e1c7873b890a0dd239cc87307751cde4a383f70d1a03ec0a1473586fe04ac0d980468e6306cc0ca472f818e31d235fc0cb0d7d1c860638c788e1b188412c46ed818630fa31bc0cb19e9046e255811b0c5a18da373c37b0d891b462ad8cf88c0304ac30046c18aaa33da2d3c5630ac232f20ecc5a703b219da35fc0c718f5147628e815a8cfb030c620467781962eaa2d3c5a703b215845d24649836218763b082168b4f030c0ec85a7018e2e6a2d3c55503b2) (q (ReplayFast.packedGroup 6 0xc4619683c085bf095411242b58002381a140c7530331087e0b8816d001e02120fdc46307c1026e1e6809a83f30d1c22341e78ada1c3a0e8c56f0cda17ec2ce416b82d626ec081891c82d70414080893080ff0cb46e2403b86660c642a1853906460c4403f81ff03f20f7c2e885d90bb60cbc0b581e703f60eac01d81d1001a0aec0c2824f0b26199435841d1800600ec197831f06320c8c18882bb0496164c0c6856903a107ee18c832300fe07fc2e885390a860ccc34b83de83cf05ac191831900fe07fc2eb85d90ba214e42a1833307be0cbc191831903f207fc199853f0a86079c0b083a106d61f120f3c001065e0c8c18c81f9114a0c7c19181d19bc6077a0b5c5390a860ccc03f83df06320c8c0fc86ef02d505be1978d8082d705c40b58323062228e44358025013a0ff410c407f866601fc0b781f5043e0b7c0fd81e7007a0ccc0fa821f03a2168415a83bb0a62150c006802b050210322d0c0e5019636f41338669049d079e0b781e7066607d410f81fb05be01fc18f83230ac6229408a81de88d700ec18c831105750ad602c8a7083cf05bc19981f5043e07ec2b181e683f70c6418883af0b660aec01d41e782de07d416f8de282df01fc1de8319064607ec1ea85d10bb2175c0f38ac3056a05bc0128a6c82df05c40b7846a856b2b0c2d082b514660ccc29f854307422bec1be8655035a06dc46a8b0a8b4328cc561831f0646075c56d869506f20e041be8b0b0b422bea3edc0350fb5213e11d81de909b0bcc15d42a987160e240ef4079855201e20dec1bd04b61ede3db818d0a8e06a4003824e909714d41d348478aae168a422c4710ac21942421c2670ac619423dfc0cb05e21efa259c4b3026d16862b585a0908300843eb86f1031d080614482010c1906962bb81a4907f15dc144882c906b099c306482d835208d40d54567910e159c254482585a20aea40bc2a50bd912ce25984b90889022628480891c19205625684f5012913de3e3815b02ba00b409140e389ee0b640a380e3001920162a3854d0bb9200e11e81f890030cbc006450384ce140a3ffc38b03b9159e23084468227044c006429d853a159a3fec54f001600244a547f9841606523f9c6c70b5622fc359851109d6135212ec27d04ba093a094c6270e8e011c19d8129089603e2147c28f006606a23f8c3650366366c3bb47e9851225323f3c56b0aa11f8e275851101291f7e0d78da8817702ec0e9839b00d91f664ae840c8faf008445d47d58196111a3b5c5d50ed51f4e21286050f511f3627684d88f9703b409047c9851215dc33947c7818e056a3dfc2f704a5147604e851d01411ee621985088f6f000c12740e781ce051a3cdc0070002099c12785038a0609423cac703035e25d40234789800e111400085610e411dd623184448ed712b430a46238b5e188a3acc4eb095a143404a47218e42381a3aac42f0bb91cde3ac83cb012e0eea390c3510eb2111a386ce07069a12b43f846ed871a1dac2ce46e9879e0d32350c20b0cf307a432443c18ad60f020c1c55b030502a61be80a8849315a412442918ae20a420ddc42303750afe37482be82c71b8c0b14203806a080a2c9c32f0b250c962d9832480d700a4035461f8dca1fa230cc5550cf1084e2bb82128877155421d447b805e11ea28cc0310a310e3e2b5838e8563158415844dd8b5a13722e6c5b10b99171e2b585c68c1f0cbc6c645858aaa1612301c32d1b19170e1218906894b16ac2ad82b488ef08ec16dc2db03fd105e36386b086af0b0c17542598362059a0f5c3f51c4107962d983c0839315b40e4861883ab0fdc01886a0836b0fdc252405980b206d439041c18d8e37920dac05903821e240f5879b0f2a11540ea85b301b6002c00184350666371c08a835708ee0dec20b833b07c61dcc3ba83b70bce183c1de81e5018e1e5406681b518fd07060f580590f361e5422a81d50b66036c0058dc71bc604541ab84770382031c63941c18416170a0dac267030716cc0da405980b2070437686bb038201640ea82590b5e1bb425083790b8203342d5854d01fe036c21a833319ee2d4c0b086810eaa168c12f818284b3070402c82590d761bb212cc0db00b2002c08a8cf6838307ac674805983aa036c00580030b66096402c837b0d761b9c35c877d0896371c2d287bf03821ec4061831d114a1b1c0d687251889070635d800b01b607546f181c11b8e1efc37387870bc33694301405984b207542d980db0016045402c87b684b3036c00581d50b6607ac39b84551b8e04546f18cf1199e33b43218b510f8e32fc3dc833d077a0edc1f1820b0c92096438681e70c3e178467747c7954e036c00181cd174d1ee63b9874b0c051ede0618c428307074c0c184e68f571b74359477f86f606c402d412d831a063c0d681e7025a0652109c28d042606aa3b7c3790d891d5634087bd0e0212d429d86f582c2168c366c24309cd1afe2d6808088771a0432541d583d6036c00580c7018618e4679843b0f6e1aec2e084a11a122d741bc856901021a040b085a3048607540c18cfd0cef16b42d884e68307001c001853b0866060a335c5b108f918ae36385dc83d715d431c80db001615440f585ab0b5a33f22fac73d0be907ae31c81551a16036c005855102aa16cc67c41cd84ce22940c781cd03d60ae41428dd0872f099c20541b58d8e) (ReplayFast.packedGroup 6 0x1834144857710a9217e2f680e50766054e32081528b9f1b64426451b806a0cb414583230aea146c2a8428d851a09fe13f807689e3097c13180768293144c27b40b184d20944233807b0162173c27881488ec3123c1f983e90aea02543b084b706ea001c2914677806214e205bc025014202dc05c867690bb0cbc648484984be09f4127478b80621e2a1fcc52d0b620fe217ac0250166147213bc77b1b3e1dcc3a5819704eb1f840bd422986f61c92067c23505ea033a107c0370af2069a02bc1b306fe11fc362805b0efa09dc13a87030e7a169402286fd02f6162411480570582083a101c38904050d061d285b309a20d0217dc09f05f60282386c5610e191fd60d781b718ad1cde45a810711350d560818105124105a61aa873682cb05a40b28848807f0cac19685f3007e1d645bc403f807e01043fa485b9a36216631c8d20882f0cac19684170be50fe61fc887e90af1a0c04a45f38ebe17cc1c0837d1a4d1d7e5b08d1d0366343a3a9cb410ea62cea20bc4170ebe2dca20bc1af03622e1a1ffc6a9110d0e0e296853b0935023e2d987e50dd23684211808e85ab156c16a426584ca1eb2103c1b10b89054e6c286710cde15bc0a941f98002143c28980a483af1a042a4854d02c2168c12181d683d716ac20b40c9870612642ba87db0a7a03240fc820707fe07aa42ac8511b090d1e1f4834689bb137429883ed0a6d214e338866d05e61d02428c82d03560a8c20645278186007c2b2826584ca068e293824e810f08a40d14085810a253c04348418a8e1942418ce0702c210ac2984799822a15442ba83a68e43151c338863f049d16461bd85818f32174a116c3ed076d080e2ab837506e61c842ab85c683d700d44a4888b118616040648203040e07ac0da822d098a164201ec56108c60d2401e8e06902f36841e788158a920eda143c0c7050d1ff6195801500c51fa601685828fcf09a412742138aee00bc109882d00ed1f8e017821282830a240a0427b819600ea0dec27b03791dc61bb871b0ee11f6e00180010f0b15d42478449088a181e1bb88c30a1e13ac4a480948a3715d41bb86730a360bcc303896a8edb15d424c828b0ce2134c3ed44e79c1a151427346e185de0eaa14ec2cb053918b628784210129171e28a86548a43155c00a85c70a420b9c20f84ad09e61454390809489eb1a043de84f50c9916be19687e68a4f0bb40c7818d053e0eaa25cc5690a4d0cfe19f8594892f125c1f98370811f16cc298833f099e0ee2035c32b07320054290806b011d12ce25984b90c26205a291c447088a1314241809488db09a42ad86c708da194a04dc1510fa2143c1ea801b013615741598099096a148c04a41778af205da255c6d90b5e12ac43f862d0f0905f60be80468107020c1bd876c81071b8467640498092020a3ccc4750f320cea038c37d035e01c2248c1b102f501466d7874706b6014419c41f98922112401a81f88fbb1114262809682270bfc08945f184860a7c03b41a3834602322cbc2430b2e0222264c5b30991142e176824e8263142c2f881308c130bf430482188fb3117c266c56109991f162578094807700ec6e5457f855601da274c4670afd09c60b284e904e20382389c2430b3220c2181c68701290c063898ba0855b0ab425f8dc88227147c0ad410f821e044a056c303060202b216cc4f30852025202ec00f00ba0b6404241018f8a0404451810711390406080810312ad1f16486888d020a242a3cdc1ab105a1e261518253081b0b2c1778076850f15b401982870aaa103433385508c4b18941d544c38a6e1574261813901351dc66d085d10e651dae0db87710e09176e23185da8ec312ec21180948ebf34fc0db8d148eb306c45b6837b16dd1d4e0d88b3c8be72d8c2f98b608e6f325465083811689132626483b88e2707a45d741438af2050c461850f01290ffe28784eb08b60ffc04a81390e251a6e0ec8550840715ac2c0849104061a6a390c421072a0d3234dc4450d361122386c4630cc911ae1ff846b0ec2027a378c5b303a91bbe1be87288ccb19942224697800e028234acda3032918f600285508a07094c127863d059601da01dc03b0a0519a601d879a8ccf00ec3fe466580761c8232ac03b0e1918a601d88148c2b00ec3b5460b807618522edc03b0f11176601d87e28ba300ec3ac429d80760a722e5c03b108116fe01d87368b4300ec3f4459180761f620e6c03b0399150e01d875e87ff00ec1ff432580760c92244c03b091114fe01d85908a7300ec30541f7807607da298c03b11d5140601d895e83e700ec0f9446b80762542206c03b12990eae01d86f086d700ec280404b8076012a101c03b040504f601d813c81df00ec07740978076025a074c03b01d104e601d813886c700ec70c41118076044204ac03b012901de01d807683f300ec2a383770a1e230c22286290b95037e01d834701be07e21a3c3c5076d072601d803106e2037e3ac83ba80d70724035810f0542037a191c28b04a5087e19585611bc507e62b58dbe8343151c1b1834c82e315940d0416d8aba1f720a7c34f11e1047e00a816e807700ec0b8816d023e2aa201ec00303f100ee5208aa9007a2a8c01d821f0cce053c42e8a5c863f119c134865286331f2414485be807b2aa418c85b3007a0ee20e0c55b03810c6601e846a843f003c10f803b0ccd))) (q (ReplayFast.packedGroup 6 0x304a01fc09f080600fa038c68500ed01a612287b880bf0c5c10c40418b4a161a01fc3f101290026363855b0b56192c02f8009007e08fc02085510b1a17fa020c2d500be00fc11f855b0d8e192c153800905a601dc03882f1008210cc034858d011101a601f82d500be08fc2ad86c70c960a9c169807700e20bc402082f30b5601a4048843b0f71010636385ab05aa017c169855b0c960a9c01f823f00ee01a402040718b561b1c3d5406985fa0bbc359404180be00fc2eb85ab076e0102025c4210c5a0d8c0f5403f8d8e16ac2ad85dd05aa017c169864b054e1a0c025803f00ee1b7415c86b280970f1c1e88095099e219201fc05f046608f42ad86c70c961a0c2d585dd007e0f641eb80950db607ac31685130083028c5f7403f8ab616ac00485510ab61b1c32585ab0bba197402f81ef0012156c363864b0b560ecc2a881070205002616a805f05a6156c363864b04aa16ac2db854f065e0014196832b0016002419880870096039c020847501d20c3c11f81ef03da08cc11d823d0bba069c034824704d20ef408384d303d6048c089851d0c46088401f80f700e2038408040f58a6614ec1ef40e9854e01dc14e82f30ce5039e2d586b70d66144426a853509da177436c80d1847e1422025c0e908521d52020c6c705aa156c32582a700be0cc40048005065e0b4c2d5804105e207cc08881f700ee200c11f824704d201a42ee84d301a2147c32c84f68083021c36382d50ab6192c153805f05a616ac43480410bba08fc15c807680830a9c0828ddf06620024005832b000a0cbc2a782d3020e07ac02582f3034e07cc123880300d2134c08e80f501ce0102083c4ed09aa14b41ef4105857207da025c2fd0095040640e881b1032202c3fb88210a0a127c27085ef057d03de004854f034e208c417882b101e20242f78416811b0c0c284405f8ab61b1c32585ab0382177c215805f065e0cc404680d10a3e03dc37c885681ef02340e0805f065e0cc406882ff0a3e16ac2ad86c70bbe1234325800905aa0a9c165807704720914050815c81a307ac2768dd4811b156c363864b038216ac2ef842b00be0344004800b05aa040407b808c820316ac363812701ef196c12386b281a312c406884ed0a1a0252046c2d50ab61b1c32582a7038216ac2ef805f01ee03d404640f7866216ac36380f702021acc0af8009014a027c11b840c82030cbc27683310a22135207bc00903d622fc24682cb05e6029404f823700ed03d6198832d096223bc068c65903d5023602f832d065e07042d5855b0d8e177c215808d080e0342074c4bb073d034602f83310012002c195832d000a0cbc0e085ab0ab61b1c2ef842b077a0b5412a864b04c609a418e82530572199c1d684f10c62090c11c824509f601941ef80f709da010401f807101a2039c070c16901c220a2073c80d1022064c40340e186560cb40b48437104d034640e881b086e207a01fc32d06560014004806501ee040401f816b0ff500fe196803e80830cb419580050012019407b885d020201043fd803f810600fa020c32d065603dc0b580410be61d645b8408d80be153c36d8672810f1b1c21d405f8d8e10ec0e080f503d613b416a86c70b561acc16580870ab6177c215864b0b6e1a2c19a80e70c5a02546f180890b2e15d432f865d09fe144c2678223047209140518269063a092c31d813d01d2017c5ee80e1089e114c04680d1020e233446588c7107a1b8c08241078e6e1b8c098810702c620e420a88ac826320dc44c8893020b1054138408d829e0d0c08381051105017e051868b1866038402f814f08fe30f202fc42b0d16138c0468525093e128c253861f00bd023604a84ff02620ccc04640e181c20d5444a8107115d04c6080839f00da1d4c3fa8bd6811b023443384e309c2239408388f2811b11643cb879d0e461fbc33f87ed0d7a04c409b808d12120b94479413792e6041c4894131930e023448040f58ab61b1c32585ab0ab603d2043c5ab0ab6021c2a84071990e324c64f8c9900e22d22043c5ab0ab61b1c32580870243195c359408785aa09a404341038cae07aa043c2d50596156c363864b0b56177c0988475038210ac153808709da1abc31d83b3048e092c15c8077048608e4122813d029204840af80a302062f8c23a8101020e04144478de302c9040e23a81490766156c363864b0b6e1a2c09b83430206025427f84cf18c20a5c39b88af107222b445986e3082a127c138429781a20d52081c49d0976040a0afc4ed0a1e37ba09ec4d3097e0eb40af8513012904de1d98149014604845f141038206041c08288931122220c09b889882070d0c09e850702061cdc45588ad11661b8c2088270827b247c48e8923026f141420886e504e104c60e085ab0ab61b1c2ef842b0c960b5415385b710d2021c27680e70c5a04f404a85110a26143426786b30c760cd42c68de30112165c32f822304720914051868b049603a409b80e118c20a5c068890311da23f447888dd05d20d3c0984297914e22c4451816583263032073c55b0d8e1a0c32540e193fa05944ff898512ca269c46488ff0dca0b1c14b82e90ed20382043c5ab0ab603d40f5405f93d2261c465879901ce017c01c8901010e21da434c26905a9219e27184e11201219636d81ea90c71d7c5bc81b116d920ee2ba883a90bf0a2c249885e90ab) (q (ReplayFast.packedGroup 6 0x1d443d9877d06ca162c36282730cea36dc65f42938192330c31c8ccb0072089414582691b8207246648cbf04160dfc14980fb19820f8c66387d11741054e2c98cc08193032465d8855005e2f9a064c0c9197e0dfc0d9815308ea124c385805b18e21df413987030bda1cd41348c3682a7032c22483b30896103463882250516054a208c20b0525032606580390286123c0648cbb076631c4225840d89d21dd461b86431979102e5d08203164d101e41f8577051206ac3c4824e85930ee446084f88217065c3a886270c6a042a033c2c900cd101621e869c8807030c28580c304a10ffe28687c487d711741f643e9888e1854224429386fe1e4c3984033851215dc019829310a21b7a1c2c2890fcd0d462b084691b410d1e1c283e9068e0fac1a843f985a20bb415d43ed8a46132c22343c78036021202fc2ef00be0aea15ec2d105790d562b0846309b6025c1a4434d88ca0d541e380850862109c40a834c86ab116c22f80e50c161ccc04b83518a920d321a5c34b06a2108c1aa429d87da0a721fac2c70b050fae00083b70a9a0dca1efc4b5095e0eca1ebc4c50fb10f462d883b707720fac122419b8882066a16bc84105ae192a0adc7bf02b503ee31080fa878f116c12242d785ae12a21d6c46308850dbe2ba876107250c6e000865485a72f2c0f48bb4847b08ec37941a18342006c40041b7812a175429140fb8e621ed41d640358b660d1c018840f07ee07544a380fb034e14343f28547006a1c7405f419b8006036c703416982d216fc01e408f8ac2006c04740bf85f602fc3cf830f0f1d058e1e885ad05a60edc1f4824481d7066c1a440d5928e13b42074035806a0fdc0b183c5036e0dc2069c44b019a095406a80d30ca2194c26980eb110906de2438094828715dc03a848f02861112088c8630ebe0f5c0db8d3881bf0fd42d883df10da0c6c3e880df086a08f42b8869109ae0dbc1e381110b5d0fc631c8ce687bf037c31c823d0cee2e421edc5990b85049e12982cb049d037e06f85b1087d037e093867701be307a1e3c51107f1037e0938539005619dc59980df0b6215c41fa83b7077a0e0441987730e96179c1e381270eba14e21e3c7310c2e0eb2122c4cb0489037e33b80df078e0f6c1e68c1087a30f441ef43c787e216c41fa848510da0edc26584c5078e0254240844487e30fd42b885b10f4a21b41db85d509960f7e1e3809481bf037c093c3f50b620edc24283f50ae2123c1b7842910da132c093852281bf0fd443683db09da08f42b884d70a220fe406f8cde87b70fd42d883b6847b0fd411e43d7835e1d7a1d6c1b30b110ad60d7817a847b16c419783b70a8a08f40e640df87ea0e242ab80df056a1c6206fc5b107ea037a02ec0b300b9042e3c6812b06f21d94085439f879a13741a8439184d209420abc6cb0c9904ee11d857e8083382431080410f81014e468805307fa13b409d815709ad0e1e0658bbd06cf18e45df436381960c921aac0db0a920d8c20283550fba111a1b1c0db0ef10d562ea84b50129050e01b8142869f367c6d280db036209d613a817e8687080c191c4790e150c660db837f0d261c2a184c201087a1f2418c884c860709cc0b342ff80522152104c4f104110bf62ad8bae85ef111422485690662155404084b902961a0422e85fb0bb20e6c2ce42f58c722f3a086c47f02190bc60078800826f1f840cb407b8ab6032c134807b09d2119c2f68251026e198432742e981b6151c172c79b049d04ee01680a481bb0a9406e813a85b312bc24d4241861e090216ac3d511a10a8606d82a1054a093a13fc547051200dc41680db0a060a8c127420989fa09fc12741a181b6001c00183cf1b42052416a83b505ce06844a4838507ee0fcc104809485ab036c00385010a9a0ec43b842d391820ee41e88094858f036c6d081490fca0afe2ea84b5053b0fec04a42978ad23312148c45d0906110a138c5b30ded09b61c3848106e909760d987f881b7158406d424b879e2342124c73f0bc61e32120c2410a3907661c3873a81b709240ec873901b633720ecc0db03b2336a124c0db17d5027600380b305ea0bc404e4247800e0ddc1c882fa810f021c6054245898a02520a5c681097219c417c814a847b15c419680ae839f040c0e781cb00ed045e17b8116846f042c3a78198828713ac4a481428347068c12842338d0215542b481250b4610bc1d04223806e15e400a83670716088611085c706e50886159871a840706dc0bd41d18a9207420fac7f3001107b62aa870081d303a42f641cd8ade12aa0e4c0c70ed9069e1fb81c88227158c08941938aaa09220bec0c70a35050e01b814282d715942e540c5805e0a42058c0c5016105a623184cc82cb155427a4163806a125a0afc00b0d350576197866a82b3030c12e414f84d221120a4c01b0dd1051e2aa87bc827b10043c5413785a20ffa098c4ed0c59049e25a82d8823b031c19140f18aea1462056c0ad01e1044e00c81cc82230e3429f41078d02155432582d70f79041633885170cd9040e13686cf0c3102661ed81f50132102a080c6c3041d02660b880210aca02641848647045617942d4871281ef0dfc0d9817d0e1503a6013802d076605643e540e7800e000c2b5820281c30d342b4883102c21a0429686cd108d028e1c185d081232e2c0f48b8e81130c5c0a340878416) (ReplayFast.packedGroup 6 0x112c31c800919f901ce0068577051e31e401c855b0d02019e2d1837901da1ca200fc039001a12940e7400d8072073c00f800d02262ea2006c039039e0034195801f0aca371c67d8cd100ce00840608267085a08ec0ef82e3055e082c096406780722d4c03981cf003e00341958067187e33442b28dc719f61fe43a88ba90c4e36bc5f7811502e2008406080e103960de41c4878d008a33a463c80a706ba0d6c3f4847507c61a5c30484b882e3003400f8099175101ce0398cfd0c7200e2060c00d003e099c3eb407399a206cc67b801f001a06b40b880210aca0cac2b482991b8e0494070842f047e139a033c00d003e149c3d6401f801a15846688cc100e633dc0d8801f0072030463c815919d2019c1bc86c50efa1e1c39e8da503a705e407cc1e3042d019e060800d003e158407c80151c0e11a45f7802500ce02cc5d44159802a15d4087c38b0056056207cc0c118f23344660807319ee06c400f800d0072030c0ee87ff0fce0de46748273021d030600687fd003d01ce2b4800d0aae0cac2a8801f0732030400a80390d0220c40b088470a5a090c2e484e7039d007e66080f918f201cc67b8b53001a334401c801f187e074c67480f788fe03da0e9c039039e00342b0832b0aea154466885ab00fe33e43508cfa839315d4001800702b308841ba410f88fe016a039c0f918f233446608b53035e003401c8073187e040c1bc83890f1a17ac67441038d02155c2b4832b0aa2075c4238315053e0d8417140f999822d4c66881af001a0cac063811d044a0a2c093825500e6072467480f919ee080c1bf873f0b72360c5f740f98e5a15a4340836080e7003400fc0c3003e0cac0a787e704d211c407c810f05590036668807319ba0034009803900b200ea006ccdd19820034674803900b2040c61f8159050a0a2c63c86bb094233dc36083790ad21a040b085a3048617c427884fd039f18e467e41598072040c61f845500b2093c12982550b7633dc36085690d0219c4336847505e613c40e985a306f238f2081c03900b209a40ac87e707220894139828518f211fc3bf8cf70d8215a434080ed0c321ca4168837900ee074c2d1400d99ba00ac196803900b200340078ba881d3040c0e780770c620492039cb530072337402c8cd1086a01cc133803b0cd2372c112801d04e631e461f84550fe21bbc67b8ce9013f0e3c0f6407396a6334401c8cc1013e09cc1458c7901d233dc1c0835704b2130410384c7089a0b0414a867b00e6095a074c09f051631e41398cd116a6330401c80ed0dde33a407483108317051c15e861881db00e42258455028e09a461f40e9835e00e402c85c504aa18e412886190d4e33f204fccd116a633040d7803900b2093c3f3825504be30fc22a859f0d1e115c6748cf706f2075c1884039813e00e201fc01304f500e601c8cf50c6e00fc1d980e501da33442258cc1058633a43ba8cdd03160cc417b80810d5612e201cccf50c6e00fc1d980e501da33045a980e9007231e2076c2890612361201cc637007e33d42748775007103a61d98225051603a4076418b99ee06c41bd82770675048e1be833a81db03b409140bb8632062c1a1403f807e0a2467a80cb1b9602ea0a9c5db10a902ee05d8cc08233112c71e40bb99ea17b412a803f08ea0b0c67480bb19ee0d0c17f8b52817733d401f856d0aaa1a0408c403f817600fc67b8cd108ea054c6608cf5058609b4674415399ea11d4668803f19ee02ec0a94369802a0d9619885db0fd509b613d801300422d4c66e83810366016a0a9c0cb058633a40d8877f00b633741bf8b53002a1c3205dc2730c6e372c05d40f7825603da08cc33106ca154205dc2c319d211d4668803f19ee09cc67a86370bda02ec66e8cc1036233d42f68255058633a42b084630cca00540bd832316a502ee12a85d30efa1cf42488dcb198100fe6688569007e330404fccf504f600645d4403f99ea124c340848b09061554198855108ea0b0c67480cb04da119c23084b3012a0d94139811902a602a45a98bef073602ec01280b902c2027c01f862f0e4d0d9606581271b0a0d8633686ad109909b621d87d509de1a9426c4131891e176c1d684db04da04c41bb42c399ea0b0c2ba836086af0d5c1b2436187660394303803117dd0b0e2478cf485270bac1618730807330fc6688cdd19ea00e430d83610fe20a4c67b87490f2a0df46748bef076603942b580310c0d0d8613983b30bda112c3ad4293835e065a01cccd1035e05cc01c8cf506621d0c38382b50f1a1ddc31b825506f233dc127827d04bb075c040415388c6337207dc38101f504a619786be819b02d45a540c985e22e8205ac0c9198618e466580b5051215dc5f38cc1005e0ba42c940b58192330c31c8ccb007215ec65d81db052611d40668c71044a126408e8cbf05721c2c27887871b4a2f9c5d0873104ba00b405a8cc1040a33241fe80a0819b06cc0a980cd0f6230dc13487e704e619841b2814f0ea232f409480171741033607f8475036600e4066812b0f1a0f7407b87070c4e227c65f871f0ea20d841b481090e62053410280a517cd0a4e0648cc30c72332c149815386fe0e0465f85a70aea054a149c29318e206cc0648cc30c72332c206878d0f6230dc3f3827306ca1d446d78be70d8a32fc2ba86f1198110361498c710366032466186270e06)))) (q (q (ReplayFast.packedGroup 6 0x4de279847281ff0e3c12a81ec81c315541cc801501c103ee008800c812f15a404b40f98416066205ac14f038e1f9c32f86f6812f1a0425c83a30cd9024e0d887450ea209d2025c56102b100d62a985ae802316cc01a801109a2012c013832507720f3c65f80631979012e2d9801109a20eec19280db0b26152c460804b09a216cc00180db074a0eec0fd83cb0886025c70340638b660d041464011806a0044661403586c602d400885b300c6337c01a8ceb175607bc1e787e5033e024c125817507c61c3c6818b55082233fa031c011016a16cc1978bab03de14cc295806319d603e45aa80ed010200940598231018e33fc18982fa81f316cc09b40638cee07541fb840f00c6340c67f87d116aa082c07d8d00804f0c9406d8026816b0d8c0088bf0804f088c2c940118022009c07c81ef016a0d4465e40b5804e004419780f900b21e8c5a585b3016a020466240f997ce009e008808f004d02f600d81390291009e00880bd01f2009c5508aa503de16cc19780ff18ea04fc63a847f004a02cc007828707c60ff41178ce50f02082c1828695044e17e40d682730da61074032413f969e015c0408ce081ff004405e80f9004e10d4197820901fe2d3c0d7813f19c206e439f874b0ff2079467241b982f61c1412a818319c504fe013832f01fe2d3c013832f027e1514672413f84160b7c3ef40ff81fe1cbc3d14027865e01643d185b3004e04dc5a1825708fe2d5c2e9869f03621df42258717053504de1be81e2804f0cbc02c87a30412095c07f8059026e009c59c845504fd03e605e85b301f206e466d40f9802202f40f785b3065e01640dc801f01f233c416a8cef03d20a642a2829681f306bc2d9832f0ff2082c3a487df0e7a09540408179044a33b40f48c77098233bc2368c3c804f31f4013813716ad02f65f58011017a16cc19780f917ee15145f9813f069e371a0f1c051035e09b43a881cd83c6065207cc32f01f202045f940f98bc204fa05ec0f9017a2fb45f58bf500b207a41108b2d035e1c546d387f881f32fb406f8bf6817b1f441ea85b3065e2fb41e080bc802300445d0406f88fe080a008cb89002216cc197806f0006036c1cf83010e5a371c5d6861d176101be07c8011171216cc08f8b27035e0a8c3fc8bb107fa234403781cc85472c9c51f8a430e921cf43968bad00ae102c16f8b9a81f32e240088035174d00465c485b3065e2e9402c81b9174e03e45c98011164e0df40d7826d00a207a43a882fd0ff2371c5d840f98b66115412b8bad06f606c409f80551b4a03e214fcd9f027d0a6e0048b588533234433b83bd0b7a336a14bcced0cee341a14acbff01be301a147c37d00a107361e681cc83ab15ac0ea428d852e057a0f7c5b303de0edc1dd84cf091107be1fd829d09121322049c01b079e1f9415983b907ea024c1e340bd83de0cd2044c321011202f2143c32f097a1e8a0f2c2d503c909fe16f85ba84db0df438a80510e8904de2d981af06fa01443a28751026e0ad2135c0c30021097e268816883f70f1427983cd03f5096637f8e390245095e19785b3010106e62ba81d481ab15ac0dc40358b66103c26780d507ee251c018803506d60dc211fc3cf045a0b1a11cc0171001079646883fd039906e619781e4833f006c2a381b91b421f940cf82be80c70fdc018832f001e088403183d28023009400842318f46030c2ca41ef8d8e070440281ef0bfd088e26882230b660eec460836d07e6150a111c481077d05a60b483ac80970a4402585290d92150c33186b08097012c1f0422180560bc2013c02705e1085e0d8837f06861f8402d40ed96aa03b45f84209802e1eba076c7a3175501ce01b80ed01ce01ca103c4eb0d69080e19186fc83bb00dc09e847b07b61bea0e8c02905760c3418782ef03c206920e7c561018611c413483910806209432941c78ac2030c23882690ece0e420e1c5330a561364148414197f205045ae41b390a6094a0bec5210712040a087c0c7021d05b607e82ba82831e8c5d94115823a0a2c429410f89320a2c390817c807b118c01e82b1069214343e64105865605b201cc015021d007e5f68b510f462e9a006c00d0512003401c801f0aee008413582670cd237440d582ef02d500e666e803900b2007c00682891b95007e00f8039001a087c14485770c7233f45f7802f0fc620fc278824d056e0d84342821281db0a242bb832b006e09fc0bb883f0446378c0f0831505460aac1b0824c81831a042bb8289050e0504082838305b2074437a408d8aee19b433881050c2208c40d5838305b20c6a033c6810aae15dc01b871100ce1bb40e3849503860454298810680cf00dc38c87110a2a0e242bc8561041e0a6c2d182390fa61814212808d0a620f641a4401f9982337400f8cf9001a00e406081b319d2019c67b87170efa1b9c0764067801a00e402c80670386003401c863919fa378410441b399ba00e402c800d006e0cb42d0817184fe378a08ac577051a01dc32287a6818300342bb803900b206b41478c79018233a40338cf70d760e1461f4067801a15dc1478c7900721a042aa8066818300340d6828902ed01ce14482e4803f007c674800d00e633dc06080ed806631e2039c55b00e600e402c800d0d02070c31c8cfd0d8e3784278864c80e700342bb828f18f2007c67480c100e633da060c0390d72) (q (ReplayFast.packedGroup 6 0x6ac17481a9043a02340d682ef0cea093412a864102f6381c39f83790bce18e42c58c2680df066c1a981a702e200cc064809718362cc460c8be103d201ba04bc0c9012d06d631c8b84834f066c006835303a215dc02e81a7036a18e461541b58c72309c59b80eb1851069e195855d04ad067631c8b3683372fb40398bea812f155c04b41999a8a18e46a1417d8ef61e1c2c841778c722caa083c6810c96041c2b341718ac2045a044c0890b1e0c820a2c5b10101045e19785731be903062418232817b036c3f283cf017a0ee205fc26f0289025e06081e680e311bc19f405583f2036c0058055005e01c203cc6a9059101d614f86fc80bb16cc10f405583f20174063805500ea15e403c809700bb0174144881280bb017400681f9017e05c406d800b005e340c66f8ceb0aee0a246f181a90b5a06b468081e902f21cfc06085e7045233fa02ec07300b904160728d3080bb00340fc80bf022e036c5d5823f079e01740a440c98ae6041205fc17d00ea15e40fc8199018e015403cc0f10fc602fc14484e50b6a19b433987e3051205dc15580770962031c06180790f4e03c43e380750af2036c001868109e20f0c36780c903c21b84115865309e6071a0ccc17d012f01d42bc81f907ee031c04b824682fb00340fc817d0c720164673417d8c7207e408b8bb3079e036c0a4823f00bb15340fc80db005e20fc144808d03520aac2cd821300ba078208bc02f042a15cc40983fd0b620294384811682e30104692415f81ca1e82099c0b3001e04ca0a1c639178d0196059800f00c904e6197819c8203080c0a540b98aaa073a036c53b073602e4309806c81d70dfc3b540e581ca009c2f480e281cb33040be8011197617a4071817d0b6602fe1968170807300c41fb8039034202fa04bc3f70d1a15e40da807305121f8c0bb874100c235c4340809680e30a243f185771bc620fc278824d056e01c41b040e3808232fa066c0111a45032601b85790202090c49240398072036c08f40978d1a06ec47a4039871600e438e81e50a9a069a04ac3c9045902460fd80eb0192066c26580950976088a031c199012e03343a6404180b60244020822700c60032020c04100b6038c65e409180b6032c02d809101c7016466140918082216a02dc05b01ca038c1928d2c80b7039460380e301ca0cc40a180e301ca010410d8d2d1a2a347c5b4837d06620d4c04885690d02075c0d98475090609cc09c805a81cb00345f380e3066208c40718227064a086c09880e5169632ec105815f08ea052a0afc37d02bd03963ea80e5089611d412c8b4a84631e8c5d041198892111c23a8118844f010465e4143980e1e8c5db40e381c6089c695832f0285089e071820d026200341188639044e003c5dc4231802232ea113c6390af605bc2b48c0900221e0c2c940e3999201041138231001a038c6614241814e2312071cbe703f2038c1be8c71197611fc377820b0502115413981e3186d08c668c8d1b0462343c0088858846307e45fe4227844e0032071c0e316bd089e01981311976004408a41d78ad202043408849097206cc0eb82f909ca14b429583a082bf15a4140827302bd07e6017840682b700040fc815b0149086e017885480830104006420f89160252106c029080d07f62b4815e83bb16cc12f41cf8d0e1bd2066c6d3050501061a980cd039e01040e8c5570e5a16b406041cf819a04c42ab85690b2605f60e78cca82bf094c3408852822b15a43408114819b0d4c0668ba080830d4c0208130824f000c0be84c28083054c0e880330aee0a24093800701b6057c41f81a90356164c04685ad035a081469b8d330cea0aac69a804103c20f8c6048bb907a61cca093c57704e2049a0e8c153039f18e466141278512101c09381d104a5058e1e681fb02c505d62d885cd07d20fac122416386aa14da0a1cc030f462ed2098ccc1012332ec04880110c72332a071c01101c503be31c8c0881c718e45b540d587c60ed2048c091001903361e7801b044e0d2c40b40c988c6158407583ec8123024466140c5879e006c3954091998a024406580c9019902465f38cc5004a033203ac0c503b9009e013803101961e1202ac031041a038c107402b806205d2013c23102620d4c065800d004e0a545fe848f02861e1406a83b317f600ac3b18c0508960a4c59740278482064400680df0436009c0658575091e1f6c3c2807501aa0ecc01584c50996112c0ed8699039e13a441d87a506f20ea421880ef02c6021404881fd00aa021c4a242418196050c5f440358b5a00d206ac0d50ad6032c2478075076613140e7883b0f4a09020cec5ad0339095e2d6855084830e341224027804e003211ac02106c906360c6884f031d08c63ed827a845f006401d41cf81be0dba0a5c569029502d605a81ce826315d409840738af201ca0e4c0db039100f62b0803c844f006c1a642238a8e0b5a071c235048101f603e80e2833f14a40cf417d8aba0e7a033c06702f903ae1e280ea816b030c05a41dd8af20772101c4eb080907ee1e583d683b315d40ec40a3887a028a0f7c07b063d07961e2834683c7030c3f341d581860e4207dc17301f5071e018846a837315643c8419f89de18a43ea417587de1c6a0acc7f90f6a1c920a7c0db0016371a021c12b0085024e1bd80931b5e1d1c2c0413f8bb6160a09cc1ad0465) (ReplayFast.packedGroup 6 0x5740028011008e00a40218639173d010e05a8005032211fc0bb81af00fa082c3fc86950ea20f9c1f28daf0c4e18cc31a86c506f2040c0218217172d010e095823704e6093c021810904aa036406b8453015901f631c8bd2808f0cac112828b023a00b4131884d057603f420e80dc805302d40028191172a2ca45e08b9d179a06bc3fc87510c4e1e3439a837902062f22004c0b5065600842b0807b00fa1fa43d1800900520b841948379008e356464e8c5b010e2df2023c32906f203ec05a808d082603ec362877d0c721c0c3008b84805303ec01480fb016a023423f81b50112085c0d7804718c9023607d86d6811303ec0da81af01ee011c31c8d64808f03ec002819103d205e431c873f1ac635f43b781028013011c19483790ac202d41958009170232a46308087841606bc3c68d9b0329011e6aa80b5000a06445c08ca91abe31840d781e902561c5439f85e3008e1cd41bc81031ab901f607d8143178901ee2b0832b000a038c6e386d1000a34aa027c331009d01e600281910262038c2ab81688043032c1988021009f119c134807b016209ac42f82ad0ca10086006804f0662017401087a3174900864248331000a0644010807910be2d3c66d8ce5187631d43fc87510c4e11443c6807119c101e60ba8ba480bb00140c88131028a038a027c005002207ec027805d00061cac1d783c5075a0a44107405d88c6058c0628561000a017407180110eea047c0838475174e2c9c05d8bac80bb033406d805c80e30de412e405b80b6345a026c27303f900fe0028d18807736143ab866104c6159c3254021800a06440d6811104f20f7c119401d8b620ff414340199b4201c40a44013879e36840f2846f011100261708d60800b007401f804d000a099c00480210305002613386c711f600241cb855f03ea0ae415b801301ea07040f9813b0d12023445240138fae0aac0b54005809a003401f801d032200ec2d9832f1b7a099c2b18005002601f40c680030032372c128865f00f223ea03ec2670ac60b8c13e8685108623ec33e84ad0d4619ba01dc2670ac6023c21680bd0fad001613385590c32051c0b28569000a00ec365812f0d4e1614171869d00ee072c3eb4061857204ca009c2670076158c009811301ce22940c7847707560c7447d8dd10d06196c103847280770ae4142824c800b001400581a280430084093803a809b158c133807d072e00640c782c5114a026403e8397001a158c1338019031e0b1445281f102ba04ec030803b00b2031c3348191009a0a146e882af00be04b404e808681330aac2b18019031e08ec0c881b903bd01f6030801d021a029404c82670cd2018401f801d00fa02ac00180131b9609cc04f80d0814b0074052807d1731029604c8563001a00fc00e80c902ba0294030809900fa032400980031b9609cc068cbbf16562f3c22a83568193026403080ab807601641c340a58006372c133825105da004c42480e901a1026613385630cd2018400681910042026421687d7007606b411d80c7024e07fc16d80c9058a0c2c1e1831d015609cc237815d04320292086c6391731029631c810d029a2e4414e80a4821b065c3a88635178604345cf407d8c7201860068171072e099c2b18019031e0b1445282ab0322055c01f8019114a158c133818f03e204ec3348801018e05741428dd1055e0bbc096809d017101361978da1029201f4030804c82e300fc5d540ef8c72352a073c25b10c1026601088a504ce10b411d803b0aca039c0b888fb058a0cdc04c82e704ce00842b280ef031905c615582a9039103be18684df01de37420abc1b9031904ce1428252819310b411e87d6807f08d401f80c904f604cc00640c982ae009c5d3817102ae09ec000817b06fa032c0c880c90bd2082c5c48dcb04ce09cc3ab80f9060e0bb415d805f0ea20f8c16681890142189c12040c982ae00345d885b10ac603220bdc157164d05c60ab8ba482d316c42be4157803209ea077c2bb062a0aec13080ee81a31a042b480d10a6614ec04884af07c2052c1c983b481a307b40c08232811b16ac31e86c7001203d40e0808d030a23ec25b84730a6a13ac06885fd03d504de010870c8267000c19240f581ea04da090c14b0891045e0948bce81df0c5c1668186819b16c4064c33108f900762b1801c817b08ec2d9832f0aa207fc23b823d0242055a00ec01d0186099205cc20b1845025e30187a3074d00960128132812314ec05c403983ca00e2046c5ab0c5501ce11f80bc80cb0094032406f8a6a067a00ac1730029015602a803280d716c42a08130809f058c027405d866216c42b7855100ba0fb429d83c507a1017622d834507a1013e198856108c605a40488550806f033469440338066005401b8c0300e62ffc020804f01dd00de0a9803380660054601802717fe010402e8c00806700540198bfd17be0164203820d006e2cbc5ff86ef08aa1f3c5eb401580d6005402e800c80d700541448d850c1a032c1068577040201bc42982a700d501be00a80cb064a0032035c2bb061e0bbc0d2868103c101761448d850402183408b85cf0c7e35c2014c6391ab500565f88029002a00cc5ee8059041a2cb42e087cf17a900a600a8059080e00dc5f6401597d62fc4037801500520a24174815d00190056037819b001a0054035802906a615dc144883f00ba))) (q (ReplayFast.packedGroup 6 0x82c3fc87df0e92095439e824f02f209cc0f480190aea043c0858cb4804306bc0138c6b1ad215d408781e906e632dc38a8379049100760138b54803700040048013003a006c01b83f7083e037c31c80fb004e2f4c03585750272082c33c802c803700040048013003a0004004801b07ee107c06f8027000a2f345e485750272082c16986488037006c000401f821e32c200ec33301f6009c002801d00b218e400f8b2b0c1e15d409c81af004600b40f181e90605007e07d8bc6803b009c5d5401b804e2f12009c0090002007401080290096007c00d80b501f618e460e85610025007e018801e80430004004801d0042012c02d402180b6008401c800501f606442bd81b103b6009431c8b91006202d407d86390aea043c07881d9005604d45e98b99173e082c2b0853102561f7c06988a08073037c01bc0fb0285009607d8176803b000400e802717e100760008027003a337a010c0fb004e0014033806a803b0004018801d003f0684006401d804e2f14078810f0071005e0138c168013000400280090022037c0af800501be009c0824009801200140728d2c8013000400480050c7234bc2b8832d015e2f9c200813d00fe151408d4009800200140138d2a80030004004801701f633ac31c8cf2802f001469280050c7200da004c0090002005c5d38bed019603ec00e8175009e0cc43d18c3d003e33c40d787f90ea21d243a3879500a6020a00ec04f0662032c3d1885f01960cc44248c5b16fa32740d7801d0bc6189c39f8751004900765be81af000a064420d878d00e2355a00bc3310002001402e8d228003011c002800d0022002400080c3003a078c0ea82ed05760c5c18a82cf059a00840228239002e02fc024808a808b0084022404d833a2cca010c1e304e609a4061832f04d6008400b820901e50116002801100c500860028011065e00843a880f902fe01e403b4021800a004401087471b5e00140d7828f0dfe048c0b385ad08720b4a010c17716510076002801103c607541fc81ee800300240238005001a004402b802100022fc431c8bf880030024006804700ae008400087450ea200740d78025839a1c5200ec0010ea21d14022805916aa031c00e8059066601b46818cff0ff215a40948087035a0e740328025054a07b2022c00500220cbc3d1804d16a900060028011032236bc313874700a206bc1be828f0812011419c85b107c6029c1de83b5010a000400180a1040a017c36a87de80a31d1c6d7800500220cbc03e800301b601640638b5502ba02cc681805119fe15a4094808706f20ce41ad83bd07c602141da408781220d62028c37b0362056402885ad1a0101f6076804d8c720502010c00500220cbc19980cb0016008403e875117e605140268bf680fb032c6d7807b17e61554090812908ea122c241810706be122408080d480f7032c0ba40218042002c065800500220cbc19987a302ea01ec3a88b5716b61fe40d680c1024101ee065874700a62d5a02bc009008e003402b80cb00b22eaa02bc057171101e60a2806a80c72e4431c8b8c80af0014008832f00ae1d143a8806300da01ac0a2804d00ef2f4c31c8bcc80db06c40e9406b85ea2f22031c05700161d440028011065e2eb40a28bb1009b013407c40538aaa0ccc0294057800a0044199874700ae002c0318bad0aaa014e094810708961174230810100a5018e005832f028a2eb202bc747000a004402b80630c7201ac22a8b9880d70cbc19d812306f20dec5958bcf022e15a4340808102c2064c13c81b3019e02da031c0050022015c5e6820b00d616b416986490dd62f24594811500c501ae197808100a20dec5e44063979a082c00280110a9a16b4169864917921a040d9827302ce018c0d683e3024a01b43d480b680af1d1c19785b111a2051402883bd06f60cf45cb84551791014e14e87bb0679011e002800d065e064403580408087308431c8c28805b2f2c31c8bd08043032c0d7837d04ee0cec22583b308ea02a437f82730efa17d42f6400b8196024a004c00917d60034004800a803331b431c8c688017002c06580188017002c00cc00517ce03ec00c856102ba30ac1058b91013630a40f486490dd6309c0708b36803318e42b0815d0032308404d8b8c803302e40028be70b6e07a432486eb183e0384599400b827e2e22004c00b0012008400c8cdf005303ec1f840198052003409380c301b6057407d86391a1a342c5d9820b03d200643758b5c805300340938d0103d22eac1258d0304161bac3248b5501c233fa005c00900420014071800b000a346c0a78858801701ec005807880130084004802901f60664021832f01f6011c66f8053044a0a2c08e802d059605b402d87a301ba213420e4053865e016c3d1863901f62bdc57a8d5319362dec10580570dd6353c0f481291aa1011e07d815d008e01f4112811d005a014c165816d05de0844150807680fb0cbc02d87a3065e03ec31c814515ee2bd464d8b7b00ae353a02dc0fb06cd011e2b78bbd11a20ef41fe85b1065e0b543d18d4d16ee07a40d786eb0c2e0712021cd4701f603ba01fc1f7038100a6004803f000a016c0c8832f00d500261958021000a002400880790052006c3f4824b0ac20d446d0814908de0a7439980a3029606ec04b4029823e0014008856102ba011c01480430c722f0a021c11f0ac2) (q (ReplayFast.packedGroup 5 0x3e0008009001e0154667400f80462e9a005c3d5003d000e00180098002003c01480010026007400480071745002600e8b4d004a005c00d8009001a002c1be802d09a2155400c8020804b005c00e8ccc8037007400d400b803a00040058027199d006e0138001199d002e00e801b0082002c002801700462eea00dc0250016002400080171a7234ec075801b16d900960058017003a000469e400b8002002c00e8cd48017002c000800f803a2e8a005c00d0016003c0128012801700bc011804103d200ac005801d1699005600a8be8805f0074004800119ad002600e800d00022e8c0a884cb0b5a002404a8012803b21543068267003900ae37e8d9f005500a603d800c80430404014401b8042006a00fc021003d00260108008805b008408c402b804205f2014c021020d0096010816e800f00840034023845e00860108001174600040128023001a01cc2d981be804b008c02c80011999008e00080210196334a010c0cb0007015413380028037006c5dd401f80c2212401f401d805e00ca00bc0cb0bb6101c00e8163002d007600b846307661584065801f04c6007434585670a7a1f5401d832b0c9619742a88365027e16c41d8805f02b62e2200bc01708c61f541d9850d06d200743458027007a13640e1884a803f118c1d985610ca219842f6401782a6032c09b83690ac2040c3408016803b054c0008cd903ba003200dcbe9000f1e8c197800c800706f42bb8289049e1edc1268003000e036c312818e803315a4094855503aa09a42c9818a802f032c23187751ba60e54325806f07fd004e009800117d1004e41a803280230014008400987da11740db40018012004c0008019002e016400d80df0c7203ec0138c2b0aea082c09c804303d219245c88c2704421a0402681b3035e0c0a00dc63901f6307200bc0190012004c07d8001004e006c00b80df003a000c06d80c300420f540a885ad0fa200d4287808509ae01a4193401d8442009c06f80b9166606bc0ca87490aea1cf409c852f0e29005e00c80170001006e00080190012009c07d80628033002400980010036007419680590f4600c420c833301f6009c31c801f01be0fdc3e18023035e009410587f90fbe1d443a482550e8e1cf438a81e90032115404f82eb1ad5009631c8c6f1ada15d422a81e905ba0dca011c0fb065a1e8c31c8b5c803f03ec31c80310666009c0118b85003e319c6b384c10416358c07f87de804703ec31c832d0ae204f41bc81b5035e319c05784550bee359200ec00100360024009800d0f86008419687a30039008601381551a01007607d87c307ee037c018832d0832009c00e81af0042) (ReplayFast.packedGroup 2 0x2000c0038003001200140118ba28013002402a80011975001e006800b0c7233640b98006801700246694007801201540088be9000e1bc42ba8007801e002402a80111976001c66b800b1745001e0038ccd011e2e8a003c5b303d20cbc0408cd5174601d45a680070029))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23732 : (runProg 6 (evenMask 217) (s23732,get4 s23732 0) p23732).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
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
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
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
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 12] [63] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 60] [63] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h21 h50 h57 h77 h85 h89 h122 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u5 Z194 5)
  have u6 := (R u21 (R u5 (R u1 Z200 1) 5) 21)
  have u7 := (R u21 (R u5 (R u1 Z206 1) 5) 21)
  have u13 := (R u21 (R u5 (R u1 Z211 1) 5) 21)
  have u37 := (R u21 (R u5 (R u1 Z213 1) 5) 21)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u59 := (R u123 Z2999 123)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s23732 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z4224,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1146 u85 85),Z5849,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2022,(R (R Z7087 u7 7) u37 37),Z2022,Z2022⟩,Z2821⟩,⟨⟨Z293,Z4903,Z293,Z293⟩,⟨(R u89 Z1397 89),Z6212,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2217,(R (R Z7303 u13 13) u77 77),Z2217,Z2217⟩,(R u123 (R u122 Z3080 122) 123)⟩,⟨⟨Z518,Z5181,Z518,Z518⟩,⟨(R u32 Z1627 32),Z6580,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2404 48),(R (R Z7469 u13 13) u77 77),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3341⟩,⟨⟨Z923,Z5484,Z923,Z923⟩,⟨Z1834,(R Z6856 u37 37),Z1834,Z1834⟩,Z2647,Z3645⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4576,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1200 u85 85),Z5962,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u112 Z2058 112),(R Z7153 u7 7),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z2841⟩,⟨⟨(R Z349 u69 69),Z4945,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u96 Z1445 96),(R (R Z6309 u13 13) u77 77),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2248 48),Z7364,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3133⟩,⟨⟨Z561,Z5251,Z561,Z561⟩,⟨(R u96 Z1654 96),Z6676,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2458 48),Z7530,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3428⟩,⟨⟨Z970,Z5547,Z970,Z970⟩,⟨Z1866,(R (R (R Z6932 u6 6) u13 13) u77 77),Z1866,Z1866⟩,Z2677,Z3741⟩⟩,⟨⟨⟨Z161,Z4751,Z161,Z161⟩,⟨(R u96 Z1244 96),(R (R (R Z6042 u6 6) u13 13) u77 77),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2116,(R (R Z7195 u13 13) u77 77),Z2116,Z2116⟩,(R u122 Z2988 122)⟩,⟨⟨(R u65 Z434 65),Z5019,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u32 Z1530 32),Z6366,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2295,(R (R (R Z7403 u13 13) u37 37) u77 77),Z2295,Z2295⟩,(R Z3181 u58 58)⟩,⟨⟨(R (R Z695 u6 6) u13 13),Z5309,(R (R Z695 u6 6) u13 13),(R (R Z695 u6 6) u13 13)⟩,⟨Z1750,Z6758,Z1750,Z1750⟩,⟨(R u112 Z2484 112),(R Z7733 u37 37),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3491⟩,⟨⟨Z1019,Z5686,Z1019,Z1019⟩,⟨(R (R Z1946 u6 6) u37 37),(R Z7002 u6 6),(R (R Z1946 u6 6) u37 37),(R (R Z1946 u6 6) u37 37)⟩,(R (R Z2755 u50 50) u53 53),Z3818⟩⟩,⟨⟨⟨Z186,Z4848,Z186,Z186⟩,⟨(R u89 Z1338 89),(R Z6118 u7 7),(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u122 Z2168 122),(R Z7265 u37 37),(R u122 Z2168 122),(R u122 Z2168 122)⟩,(R u123 Z3035 123)⟩,⟨⟨Z491,Z5069,Z491,Z491⟩,⟨(R u32 Z1576 32),Z6428,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2360 48),(R (R Z7447 u13 13) u77 77),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3264⟩,⟨⟨Z777,Z5381,Z777,Z777⟩,⟨Z1796,Z6796,Z1796,Z1796⟩,⟨(R u122 (R u113 Z2556 113) 122),(R Z7799 u37 37),(R u122 (R u113 Z2556 113) 122),(R u122 (R u113 Z2556 113) 122)⟩,Z3578⟩,⟨⟨Z1041,Z5751,Z1041,Z1041⟩,⟨Z1976,(R (R Z7060 u7 7) u37 37),Z1976,Z1976⟩,Z2783,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4308,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u21 Z1159 21),Z5864,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z2026,(R Z7094 u7 7),Z2026,Z2026⟩,Z2828⟩,⟨⟨(R Z297 u69 69),Z4911,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u123 (R u89 Z1401 89) 123),Z6244,(R u123 (R u89 Z1401 89) 123),(R u123 (R u89 Z1401 89) 123)⟩,⟨Z2226,Z7314,Z2226,Z2226⟩,(R u122 Z3093 122)⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5192,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1642 32),(R Z6604 u37 37),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2410 48),(R (R Z7478 u13 13) u77 77),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3357⟩,⟨⟨(R Z931 u81 81),Z5499,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1847,(R (R (R (R Z6886 u6 6) u7 7) u13 13) u77 77),Z1847,Z1847⟩,(R (R Z2651 u50 50) u51 51),Z3656⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4632,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u32 Z1215 32),(R (R Z5970 u13 13) u77 77),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2067 112),(R Z7166 u7 7),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z2866⟩,⟨⟨(R (R Z374 u6 6) u7 7),Z4981,(R (R Z374 u6 6) u7 7),(R (R Z374 u6 6) u7 7)⟩,⟨(R u96 Z1456 96),(R (R (R Z6318 u13 13) u37 37) u77 77),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2259 48),(R Z7370 u37 37),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3141⟩,⟨⟨Z565,Z5263,Z565,Z565⟩,⟨(R u96 Z1658 96),(R Z6724 u6 6),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2472 112),Z7538,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3451⟩,⟨⟨(R Z986 u81 81),Z5577,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1870,(R (R (R (R Z6938 u6 6) u13 13) u37 37) u77 77),Z1870,Z1870⟩,(R u113 Z2708 113),Z3760⟩⟩,⟨⟨⟨Z172,Z4761,Z172,Z172⟩,⟨(R u89 Z1283 89),(R Z6064 u6 6),(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨(R Z2135 u121 121),(R (R Z7201 u13 13) u77 77),(R Z2135 u121 121),(R Z2135 u121 121)⟩,(R u122 Z2992 122)⟩,⟨⟨(R u65 Z447 65),Z5036,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1535 32),Z6380,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2329,(R (R Z7407 u13 13) u77 77),Z2329,Z2329⟩,(R u122 Z3190 122)⟩,⟨⟨(R Z721 u77 77),Z5326,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨Z1759,Z6772,Z1759,Z1759⟩,⟨(R u113 Z2507 113),(R Z7742 u37 37),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3498⟩,⟨⟨Z1025,Z5706,Z1025,Z1025⟩,⟨Z1954,(R Z7016 u6 6),Z1954,Z1954⟩,Z2763,Z3827⟩⟩,⟨⟨⟨Z190,Z4858,Z190,Z190⟩,⟨(R u122 (R u89 Z1343 89) 122),(R Z6134 u7 7),(R u122 (R u89 Z1343 89) 122),(R u122 (R u89 Z1343 89) 122)⟩,⟨(R u122 Z2176 122),Z7273,(R u122 Z2176 122),(R u122 Z2176 122)⟩,(R u123 Z3045 123)⟩,⟨⟨Z498,Z5078,Z498,Z498⟩,⟨(R u32 Z1581 32),Z6536,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2364 48),(R (R (R Z7453 u13 13) u37 37) u77 77),(R u48 Z2364 48),(R u48 Z2364 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5416,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1800,Z6802,Z1800,Z1800⟩,⟨(R u123 (R u113 Z2603 113) 123),Z7823,(R u123 (R u113 Z2603 113) 123),(R u123 (R u113 Z2603 113) 123)⟩,Z3615⟩,⟨⟨(R u21 Z1102 21),Z5777,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z2004,(R (R (R Z7069 u7 7) u13 13) u77 77),Z2004,Z2004⟩,Z2787,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4492,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1184,Z5871,Z1184,Z1184⟩,⟨(R u48 Z2035 48),(R Z7130 u7 7),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z2833⟩,⟨⟨Z332,Z4927,Z332,Z332⟩,⟨(R u32 Z1419 32),Z6272,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2230,(R Z7324 u37 37),Z2230,Z2230⟩,Z3109⟩,⟨⟨Z542,Z5217,Z542,Z542⟩,⟨(R u96 Z1646 96),(R Z6616 u37 37),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2430 112),Z7492,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3394⟩,⟨⟨Z936,Z5532,Z936,Z936⟩,⟨Z1853,(R (R Z6900 u6 6) u7 7),Z1853,Z1853⟩,Z2666,Z3697⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4720,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u32 Z1221 32),Z5996,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2074 112),Z7179,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z2879⟩,⟨⟨(R Z379 u6 6),Z4996,(R Z379 u6 6),(R Z379 u6 6)⟩,⟨(R u21 Z1475 21),(R (R Z6326 u13 13) u77 77),(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨(R u112 Z2274 112),(R Z7376 u37 37),(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R Z3152 u121 121)⟩,⟨⟨Z591,Z5271,Z591,Z591⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6740 u7 7) u37 37),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2476 112),Z7548,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3456⟩,⟨⟨Z993,Z5583,Z993,Z993⟩,⟨Z1911,(R (R (R Z6942 u6 6) u13 13) u77 77),Z1911,Z1911⟩,(R u113 Z2719 113),Z3794⟩⟩,⟨⟨⟨Z176,Z4765,Z176,Z176⟩,⟨(R (R u89 (R Z1305 u81 81) 89) u121 121),(R Z6080 u6 6),(R (R u89 (R Z1305 u81 81) 89) u121 121),(R (R u89 (R Z1305 u81 81) 89) u121 121)⟩,⟨Z2141,Z7210,Z2141,Z2141⟩,(R u122 (R Z2996 u121 121) 122)⟩,⟨⟨Z472,Z5056,Z472,Z472⟩,⟨(R u96 Z1549 96),Z6400,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2338,(R (R (R Z7415 u13 13) u37 37) u77 77),Z2338,Z2338⟩,Z3208⟩,⟨⟨(R (R Z745 u7 7) u13 13),Z5336,(R (R Z745 u7 7) u13 13),(R (R Z745 u7 7) u13 13)⟩,⟨Z1763,(R (R Z6784 u13 13) u77 77),Z1763,Z1763⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),Z7762,(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩,Z3505⟩,⟨⟨Z1031,Z5721,Z1031,Z1031⟩,⟨Z1958,(R Z7030 u6 6),Z1958,Z1958⟩,Z2770,Z3854⟩⟩,⟨⟨⟨Z284,Z4866,Z284,Z284⟩,⟨(R u122 Z1353 122),(R Z6142 u7 7),(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨(R u122 Z2182 122),(R (R Z7293 u13 13) u77 77),(R u122 Z2182 122),(R u122 Z2182 122)⟩,(R u123 (R Z3049 u121 121) 123)⟩,⟨⟨Z505,Z5132,Z505,Z505⟩,⟨(R u96 Z1601 96),Z6552,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2378 112),(R (R Z7457 u13 13) u77 77),(R u112 Z2378 112),(R u112 Z2378 112)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5430,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1813,Z6812,Z1813,Z1813⟩,(R u113 Z2613 113),Z3632⟩,⟨⟨Z1138,Z5809,Z1138,Z1138⟩,⟨Z2013,(R (R (R Z7075 u7 7) u13 13) u77 77),Z2013,Z2013⟩,Z2807,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4560,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1196 u85 85),Z5934,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u48 Z2045 48),(R (R Z7146 u7 7) u37 37),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z2837⟩,⟨⟨Z344,Z4935,Z344,Z344⟩,⟨(R u32 Z1431 32),(R (R Z6294 u13 13) u77 77),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u123 Z2235 123),Z7355,(R u123 Z2235 123),(R u123 Z2235 123)⟩,(R u57 Z3117 57)⟩,⟨⟨Z557,Z5231,Z557,Z557⟩,⟨(R u96 Z1650 96),Z6640,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2434 112),(R Z7523 u37 37),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3417⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5539,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1860,(R Z6916 u6 6),Z1860,Z1860⟩,Z2673,Z3708⟩⟩,⟨⟨⟨Z141,Z4739,Z141,Z141⟩,⟨(R u96 Z1236 96),(R (R Z6030 u6 6) u7 7),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u57 Z2086 57),(R (R Z7189 u13 13) u77 77),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 (R u49 Z2910 49) 57)⟩,⟨⟨Z386,Z5007,Z386,Z386⟩,⟨(R u89 Z1505 89),(R (R Z6334 u13 13) u77 77),(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u112 Z2281 112),Z7383,(R u112 Z2281 112),(R u112 Z2281 112)⟩,(R Z3157 u121 121)⟩,⟨⟨Z616,Z5303,Z616,Z616⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z6749 u13 13) u77 77),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2480 112),Z7591,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3465⟩,⟨⟨Z1015,Z5652,Z1015,Z1015⟩,⟨(R Z1922 u69 69),(R Z6958 u6 6),(R Z1922 u69 69),(R Z1922 u69 69)⟩,Z2748,Z3811⟩⟩,⟨⟨⟨Z181,Z4808,Z181,Z181⟩,⟨(R Z1333 u58 58),(R Z6106 u7 7),(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R Z2162 u58 58),(R Z7249 u37 37),(R Z2162 u58 58),(R Z2162 u58 58)⟩,(R u123 Z3031 123)⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5063,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1559 96),Z6416,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R Z2345 u77 77),(R (R Z7422 u13 13) u77 77),(R Z2345 u77 77),(R Z2345 u77 77)⟩,(R u123 Z3248 123)⟩,⟨⟨(R Z771 u77 77),Z5362,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R (R Z1787 u3 3) u33 33),(R (R Z6788 u13 13) u77 77),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u113 Z2552 113),(R Z7772 u37 37),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3519⟩,⟨⟨Z1037,Z5743,Z1037,Z1037⟩,⟨Z1967,(R (R Z7045 u7 7) u37 37),Z1967,Z1967⟩,Z2779,Z3861⟩⟩,⟨⟨⟨Z288,Z4894,Z288,Z288⟩,⟨(R Z1381 u25 25),(R Z6156 u7 7),(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2193,(R (R (R Z7299 u13 13) u37 37) u77 77),Z2193,Z2193⟩,(R (R Z3074 u58 58) u59 59)⟩,⟨⟨Z509,Z5152,Z509,Z509⟩,⟨(R u96 Z1605 96),Z6568,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2388 112),(R (R (R Z7463 u13 13) u37 37) u77 77),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3333⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5460,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1818,Z6842,Z1818,Z1818⟩,(R u113 Z2617 113),Z3639⟩,⟨⟨(R Z1142 u85 85),Z5834,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2017,(R (R (R Z7081 u7 7) u13 13) u77 77),Z2017,Z2017⟩,(R (R Z2813 u51 51) u53 53),Z4032⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4236,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1147,Z5852,Z1147,Z1147⟩,⟨Z2023,(R Z7088 u7 7),Z2023,Z2023⟩,Z2822⟩,⟨⟨(R Z294 u69 69),Z4904,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u89 Z1398 89),Z6216,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R u123 Z2218 123),(R (R Z7306 u13 13) u77 77),(R u123 Z2218 123),(R u123 Z2218 123)⟩,(R u123 (R u122 Z3081 122) 123)⟩,⟨⟨Z519,Z5182,Z519,Z519⟩,⟨(R u32 Z1629 32),Z6584,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2405 48),(R (R Z7470 u13 13) u77 77),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3351⟩,⟨⟨Z924,Z5487,Z924,Z924⟩,⟨Z1844,(R Z6857 u37 37),Z1844,Z1844⟩,Z2648,Z3647⟩⟩,⟨⟨⟨Z87,Z4584,Z87,Z87⟩,⟨Z1201,Z5964,Z1201,Z1201⟩,⟨(R u112 Z2061 112),(R Z7154 u7 7),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z2862⟩,⟨⟨(R Z350 u69 69),Z4946,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u96 Z1450 96),(R (R Z6310 u13 13) u77 77),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2253 48),Z7365,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3135⟩,⟨⟨Z562,Z5256,Z562,Z562⟩,⟨(R u96 Z1655 96),Z6688,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2462 48),(R Z7531 u37 37),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3433⟩,⟨⟨Z979,Z5548,Z979,Z979⟩,⟨Z1867,(R (R (R Z6933 u6 6) u13 13) u77 77),Z1867,Z1867⟩,Z2678,Z3756⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4753,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u96 Z1245 96),(R (R (R Z6043 u6 6) u13 13) u77 77),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2130 u121 121),(R (R Z7196 u13 13) u77 77),(R Z2130 u121 121),(R Z2130 u121 121)⟩,(R u122 Z2989 122)⟩,⟨⟨(R u89 (R u65 Z440 65) 89),Z5020,(R u89 (R u65 Z440 65) 89),(R u89 (R u65 Z440 65) 89)⟩,⟨(R u32 Z1532 32),(R Z6370 u37 37),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R (R Z2319 u13 13) u37 37),(R (R Z7404 u13 13) u77 77),(R (R Z2319 u13 13) u37 37),(R (R Z2319 u13 13) u37 37)⟩,Z3182⟩,⟨⟨(R Z697 u6 6),Z5312,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨Z1753,(R (R Z6764 u13 13) u77 77),Z1753,Z1753⟩,⟨(R u112 Z2485 112),Z7734,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3493⟩,⟨⟨Z1022,Z5692,Z1022,Z1022⟩,⟨(R Z1950 u6 6),(R Z7008 u6 6),(R Z1950 u6 6),(R Z1950 u6 6)⟩,(R (R Z2756 u50 50) u53 53),Z3820⟩⟩,⟨⟨⟨Z187,Z4849,Z187,Z187⟩,⟨(R u122 (R u89 Z1340 89) 122),(R Z6120 u7 7),(R u122 (R u89 Z1340 89) 122),(R u122 (R u89 Z1340 89) 122)⟩,⟨(R u122 Z2170 122),(R Z7266 u37 37),(R u122 Z2170 122),(R u122 Z2170 122)⟩,(R u123 Z3042 123)⟩,⟨⟨Z492,Z5070,Z492,Z492⟩,⟨(R u32 Z1578 32),Z6432,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2361 48),(R (R Z7448 u13 13) u77 77),(R u48 Z2361 48),(R u48 Z2361 48)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5389,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1797,Z6797,Z1797,Z1797⟩,⟨(R u122 (R u113 Z2557 113) 122),(R Z7807 u37 37),(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩,Z3589⟩,⟨⟨(R u21 (R u5 Z1045 5) 21),Z5760,(R u21 (R u5 Z1045 5) 21),(R u21 (R u5 Z1045 5) 21)⟩,⟨Z1977,(R Z7061 u7 7),Z1977,Z1977⟩,Z2784,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4384,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u21 Z1161 21),Z5865,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2027,(R Z7097 u7 7),Z2027,Z2027⟩,Z2830⟩,⟨⟨(R Z298 u69 69),Z4915,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u123 (R u89 Z1402 89) 123),Z6254,(R u123 (R u89 Z1402 89) 123),(R u123 (R u89 Z1402 89) 123)⟩,⟨(R u123 Z2227 123),Z7315,(R u123 Z2227 123),(R u123 Z2227 123)⟩,Z3105⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5196,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1643 96),(R Z6606 u37 37),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2411 48),(R (R Z7482 u13 13) u77 77),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3359⟩,⟨⟨(R Z932 u81 81),Z5501,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1848,(R (R Z6887 u6 6) u7 7),Z1848,Z1848⟩,(R (R Z2652 u50 50) u51 51),Z3658⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4644,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u32 Z1216 32),Z5990,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2070 112),(R Z7169 u7 7),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z2867⟩,⟨⟨(R (R Z375 u6 6) u7 7),Z4992,(R (R Z375 u6 6) u7 7),(R (R Z375 u6 6) u7 7)⟩,⟨(R u96 Z1457 96),(R (R (R Z6320 u13 13) u37 37) u77 77),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2261 48),(R Z7371 u37 37),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3145⟩,⟨⟨Z567,Z5264,Z567,Z567⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6730 u6 6),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2473 112),(R Z7539 u37 37),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3452⟩,⟨⟨(R Z988 u81 81),Z5579,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1899,(R (R (R Z6939 u6 6) u13 13) u77 77),Z1899,Z1899⟩,(R u113 Z2712 113),Z3761⟩⟩,⟨⟨⟨Z173,Z4762,Z173,Z173⟩,⟨(R u89 Z1286 89),(R Z6066 u6 6),(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨Z2136,Z7202,Z2136,Z2136⟩,(R u122 (R Z2993 u121 121) 122)⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z5045,(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨(R u96 Z1546 96),Z6384,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2332,(R (R Z7410 u13 13) u77 77),Z2332,Z2332⟩,(R u122 Z3191 122)⟩,⟨⟨Z723,Z5329,Z723,Z723⟩,⟨Z1760,(R (R Z6779 u13 13) u77 77),Z1760,Z1760⟩,⟨(R u113 Z2509 113),(R Z7747 u37 37),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3500⟩,⟨⟨Z1028,Z5707,Z1028,Z1028⟩,⟨Z1955,(R Z7017 u6 6),Z1955,Z1955⟩,Z2764,Z3828⟩⟩,⟨⟨⟨Z191,Z4861,Z191,Z191⟩,⟨(R u122 Z1348 122),(R Z6136 u7 7),(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨Z2177,Z7274,Z2177,Z2177⟩,(R u123 (R Z3046 u121 121) 123)⟩,⟨⟨Z499,Z5081,Z499,Z499⟩,⟨(R u32 Z1582 32),(R Z6540 u37 37),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2375 112),(R (R Z7454 u13 13) u77 77),(R u112 Z2375 112),(R u112 Z2375 112)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5417,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1801,Z6805,Z1801,Z1801⟩,⟨(R u113 Z2604 113),Z7836,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3616⟩,⟨⟨Z1133,Z5785,Z1133,Z1133⟩,⟨Z2006,(R (R (R Z7072 u7 7) u13 13) u77 77),Z2006,Z2006⟩,Z2795,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4512,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1191,Z5872,Z1191,Z1191⟩,⟨(R u48 Z2038 48),(R Z7133 u7 7),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z2834⟩,⟨⟨Z333,Z4929,Z333,Z333⟩,⟨(R u32 Z1425 32),Z6276,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u123 Z2231 123),Z7325,(R u123 Z2231 123),(R u123 Z2231 123)⟩,(R u57 Z3111 57)⟩,⟨⟨Z546,Z5220,Z546,Z546⟩,⟨(R u96 Z1647 96),(R Z6628 u37 37),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2431 112),Z7495,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3395⟩,⟨⟨Z941,Z5534,Z941,Z941⟩,⟨Z1854,(R (R (R Z6902 u6 6) u13 13) u77 77),Z1854,Z1854⟩,Z2669,Z3699⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4732,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u96 Z1229 96),(R Z5998 u37 37),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2076 112),(R Z7180 u37 37),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z2890⟩,⟨⟨Z380,Z5000,Z380,Z380⟩,⟨(R u21 Z1481 21),(R (R Z6328 u13 13) u77 77),(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨(R u112 Z2275 112),Z7377,(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R Z3153 u121 121)⟩,⟨⟨Z612,Z5287,Z612,Z612⟩,⟨Z1712,(R Z6741 u7 7),Z1712,Z1712⟩,⟨(R u112 Z2477 112),Z7556,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3458⟩,⟨⟨Z999,Z5586,Z999,Z999⟩,⟨Z1918,(R (R (R Z6945 u6 6) u13 13) u77 77),Z1918,Z1918⟩,(R u113 Z2724 113),Z3799⟩⟩,⟨⟨⟨Z177,Z4766,Z177,Z177⟩,⟨(R (R u89 (R Z1306 u81 81) 89) u121 121),(R Z6084 u6 6),(R (R u89 (R Z1306 u81 81) 89) u121 121),(R (R u89 (R Z1306 u81 81) 89) u121 121)⟩,⟨Z2143,Z7211,Z2143,Z2143⟩,(R u122 (R Z2997 u121 121) 122)⟩,⟨⟨Z475,Z5060,Z475,Z475⟩,⟨(R u96 Z1556 96),Z6410,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2342,(R (R Z7416 u13 13) u77 77),Z2342,Z2342⟩,Z3211⟩,⟨⟨(R (R Z748 u7 7) u13 13),Z5337,(R (R Z748 u7 7) u13 13),(R (R Z748 u7 7) u13 13)⟩,⟨Z1765,(R (R (R Z6785 u13 13) u37 37) u77 77),Z1765,Z1765⟩,⟨(R u113 Z2549 113),Z7765,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3506⟩,⟨⟨Z1034,Z5728,Z1034,Z1034⟩,⟨Z1959,(R Z7033 u6 6),Z1959,Z1959⟩,Z2774,Z3858⟩⟩,⟨⟨⟨Z285,Z4875,Z285,Z285⟩,⟨Z1360,(R Z6144 u7 7),Z1360,Z1360⟩,⟨Z2184,(R (R Z7294 u13 13) u77 77),Z2184,Z2184⟩,(R u123 (R Z3051 u121 121) 123)⟩,⟨⟨Z506,Z5136,Z506,Z506⟩,⟨(R u96 Z1602 96),Z6556,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2385 112),(R (R Z7460 u13 13) u77 77),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3326⟩,⟨⟨Z883,Z5452,Z883,Z883⟩,⟨Z1814,Z6814,Z1814,Z1814⟩,(R u113 Z2614 113),Z3633⟩,⟨⟨Z1139,Z5813,Z1139,Z1139⟩,⟨Z2014,(R (R (R Z7076 u7 7) u13 13) u77 77),Z2014,Z2014⟩,(R (R Z2808 u51 51) u53 53),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4564,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1197 u85 85),(R Z5954 u6 6),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u48 Z2047 48),(R (R Z7147 u7 7) u37 37),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z2838⟩,⟨⟨Z345,Z4936,Z345,Z345⟩,⟨(R u32 Z1432 32),(R (R Z6296 u13 13) u77 77),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2237,Z7361,Z2237,Z2237⟩,(R u57 Z3118 57)⟩,⟨⟨Z558,Z5243,Z558,Z558⟩,⟨(R u96 Z1651 96),Z6656,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2435 112),Z7524,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3418⟩,⟨⟨Z967,Z5540,Z967,Z967⟩,⟨Z1863,(R (R (R Z6917 u6 6) u13 13) u77 77),Z1863,Z1863⟩,Z2674,Z3713⟩⟩,⟨⟨⟨Z158,Z4741,Z158,Z158⟩,⟨(R u96 Z1238 96),(R Z6034 u6 6),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z7192 u13 13) u77 77),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,(R u122 Z2984 122)⟩,⟨⟨Z398,Z5008,Z398,Z398⟩,⟨(R (R Z1516 u77 77) u85 85),(R (R Z6336 u13 13) u77 77),(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R u112 Z2285 112),(R (R Z7398 u13 13) u77 77),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3158⟩,⟨⟨Z617,Z5305,Z617,Z617⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6750,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2481 112),Z7592,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3467⟩,⟨⟨Z1016,Z5666,Z1016,Z1016⟩,⟨(R Z1923 u69 69),(R Z6961 u6 6),(R Z1923 u69 69),(R Z1923 u69 69)⟩,Z2749,Z3813⟩⟩,⟨⟨⟨Z182,Z4811,Z182,Z182⟩,⟨(R u89 Z1335 89),(R Z6108 u7 7),(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2164,(R Z7257 u37 37),Z2164,Z2164⟩,(R u123 Z3032 123)⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5066,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1560 96),(R Z6418 u37 37),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2349 48),(R (R Z7444 u13 13) u77 77),(R u48 Z2349 48),(R u48 Z2349 48)⟩,(R u123 Z3249 123)⟩,⟨⟨(R Z773 u77 77),Z5368,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z6789 u13 13) u77 77),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u122 (R u113 Z2553 113) 122),(R Z7775 u37 37),(R u122 (R u113 Z2553 113) 122),(R u122 (R u113 Z2553 113) 122)⟩,Z3521⟩,⟨⟨Z1038,Z5745,Z1038,Z1038⟩,⟨Z1969,(R Z7047 u7 7),Z1969,Z1969⟩,Z2780,Z3862⟩⟩,⟨⟨⟨Z289,Z4896,Z289,Z289⟩,⟨(R u89 Z1388 89),(R (R Z6174 u13 13) u77 77),(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2200,(R (R Z7300 u13 13) u77 77),Z2200,Z2200⟩,(R (R Z3075 u58 58) u59 59)⟩,⟨⟨Z510,Z5164,Z510,Z510⟩,⟨(R u96 Z1606 96),(R Z6570 u37 37),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2389 112),(R (R (R Z7464 u13 13) u37 37) u77 77),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3335⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5469,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1821,Z6847,Z1821,Z1821⟩,Z2628,Z3641⟩,⟨⟨(R Z1143 u85 85),Z5837,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2018,(R Z7082 u7 7),Z2018,Z2018⟩,Z2815,Z4084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4240,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1148,Z5859,Z1148,Z1148⟩,⟨Z2024,(R Z7089 u7 7),Z2024,Z2024⟩,Z2823⟩,⟨⟨(R Z295 u69 69),Z4905,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u123 (R u89 Z1399 89) 123),Z6238,(R u123 (R u89 Z1399 89) 123),(R u123 (R u89 Z1399 89) 123)⟩,⟨(R u123 Z2223 123),(R Z7312 u37 37),(R u123 Z2223 123),(R u123 Z2223 123)⟩,(R u123 (R u122 Z3082 122) 123)⟩,⟨⟨Z522,Z5186,Z522,Z522⟩,⟨(R u32 Z1633 32),Z6588,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2406 48),(R (R Z7473 u13 13) u77 77),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3352⟩,⟨⟨Z926,Z5488,Z926,Z926⟩,⟨Z1845,(R Z6862 u37 37),Z1845,Z1845⟩,(R (R Z2649 u50 50) u51 51),Z3649⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4620,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u32 Z1209 32),Z5966,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2064 112),(R Z7158 u7 7),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z2864⟩,⟨⟨(R Z352 u69 69),Z4956,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u96 Z1451 96),(R (R Z6311 u13 13) u77 77),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2254 48),Z7366,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3139⟩,⟨⟨Z563,Z5257,Z563,Z563⟩,⟨(R u96 Z1656 96),Z6700,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2465 48),Z7532,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3434⟩,⟨⟨(R Z984 u81 81),Z5550,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1868,(R (R (R Z6936 u6 6) u13 13) u77 77),Z1868,Z1868⟩,Z2679,Z3758⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4756,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1247 96),(R (R (R Z6044 u6 6) u13 13) u77 77),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2133 u121 121),(R (R Z7197 u13 13) u77 77),(R Z2133 u121 121),(R Z2133 u121 121)⟩,(R u122 Z2990 122)⟩,⟨⟨(R u65 Z441 65),Z5028,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u32 Z1533 32),(R Z6372 u37 37),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2326,(R (R Z7405 u13 13) u77 77),Z2326,Z2326⟩,(R Z3184 u58 58)⟩,⟨⟨Z714,Z5313,Z714,Z714⟩,⟨Z1755,Z6770,Z1755,Z1755⟩,⟨(R u112 Z2487 112),Z7740,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3495⟩,⟨⟨Z1023,Z5697,Z1023,Z1023⟩,⟨Z1951,(R (R Z7009 u6 6) u37 37),Z1951,Z1951⟩,(R (R Z2757 u50 50) u53 53),Z3821⟩⟩,⟨⟨⟨Z188,Z4854,Z188,Z188⟩,⟨(R u89 Z1341 89),(R Z6130 u7 7),(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨Z2171,(R Z7267 u37 37),Z2171,Z2171⟩,(R u123 Z3043 123)⟩,⟨⟨Z495,Z5071,Z495,Z495⟩,⟨(R u32 Z1579 32),Z6448,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2362 48),(R (R Z7449 u13 13) u77 77),(R u48 Z2362 48),(R u48 Z2362 48)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5397,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1798,(R Z6798 u37 37),Z1798,Z1798⟩,⟨(R u113 Z2558 113),(R Z7811 u37 37),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3613⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z5764,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1983,(R Z7062 u7 7),Z1983,Z1983⟩,Z2785,Z3874⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4400,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z1180,Z5868,Z1180,Z1180⟩,⟨Z2028,(R Z7100 u7 7),Z2028,Z2028⟩,Z2831⟩,⟨⟨Z299,Z4921,Z299,Z299⟩,⟨(R u123 Z1404 123),Z6260,(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨Z2228,Z7316,Z2228,Z2228⟩,(R u57 Z3106 57)⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5202,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1644 96),(R Z6608 u37 37),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2428 112),(R (R Z7485 u13 13) u77 77),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3392⟩,⟨⟨(R Z933 u81 81),Z5505,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1850,(R (R Z6894 u6 6) u7 7),Z1850,Z1850⟩,Z2659,Z3672⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4708,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u32 Z1218 32),Z5992,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2071 112),(R (R Z7173 u13 13) u77 77),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z2876⟩,⟨⟨(R (R Z377 u6 6) u7 7),Z4994,(R (R Z377 u6 6) u7 7),(R (R Z377 u6 6) u7 7)⟩,⟨(R u96 Z1458 96),(R (R Z6322 u13 13) u77 77),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2269 112),(R Z7372 u37 37),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3146⟩,⟨⟨Z588,Z5266,Z588,Z588⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z6733 u7 7) u13 13) u77 77),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2474 112),(R Z7542 u37 37),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3454⟩,⟨⟨Z989,Z5580,Z989,Z989⟩,⟨Z1900,(R (R (R Z6940 u6 6) u13 13) u77 77),Z1900,Z1900⟩,(R u113 Z2713 113),Z3763⟩⟩,⟨⟨⟨Z174,Z4763,Z174,Z174⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R Z6072 u6 6) u37 37),(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨Z2138,(R Z7207 u37 37),Z2138,Z2138⟩,(R u122 (R Z2994 u121 121) 122)⟩,⟨⟨Z459,Z5046,Z459,Z459⟩,⟨(R u96 Z1547 96),Z6388,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2333,(R (R Z7413 u13 13) u77 77),Z2333,Z2333⟩,(R u122 Z3201 122)⟩,⟨⟨Z724,Z5330,Z724,Z724⟩,⟨Z1761,(R (R Z6780 u13 13) u77 77),Z1761,Z1761⟩,⟨(R u113 Z2511 113),Z7749,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3501⟩,⟨⟨Z1029,Z5712,Z1029,Z1029⟩,⟨Z1956,(R Z7018 u6 6),Z1956,Z1956⟩,Z2768,Z3829⟩⟩,⟨⟨⟨Z192,Z4862,Z192,Z192⟩,⟨(R u122 Z1351 122),(R (R Z6138 u7 7) u37 37),(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨(R u122 Z2178 122),Z7286,(R u122 Z2178 122),(R u122 Z2178 122)⟩,(R u123 (R Z3047 u121 121) 123)⟩,⟨⟨Z501,Z5109,Z501,Z501⟩,⟨(R u96 Z1599 96),Z6546,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2376 112),(R (R Z7455 u13 13) u77 77),(R u112 Z2376 112),(R u112 Z2376 112)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5423,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1808,Z6808,Z1808,Z1808⟩,⟨(R u113 Z2605 113),Z7845,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3617⟩,⟨⟨Z1134,Z5788,Z1134,Z1134⟩,⟨Z2007,(R (R (R Z7073 u7 7) u13 13) u77 77),Z2007,Z2007⟩,Z2796,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4536,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1193,Z5874,Z1193,Z1193⟩,⟨(R u48 Z2039 48),(R Z7138 u7 7),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z2835⟩,⟨⟨Z334,Z4930,Z334,Z334⟩,⟨(R u32 Z1426 32),Z6280,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u123 Z2232 123),Z7353,(R u123 Z2232 123),(R u123 Z2232 123)⟩,(R u57 Z3112 57)⟩,⟨⟨Z547,Z5224,Z547,Z547⟩,⟨(R u96 Z1648 96),Z6632,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2432 112),Z7497,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3397⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5537,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1856,(R Z6910 u6 6),Z1856,Z1856⟩,Z2670,Z3703⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4733,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u96 Z1232 96),Z6008,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2083,Z7184,Z2083,Z2083⟩,Z2891⟩,⟨⟨Z382,Z5001,Z382,Z382⟩,⟨(R (R Z1489 u13 13) u25 25),(R (R Z6330 u13 13) u77 77),(R (R Z1489 u13 13) u25 25),(R (R Z1489 u13 13) u25 25)⟩,⟨(R u112 Z2279 112),Z7378,(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R Z3154 u121 121)⟩,⟨⟨Z613,Z5288,Z613,Z613⟩,⟨Z1723,(R Z6742 u7 7),Z1723,Z1723⟩,⟨(R u112 Z2478 112),Z7560,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3460⟩,⟨⟨Z1004,Z5597,Z1004,Z1004⟩,⟨(R Z1919 u69 69),(R Z6952 u6 6),(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R Z2731 u85 85),Z3800⟩⟩,⟨⟨⟨Z179,Z4792,Z179,Z179⟩,⟨Z1307,(R Z6102 u7 7),Z1307,Z1307⟩,⟨Z2145,Z7214,Z2145,Z2145⟩,(R u122 Z2998 122)⟩,⟨⟨Z478,Z5061,Z478,Z478⟩,⟨(R u96 Z1557 96),Z6412,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R Z2343 u77 77),(R (R Z7417 u13 13) u77 77),(R Z2343 u77 77),(R Z2343 u77 77)⟩,(R Z3234 u59 59)⟩,⟨⟨(R Z749 u7 7),Z5351,(R Z749 u7 7),(R Z749 u7 7)⟩,⟨Z1770,(R (R Z6786 u13 13) u77 77),Z1770,Z1770⟩,⟨(R u122 (R u113 Z2550 113) 122),(R Z7769 u37 37),(R u122 (R u113 Z2550 113) 122),(R u122 (R u113 Z2550 113) 122)⟩,Z3510⟩,⟨⟨Z1035,Z5731,Z1035,Z1035⟩,⟨Z1960,(R (R (R Z7038 u7 7) u13 13) u77 77),Z1960,Z1960⟩,Z2775,Z3859⟩⟩,⟨⟨⟨Z286,Z4884,Z286,Z286⟩,⟨Z1368,(R Z6148 u7 7),Z1368,Z1368⟩,⟨Z2189,(R (R Z7297 u13 13) u77 77),Z2189,Z2189⟩,Z3052⟩,⟨⟨Z507,Z5137,Z507,Z507⟩,⟨(R u96 Z1603 96),Z6565,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2386 112),(R (R (R Z7461 u13 13) u37 37) u77 77),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3328⟩,⟨⟨Z894,Z5453,Z894,Z894⟩,⟨Z1815,(R Z6840 u37 37),Z1815,Z1815⟩,(R u123 (R u113 Z2615 113) 123),Z3635⟩,⟨⟨Z1140,Z5815,Z1140,Z1140⟩,⟨Z2015,(R (R (R Z7077 u7 7) u13 13) u77 77),Z2015,Z2015⟩,(R (R Z2809 u51 51) u53 53),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z4568,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1198 u85 85),(R Z5958 u7 7),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u48 Z2048 48),(R (R Z7151 u7 7) u37 37),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z2839⟩,⟨⟨(R Z347 u69 69),Z4940,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u96 Z1440 96),(R (R Z6298 u13 13) u77 77),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2242,(R Z7362 u37 37),Z2242,Z2242⟩,Z3121⟩,⟨⟨Z559,Z5248,Z559,Z559⟩,⟨(R u96 Z1652 96),Z6660,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2436 112),Z7525,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3420⟩,⟨⟨Z968,Z5541,Z968,Z968⟩,⟨Z1864,(R Z6925 u6 6),Z1864,Z1864⟩,Z2675,Z3715⟩⟩,⟨⟨⟨Z159,Z4745,Z159,Z159⟩,⟨(R u96 Z1241 96),(R Z6038 u6 6),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2110,(R (R Z7193 u13 13) u77 77),Z2110,Z2110⟩,(R u122 Z2985 122)⟩,⟨⟨Z404,Z5015,Z404,Z404⟩,⟨(R u32 Z1520 32),(R (R Z6346 u13 13) u77 77),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2286 112),(R (R Z7401 u13 13) u77 77),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3167⟩,⟨⟨Z671,Z5306,Z671,Z671⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6751,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2482 112),Z7593,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3488⟩,⟨⟨Z1017,Z5671,Z1017,Z1017⟩,⟨Z1924,(R Z6994 u6 6),Z1924,Z1924⟩,Z2750,Z3816⟩⟩,⟨⟨⟨Z183,Z4828,Z183,Z183⟩,⟨(R u89 Z1336 89),(R (R (R Z6110 u7 7) u13 13) u77 77),(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨(R u122 Z2165 122),Z7261,(R u122 Z2165 122),(R u122 Z2165 122)⟩,(R u123 Z3033 123)⟩,⟨⟨Z488,Z5067,Z488,Z488⟩,⟨(R u96 Z1561 96),(R Z6420 u37 37),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2351 48),(R (R (R Z7445 u13 13) u37 37) u77 77),(R u48 Z2351 48),(R u48 Z2351 48)⟩,(R u123 Z3250 123)⟩,⟨⟨(R Z774 u77 77),Z5375,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z6792 u13 13) u77 77),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2554 113),(R Z7797 u37 37),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3564⟩,⟨⟨Z1039,Z5746,Z1039,Z1039⟩,⟨Z1971,(R (R (R Z7053 u7 7) u13 13) u77 77),Z1971,Z1971⟩,Z2781,Z3863⟩⟩,⟨⟨⟨Z290,Z4897,Z290,Z290⟩,⟨(R u123 (R u89 Z1390 89) 123),Z6196,(R u123 (R u89 Z1390 89) 123),(R u123 (R u89 Z1390 89) 123)⟩,⟨Z2202,(R (R Z7301 u13 13) u77 77),Z2202,Z2202⟩,(R Z3077 u59 59)⟩,⟨⟨Z511,Z5166,Z511,Z511⟩,⟨(R u96 Z1607 96),(R Z6572 u37 37),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2390 112),(R (R (R Z7467 u13 13) u37 37) u77 77),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3337⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5476,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1822,(R Z6848 u37 37),Z1822,Z1822⟩,Z2645,Z3642⟩,⟨⟨(R Z1144 u85 85),Z5841,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2019,(R Z7085 u7 7),Z2019,Z2019⟩,Z2818,Z4124⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4292,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 Z1149 21),Z5862,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z2025,(R Z7091 u7 7),Z2025,Z2025⟩,Z2827⟩,⟨⟨(R Z296 u69 69),Z4909,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u89 Z1400 89),Z6240,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2224,Z7313,Z2224,Z2224⟩,(R u122 Z3092 122)⟩,⟨⟨Z531,Z5189,Z531,Z531⟩,⟨(R u32 Z1636 32),Z6600,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2408 48),(R (R Z7475 u13 13) u77 77),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3355⟩,⟨⟨(R Z930 u81 81),Z5497,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1846,Z6870,Z1846,Z1846⟩,(R (R Z2650 u50 50) u51 51),Z3651⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4624,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u32 Z1210 32),Z5968,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2065 112),(R Z7162 u7 7),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z2865⟩,⟨⟨Z353,Z4973,Z353,Z353⟩,⟨(R u96 Z1452 96),(R (R Z6314 u13 13) u77 77),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2255 48),Z7369,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3140⟩,⟨⟨Z564,Z5260,Z564,Z564⟩,⟨(R u96 Z1657 96),(R (R (R Z6716 u6 6) u13 13) u77 77),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2471 48),Z7533,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3437⟩,⟨⟨(R Z985 u81 81),Z5566,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1869,(R (R (R Z6937 u6 6) u13 13) u77 77),Z1869,Z1869⟩,Z2680,Z3759⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4758,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u89 Z1281 89),(R Z6062 u6 6),(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R Z2134 u121 121),(R (R Z7198 u13 13) u77 77),(R Z2134 u121 121),(R Z2134 u121 121)⟩,(R u122 Z2991 122)⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z5030,(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,⟨(R u32 Z1534 32),Z6376,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2327,(R (R Z7406 u13 13) u77 77),Z2327,Z2327⟩,(R u122 Z3189 122)⟩,⟨⟨(R Z720 u77 77),Z5323,(R Z720 u77 77),(R Z720 u77 77)⟩,⟨Z1756,(R Z6771 u37 37),Z1756,Z1756⟩,⟨(R u113 Z2506 113),(R Z7741 u37 37),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3496⟩,⟨⟨Z1024,Z5704,Z1024,Z1024⟩,⟨Z1953,(R (R Z7015 u6 6) u37 37),Z1953,Z1953⟩,(R (R Z2759 u50 50) u53 53),Z3823⟩⟩,⟨⟨⟨Z189,Z4857,Z189,Z189⟩,⟨(R u122 (R u89 Z1342 89) 122),(R Z6132 u7 7),(R u122 (R u89 Z1342 89) 122),(R u122 (R u89 Z1342 89) 122)⟩,⟨(R u122 Z2172 122),(R Z7271 u37 37),(R u122 Z2172 122),(R u122 Z2172 122)⟩,(R u123 Z3044 123)⟩,⟨⟨Z497,Z5072,Z497,Z497⟩,⟨(R u32 Z1580 32),Z6534,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2363 48),(R (R Z7452 u13 13) u77 77),(R u48 Z2363 48),(R u48 Z2363 48)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5414,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1799,Z6800,Z1799,Z1799⟩,⟨(R u113 Z2602 113),(R Z7814 u37 37),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3614⟩,⟨⟨Z1095,Z5767,Z1095,Z1095⟩,⟨Z1994,(R (R (R Z7068 u7 7) u13 13) u77 77),Z1994,Z1994⟩,Z2786,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4416,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1181,Z5870,Z1181,Z1181⟩,⟨Z2029,(R (R Z7129 u7 7) u37 37),Z2029,Z2029⟩,Z2832⟩,⟨⟨Z331,Z4923,Z331,Z331⟩,⟨(R u123 Z1406 123),(R Z6264 u37 37),(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨(R u123 Z2229 123),Z7319,(R u123 Z2229 123),(R u123 Z2229 123)⟩,Z3108⟩,⟨⟨Z541,Z5211,Z541,Z541⟩,⟨(R u96 Z1645 96),(R Z6612 u37 37),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2429 112),Z7491,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3393⟩,⟨⟨(R Z934 u81 81),Z5508,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1852,(R (R Z6896 u6 6) u7 7),Z1852,Z1852⟩,Z2664,Z3675⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4716,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u32 Z1219 32),Z5994,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2073 112),Z7174,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z2878⟩,⟨⟨(R Z378 u7 7),Z4995,(R Z378 u7 7),(R Z378 u7 7)⟩,⟨Z1466,(R (R Z6324 u13 13) u77 77),Z1466,Z1466⟩,⟨(R u112 Z2273 112),(R Z7373 u37 37),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3147⟩,⟨⟨Z590,Z5267,Z590,Z590⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6734 u7 7),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2475 112),(R Z7545 u37 37),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3455⟩,⟨⟨Z992,Z5581,Z992,Z992⟩,⟨Z1905,(R (R (R Z6941 u6 6) u13 13) u77 77),Z1905,Z1905⟩,(R u113 Z2718 113),Z3793⟩⟩,⟨⟨⟨Z175,Z4764,Z175,Z175⟩,⟨(R (R u89 (R Z1304 u81 81) 89) u121 121),(R Z6078 u6 6),(R (R u89 (R Z1304 u81 81) 89) u121 121),(R (R u89 (R Z1304 u81 81) 89) u121 121)⟩,⟨Z2140,Z7209,Z2140,Z2140⟩,(R u122 (R Z2995 u121 121) 122)⟩,⟨⟨Z471,Z5053,Z471,Z471⟩,⟨(R u96 Z1548 96),Z6398,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2335,(R (R Z7414 u13 13) u77 77),Z2335,Z2335⟩,(R u122 Z3202 122)⟩,⟨⟨Z743,Z5333,Z743,Z743⟩,⟨Z1762,(R (R Z6783 u13 13) u77 77),Z1762,Z1762⟩,⟨(R u113 Z2513 113),Z7758,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3503⟩,⟨⟨Z1030,Z5716,Z1030,Z1030⟩,⟨Z1957,(R Z7026 u6 6),Z1957,Z1957⟩,Z2769,Z3830⟩⟩,⟨⟨⟨Z193,Z4865,Z193,Z193⟩,⟨(R u122 Z1352 122),(R (R Z6140 u7 7) u37 37),(R u122 Z1352 122),(R u122 Z1352 122)⟩,⟨(R u122 Z2179 122),Z7289,(R u122 Z2179 122),(R u122 Z2179 122)⟩,(R u123 (R Z3048 u121 121) 123)⟩,⟨⟨Z504,Z5128,Z504,Z504⟩,⟨(R u96 Z1600 96),Z6548,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2377 112),(R (R Z7456 u13 13) u77 77),(R u112 Z2377 112),(R u112 Z2377 112)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5427,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1812,Z6809,Z1812,Z1812⟩,(R u123 (R u113 Z2612 113) 123),Z3620⟩,⟨⟨Z1137,Z5807,Z1137,Z1137⟩,⟨Z2010,(R (R (R (R Z7074 u7 7) u13 13) u37 37) u77 77),Z2010,Z2010⟩,Z2797,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z4552,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1195 u85 85),(R (R Z5895 u13 13) u77 77),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u48 Z2044 48),(R (R Z7145 u7 7) u37 37),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z2836⟩,⟨⟨Z336,Z4933,Z336,Z336⟩,⟨(R u32 Z1430 32),Z6292,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2233,(R Z7354 u37 37),Z2233,Z2233⟩,Z3115⟩,⟨⟨Z550,Z5230,Z550,Z550⟩,⟨(R u96 Z1649 96),Z6636,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2433 112),Z7522,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3399⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5538,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1859,(R Z6911 u6 6),Z1859,Z1859⟩,Z2672,Z3707⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4734,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u96 Z1235 96),Z6012,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2084,(R (R Z7188 u13 13) u77 77),Z2084,Z2084⟩,Z2892⟩,⟨⟨Z385,Z5002,Z385,Z385⟩,⟨(R u89 Z1499 89),(R (R Z6332 u13 13) u77 77),(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u112 Z2280 112),Z7379,(R u112 Z2280 112),(R u112 Z2280 112)⟩,(R Z3156 u121 121)⟩,⟨⟨Z614,Z5290,Z614,Z614⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6747 u7 7),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2479 112),Z7563,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3464⟩,⟨⟨Z1005,Z5649,Z1005,Z1005⟩,⟨(R Z1920 u69 69),(R Z6955 u6 6),(R Z1920 u69 69),(R Z1920 u69 69)⟩,Z2734,Z3810⟩⟩,⟨⟨⟨Z180,Z4802,Z180,Z180⟩,⟨(R (R Z1330 u25 25) u58 58),(R Z6104 u7 7),(R (R Z1330 u25 25) u58 58),(R (R Z1330 u25 25) u58 58)⟩,⟨(R Z2159 u58 58),Z7221,(R Z2159 u58 58),(R Z2159 u58 58)⟩,(R u123 Z3030 123)⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z5062,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1558 96),Z6414,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R Z2344 u77 77),(R (R Z7418 u13 13) u77 77),(R Z2344 u77 77),(R Z2344 u77 77)⟩,(R Z3236 u59 59)⟩,⟨⟨Z768,Z5357,Z768,Z768⟩,⟨(R (R Z1786 u33 33) u51 51),(R (R Z6787 u13 13) u77 77),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u113 Z2551 113),(R Z7770 u37 37),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3512⟩,⟨⟨Z1036,Z5739,Z1036,Z1036⟩,⟨Z1962,(R Z7039 u7 7),Z1962,Z1962⟩,Z2776,Z3860⟩⟩,⟨⟨⟨Z287,Z4892,Z287,Z287⟩,⟨Z1377,(R Z6152 u7 7),Z1377,Z1377⟩,⟨Z2191,(R (R Z7298 u13 13) u77 77),Z2191,Z2191⟩,(R (R Z3073 u58 58) u59 59)⟩,⟨⟨Z508,Z5143,Z508,Z508⟩,⟨(R u96 Z1604 96),Z6567,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2387 112),(R (R (R Z7462 u13 13) u37 37) u77 77),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3331⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5459,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨Z1817,Z6841,Z1817,Z1817⟩,(R u123 (R u113 Z2616 113) 123),Z3637⟩,⟨⟨Z1141,Z5816,Z1141,Z1141⟩,⟨Z2016,(R (R (R Z7078 u7 7) u13 13) u77 77),Z2016,Z2016⟩,(R (R Z2810 u51 51) u53 53),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z4572,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1199,(R Z5960 u7 7),Z1199,Z1199⟩,⟨(R u48 Z2050 48),(R Z7152 u7 7),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z2840⟩,⟨⟨(R Z348 u69 69),Z4942,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u96 Z1444 96),(R (R Z6300 u13 13) u77 77),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2243 48),Z7363,(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R u57 Z3124 57)⟩,⟨⟨Z560,Z5250,Z560,Z560⟩,⟨(R u96 Z1653 96),Z6672,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2437 112),Z7527,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3427⟩,⟨⟨Z969,Z5543,Z969,Z969⟩,⟨Z1865,(R Z6931 u6 6),Z1865,Z1865⟩,Z2676,Z3733⟩⟩,⟨⟨⟨Z160,Z4746,Z160,Z160⟩,⟨(R u96 Z1242 96),(R (R (R Z6041 u6 6) u13 13) u77 77),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2113,(R (R (R Z7194 u13 13) u37 37) u77 77),Z2113,Z2113⟩,(R u122 Z2987 122)⟩,⟨⟨Z405,Z5017,Z405,Z405⟩,⟨(R u32 Z1522 32),(R (R Z6348 u13 13) u77 77),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2287 112),(R (R Z7402 u13 13) u77 77),(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R Z3179 u58 58)⟩,⟨⟨(R (R Z693 u6 6) u13 13),Z5308,(R (R Z693 u6 6) u13 13),(R (R Z693 u6 6) u13 13)⟩,⟨Z1749,(R Z6756 u37 37),Z1749,Z1749⟩,⟨(R u112 Z2483 112),Z7619,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3489⟩,⟨⟨Z1018,Z5679,Z1018,Z1018⟩,⟨Z1936,(R Z7000 u6 6),Z1936,Z1936⟩,Z2754,Z3817⟩⟩,⟨⟨⟨Z185,Z4833,Z185,Z185⟩,⟨(R u122 (R u89 Z1337 89) 122),(R Z6114 u7 7),(R u122 (R u89 Z1337 89) 122),(R u122 (R u89 Z1337 89) 122)⟩,⟨Z2167,Z7264,Z2167,Z2167⟩,(R u123 Z3034 123)⟩,⟨⟨Z489,Z5068,Z489,Z489⟩,⟨(R u32 Z1575 32),Z6424,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2352 48),(R (R Z7446 u13 13) u77 77),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3261⟩,⟨⟨Z775,Z5376,Z775,Z775⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6793,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2555 113),(R Z7798 u37 37),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3566⟩,⟨⟨Z1040,Z5748,Z1040,Z1040⟩,⟨Z1972,(R Z7054 u7 7),Z1972,Z1972⟩,Z2782,Z3864⟩⟩,⟨⟨⟨Z292,Z4900,Z292,Z292⟩,⟨(R u123 Z1395 123),Z6198,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨Z2204,(R (R Z7302 u13 13) u77 77),Z2204,Z2204⟩,(R Z3078 u58 58)⟩,⟨⟨Z512,Z5172,Z512,Z512⟩,⟨(R u96 Z1608 96),Z6578,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2401,(R (R Z7468 u13 13) u77 77),Z2401,Z2401⟩,Z3339⟩,⟨⟨Z920,Z5480,Z920,Z920⟩,⟨Z1828,Z6855,Z1828,Z1828⟩,Z2646,Z3644⟩,⟨⟨(R Z1145 u85 85),Z5842,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2021,(R Z7086 u7 7),Z2021,Z2021⟩,Z2819,Z4212⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23732 ok23732)
