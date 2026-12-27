import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s28837 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408225) (lf 13288128538) (lf 57349)) (node (lf 12081004709) (lf 7822338305145354944536) (lf 12081004709) (lf 12081004709)) (node (lf 1486230763086635018) (lf 8043744281021662281772) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 16846266603) (lf 111061479538714) (lf 16846266603) (lf 16846266603))) (node (node (lf 1171595) (lf 878300894658461736) (lf 15839313990) (lf 1171595)) (node (lf 11879702695) (lf 9297996768450533867548) (lf 11879702695) (lf 11879702695)) (node (lf 5436448785) (lf 7822338320538517733428) (lf 5436448785) (lf 5436448785)) (node (lf 66528440148023) (lf 14093918290) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 82209907356971112272592904) (lf 7822176171160722800656) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 3825655849) (lf 9298122870339612098590) (lf 3825655849) (lf 3825655849)) (node (lf 5973385289) (lf 1116994970625966138) (lf 5973385289) (lf 5973385289)) (node (lf 115457138711704186097745982) (lf 7748272096877392019464) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 10330573015638421438472) (lf 6862900447727854010392) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 12819292335) (lf 9150512894450206359592) (lf 12819292335) (lf 12819292335)) (node (lf 8523604059) (lf 90169080553480) (lf 8523604059) (lf 8523604059)) (node (lf 3326247) (lf 1108015260101427212) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1409392645) (lf 3342711) (lf 115459727441970) (lf 1409392645)) (node (lf 3288670247) (lf 7822131141761518780444) (lf 3288670247) (lf 3288670247)) (node (lf 1495245659191222284) (lf 8043618181331607306286) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 1080994218401956012) (lf 1343617) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 112709673787531) (lf 954873085252239432) (lf 16779149434) (lf 112709673787531)) (node (lf 3288719377) (lf 963856090620674076) (lf 3288719377) (lf 3288719377)) (node (lf 50033618231379) (lf 9297996782744185028662) (lf 50033618231379) (lf 50033618231379)) (node (lf 13872528070710259286072) (lf 16778535034) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 5570207763) (lf 7822203192758487072784) (lf 5570207763) (lf 5570207763)) (node (lf 12416524441) (lf 774711503340535848) (lf 12416524441) (lf 12416524441)) (node (lf 1794139) (lf 9298239987019668127816) (lf 1794139) (lf 1794139)) (node (lf 3293443) (lf 1125990075923906568) (lf 3293443) (lf 3293443))) (node (node (lf 50031738707979) (lf 7600815246673852039192) (lf 50031738707979) (lf 50031738707979)) (node (lf 1564833) (lf 1134999473530830888) (lf 1564833) (lf 1564833)) (node (lf 778321) (lf 909815644810723340) (lf 778321) (lf 778321)) (node (lf 3506487) (lf 91268994875406) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1630343) (lf 3473789) (lf 134153975922762) (lf 1630343)) (node (lf 11745468555) (lf 7379472334386467536924) (lf 11745468555) (lf 11745468555)) (node (lf 43435743043599) (lf 9150512897748741242926) (lf 43435743043599) (lf 43435743043599)) (node (lf 1080995317913796814) (lf 11141128230) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 43432789811215) (lf 6641512492847125954576) (lf 43432789811215) (lf 43432789811215)) (node (lf 32439284441139) (lf 7895990176750040891422) (lf 32439284441139) (lf 32439284441139)) (node (lf 1531274456747122708) (lf 9298122883533751631926) (lf 1531274456747122708) (lf 1531274456747122708)) (node (lf 139105067229403) (lf 1157555959674814538) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 86321931657363) (lf 7600896307069098344464) (lf 86321931657363) (lf 86321931657363)) (node (lf 4094124061) (lf 7896017203845363302440) (lf 4094124061) (lf 4094124061)) (node (lf 138003676356811) (lf 8855419053356566134862) (lf 138003676356811) (lf 138003676356811)) (node (lf 3408145) (lf 1126029658342506504) (lf 3408145) (lf 3408145))) (node (node (lf 103914386137229) (lf 6862972505321892069400) (lf 103914386137229) (lf 103914386137229)) (node (lf 1630279) (lf 8855247897879028072492) (lf 1630279) (lf 1630279)) (node (lf 2105565) (lf 9530515470) (lf 2105565) (lf 2105565)) (node (lf 3342663) (lf 1062964970310483982) (lf 3342663) (lf 3342663)))) (node (node (node (lf 110512261243017) (lf 878287699444989976) (lf 135251071254566) (lf 110512261243017)) (node (lf 15906250925) (lf 8043591149838238384156) (lf 15906250925) (lf 15906250925)) (node (lf 131405532717199) (lf 7822239241346715402292) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846315731) (lf 141300532297778) (lf 16846315731) (lf 16846315731))) (node (node (lf 113811198828687) (lf 6862891436130552741904) (lf 113811198828687) (lf 113811198828687)) (node (lf 1098981675520925844) (lf 9150422816960100646942) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 12618104422856315822162) (lf 8043708259921224646714) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 139105067245805) (lf 1157560360137310318) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12282224793) (lf 6198808653873847435288) (lf 12282224793) (lf 12282224793)) (node (lf 16980091053) (lf 7527172394363048755240) (lf 16980091053) (lf 16980091053)) (node (lf 8389369933) (lf 9150666044325327929434) (lf 8389369933) (lf 8389369933)) (node (lf 3375389) (lf 909817294078165004) (lf 3375389) (lf 3375389))) (node (node (lf 14966579343) (lf 7527091320773662916632) (lf 14966579343) (lf 14966579343)) (node (lf 8486466154191170060422) (lf 7527172396562072010796) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911047) (lf 909815645347594260) (lf 16040911047) (lf 16040911047)) (node (lf 3227987) (lf 111060607123476) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 155655) (lf 3514795) (lf 15972810778) (lf 155655)) (node (lf 1324083581899038726) (lf 7896161310237346398232) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 113813212455051) (lf 1080958477025542188) (lf 113813212455051) (lf 113813212455051)) (node (lf 16040943819) (lf 15839010842) (lf 16040943819) (lf 16040943819))) (node (node (lf 15944059559947) (lf 107213659029544) (lf 130855440597066) (lf 15944059559947)) (node (lf 12819226791) (lf 7896107269240841109532) (lf 12819226791) (lf 12819226791)) (node (lf 14027448525) (lf 7896161325630509187124) (lf 14027448525) (lf 14027448525)) (node (lf 136905775538391) (lf 1933441) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 79724190736521) (lf 6641602564839673528336) (lf 79724190736521) (lf 79724190736521)) (node (lf 3825639449) (lf 981871588641816606) (lf 3825639449) (lf 3825639449)) (node (lf 5973286937) (lf 7896134315027861192776) (lf 5973286937) (lf 5973286937)) (node (lf 1056893) (lf 9224011622776840503304) (lf 1056893) (lf 1056893))) (node (node (lf 10268876937) (lf 7895918115857467949080) (lf 10268876937) (lf 10268876937)) (node (lf 516157) (lf 8043735271623384268840) (lf 516157) (lf 516157)) (node (lf 6376054815) (lf 134151224229896) (lf 6376054815) (lf 6376054815)) (node (lf 3457325) (lf 666610813532012558) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4764803079) (lf 3506553) (lf 13288898630) (lf 4764803079)) (node (lf 97318121824421) (lf 9150296715071022415900) (lf 97318121824421) (lf 97318121824421)) (node (lf 121509793849485) (lf 7600959373956556062766) (lf 121509793849485) (lf 121509793849485)) (node (lf 69826572574799) (lf 111061681578058) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 95118293082253) (lf 954875284275494988) (lf 16510779510) (lf 95118293082253)) (node (lf 3288670225) (lf 981870489130188828) (lf 3288670225) (lf 3288670225)) (node (lf 120410953392339) (lf 8855337975369133785142) (lf 120410953392339) (lf 120410953392339)) (node (lf 1153058410315284664) (lf 1157540566243360838) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1220755) (lf 783705508455759888) (lf 1220755) (lf 1220755)) (node (lf 33539064487963) (lf 7527055300772736909352) (lf 33539064487963) (lf 33539064487963)) (node (lf 67626341195803) (lf 8043708269816829296716) (lf 67626341195803) (lf 67626341195803)) (node (lf 3416479) (lf 111059801817096) (lf 3416479) (lf 3416479))) (node (node (lf 1286173) (lf 6420241640352802766872) (lf 1286173) (lf 1286173)) (node (lf 1548449) (lf 7527055302971760164908) (lf 1548449) (lf 1548449)) (node (lf 729169) (lf 1157555955514064908) (lf 729169) (lf 729169)) (node (lf 3375425) (lf 9529868302) (lf 3375425) (lf 3375425)))) (node (node (node (lf 22541666230281) (lf 3383707) (lf 1126015366570393682) (lf 22541666230281)) (node (lf 102266259734666) (lf 8043555121041219354652) (lf 102266259734666) (lf 102266259734666)) (node (lf 100949364644900102929465414) (lf 954858786970566702) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1076488969238724782) (lf 1157536166049300518) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 81604190059559036492267526) (lf 7526956208386795044880) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1482805) (lf 6862999530218191224862) (lf 1482805) (lf 1482805)) (node (lf 121510330785941) (lf 9298140897932261146678) (lf 121510330785941) (lf 121510330785941)) (node (lf 1135045111048913114) (lf 141303083581522) (lf 1135045111048913114) (lf 1135045111048913114))) (node (node (lf 99516339658901) (lf 7822320286348798918672) (lf 99516339658901) (lf 99516339658901)) (node (lf 8389107765) (lf 7379517376979811090472) (lf 8389107765) (lf 8389107765)) (node (lf 1126021967399051474) (lf 9150666037728258162766) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3522833) (lf 78074720927756) (lf 3522833) (lf 3522833))) (node (node (lf 990895282853224588) (lf 7822203197156533583896) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12027664488512367419398) (lf 7527091331768779194412) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 1777825) (lf 1157540562485264398) (lf 1777825) (lf 1777825)) (node (lf 3244363) (lf 747687708029403156) (lf 3244363) (lf 3244363)))) (node (node (node (lf 900812294652502150) (lf 927848735823216664) (lf 8781559997477323096102) (lf 900812294652502150)) (node (lf 12684992653) (lf 7527091322972686172188) (lf 12684992653) (lf 12684992653)) (node (lf 8781650092566125297862) (lf 7527109350565335220276) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104933028053) (lf 17248911410) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 7600842271574581174410) (lf 8043483056850111528976) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 65424633258023) (lf 7896107270340352737310) (lf 65424633258023) (lf 65424633258023)) (node (lf 14564384967) (lf 7896161328929044070458) (lf 14564384967) (lf 14564384967)) (node (lf 139105067180221) (lf 141303754948726) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14429905049) (lf 7379400274593406222360) (lf 14429905049) (lf 14429905049)) (node (lf 4228341807) (lf 8043681228427855724584) (lf 4228341807) (lf 4228341807)) (node (lf 14832853197) (lf 1135026961321525338) (lf 14832853197) (lf 14832853197)) (node (lf 3490077) (lf 1125990076192342028) (lf 3490077) (lf 3490077))) (node (node (lf 270367) (lf 8043600154838469885976) (lf 270367) (lf 270367)) (node (lf 4899528713) (lf 8043681230626878980140) (lf 4899528713) (lf 4899528713)) (node (lf 15503777959) (lf 141303619944468) (lf 15503777959) (lf 15503777959)) (node (lf 3375445) (lf 16375775252) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1204359) (lf 3260783) (lf 1126008766681628698) (lf 1204359)) (node (lf 127005338443943) (lf 1080947481909264408) (lf 127005338443943) (lf 127005338443943)) (node (lf 129207314768011) (lf 7822230230848925761582) (lf 129207314768011) (lf 129207314768011)) (node (lf 1925323) (lf 141303753916442) (lf 1925323) (lf 1925323))) (node (node (lf 24740957921293) (lf 900827139937992756) (lf 15839412306) (lf 24740957921293)) (node (lf 16040583343) (lf 8043699236229295472668) (lf 16040583343) (lf 16040583343)) (node (lf 14027432137) (lf 981883683269722164) (lf 14027432137) (lf 14027432137)) (node (lf 136905775308983) (lf 15972966510) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 6493974569610265067656) (lf 7822194185559232315408) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 8120639513) (lf 6420241649148895789096) (lf 8120639513) (lf 8120639513)) (node (lf 16711885015) (lf 927851482857455688) (lf 16711885015) (lf 16711885015)) (node (lf 2105593) (lf 90169080496136) (lf 2105593) (lf 2105593))) (node (node (lf 101715094446217) (lf 9297870665461944008728) (lf 101715094446217) (lf 101715094446217)) (node (lf 466993) (lf 9298122875837170237480) (lf 466993) (lf 466993)) (node (lf 14967070935) (lf 725160913262510092) (lf 14967070935) (lf 14967070935)) (node (lf 3227955) (lf 9529671694) (lf 3227955) (lf 3227955)))) (node (node (node (lf 9597689991) (lf 3244411) (lf 15973253230) (lf 9597689991)) (node (lf 97318121808009) (lf 7379454319987958022172) (lf 97318121808009) (lf 97318121808009)) (node (lf 990906280989769868) (lf 9150485876150976970798) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1648386740367253582) (lf 16375906337) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 774704907479523466) (lf 119859854688346) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11879702673) (lf 7379454321087469649950) (lf 11879702673) (lf 11879702673)) (node (lf 8043744303020015894674) (lf 918834387998048310) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056315) (lf 1157555959406379078) (lf 2056315) (lf 2056315))) (node (node (lf 46732801122323) (lf 7822230214356251344912) (lf 46732801122323) (lf 46732801122323)) (node (lf 94905178124558541550665754) (lf 8855220874082240544808) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 67626072629275) (lf 1117004866230616140) (lf 67626072629275) (lf 67626072629275)) (node (lf 3547567) (lf 16375676936) (lf 3547567) (lf 3547567))) (node (node (lf 33537051025421) (lf 7379472332187444281368) (lf 33537051025421) (lf 33537051025421)) (node (lf 2105529) (lf 6715425585324827770924) (lf 2105529) (lf 2105529)) (node (lf 106390194915959185433296928) (lf 141296773840910) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3506497) (lf 108861181181966) (lf 3506497) (lf 3506497)))) (node (node (node (lf 79790579942186610048679940) (lf 3506559) (lf 11140481062) (lf 79790579942186610048679940)) (node (lf 128655344124042) (lf 7822203199355556839452) (lf 128655344124042) (lf 128655344124042)) (node (lf 114912858300615) (lf 981880384734838830) (lf 114912858300615) (lf 114912858300615)) (node (lf 9445818464107209818288) (lf 141303083221030) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 113809185431687) (lf 8043465042451602014224) (lf 113809185431687) (lf 113809185431687)) (node (lf 134702591025317) (lf 8043600158137004769310) (lf 134702591025317) (lf 134702591025317)) (node (lf 990910679573217428) (lf 9298276005921082507318) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 9298289549712696230074) (lf 130857722298401) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 954848893111279762) (lf 918813497277120528) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12685107381) (lf 8855256902879259574312) (lf 12685107381) (lf 12685107381)) (node (lf 1810525) (lf 9298122900026426048596) (lf 1810525) (lf 1810525)) (node (lf 3424537) (lf 738671712144621580) (lf 3424537) (lf 3424537))) (node (node (lf 52228882915343) (lf 7379508360984463310872) (lf 52228882915343) (lf 52228882915343)) (node (lf 118211393167559) (lf 819749698637578284) (lf 118211393167559) (lf 118211393167559)) (node (lf 1925351) (lf 1157555955648282638) (lf 1925351) (lf 1925351)) (node (lf 3391821) (lf 945846091634065428) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1812045835) (lf 878294296783290396) (lf 1933362) (lf 1812045835)) (node (lf 130304007577765) (lf 9150404801462079504412) (lf 130304007577765) (lf 130304007577765)) (node (lf 8781650092566125265038) (lf 8043618184630142189620) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1135043461982863572) (lf 141304022384690) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 9346855575561) (lf 7895918111459421437968) (lf 9346855575561) (lf 9346855575561)) (node (lf 135802102669479) (lf 918821193858514974) (lf 135802102669479) (lf 135802102669479)) (node (lf 16577650899) (lf 9298122885732774887482) (lf 16577650899) (lf 16577650899)) (node (lf 9445872513900345131196) (lf 738667313829609480) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14429905031) (lf 8043483061248158040088) (lf 14429905031) (lf 14429905031)) (node (lf 4228309023) (lf 7600977385056530694184) (lf 4228309023) (lf 4228309023)) (node (lf 16980353237) (lf 1135043453995942008) (lf 16980353237) (lf 16980353237)) (node (lf 3440927) (lf 111060070252556) (lf 3440927) (lf 3440927))) (node (node (lf 1319071) (lf 8043618169236979400728) (lf 1319071) (lf 1319071)) (node (lf 118761216090310) (lf 7896125292435443646508) (lf 118761216090310) (lf 118761216090310)) (node (lf 925737) (lf 91270269943834) (lf 925737) (lf 925737)) (node (lf 3539285) (lf 111061680865306) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1597587) (lf 3482023) (lf 1126035154961088538) (lf 1597587)) (node (lf 1035923583082487942) (lf 6420178592157042720796) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8634058124478159274122) (lf 7822239238048180518958) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507057627309) (lf 11006263329) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 80999653353768227677749252) (lf 107214464335924) (lf 137453047332946) (lf 80999653353768227677749252)) (node (lf 8781505959783715618958) (lf 7896161312436369653788) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027399313) (lf 7822257256844736544822) (lf 14027399313) (lf 14027399313)) (node (lf 1117028513516011702) (lf 2105588) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 7674638256168252833928) (lf 6715398548333900709904) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16711622839) (lf 7527046293573482151976) (lf 16711622839) (lf 16711622839)) (node (lf 14564368537) (lf 9298122893429356281928) (lf 14564368537) (lf 14564368537)) (node (lf 3227907) (lf 909817293809729544) (lf 3227907) (lf 3227907))) (node (node (lf 32437673631771) (lf 6641584554839210524696) (lf 32437673631771) (lf 32437673631771)) (node (lf 96718788214909369626001440) (lf 9298239969427482083368) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967038111) (lf 1157516373094875148) (lf 14967038111) (lf 14967038111)) (node (lf 3391797) (lf 129753379094542) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1171591) (lf 3375485) (lf 945864784405479494) (lf 1171591)) (node (lf 828755251310133384) (lf 756690507761254428) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1062970472298815628) (lf 7822347324439237607470) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 132507192058063) (lf 141304022728826) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 918828892453732493) (lf 5829855753602429288464) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16174686381) (lf 8043555122140730982430) (lf 16174686381) (lf 16174686381)) (node (lf 1744981) (lf 7896161326730020814902) (lf 1744981) (lf 1744981)) (node (lf 69827243499579) (lf 1157540566511796298) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 46732801155093) (lf 7527091316375616405520) (lf 46732801155093) (lf 46732801155093)) (node (lf 137451705696443) (lf 7379508369780556333096) (lf 137451705696443) (lf 137451705696443)) (node (lf 138003542139091) (lf 8855401038958056620110) (lf 138003542139091) (lf 138003542139091)) (node (lf 3244301) (lf 8781559980984648679432) (lf 3244301) (lf 3244301))) (node (node (lf 85837127537679366701088780) (lf 7895981166252251250712) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 9445588753034933305504) (lf 7600869300864496861228) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2105567) (lf 1157516373229092878) (lf 2105567) (lf 2105567)) (node (lf 3211591) (lf 130851414065166) (lf 3211591) (lf 3211591)))) (node (node (node (lf 110512261111943) (lf 878294295977984016) (lf 115459861659686) (lf 110512261111943)) (node (lf 1351112876781576204) (lf 7527082315773431414812) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 131405532717255) (lf 1135002772065714222) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846332147) (lf 1157560355305472038) (lf 16846332147) (lf 16846332147))) (node (node (lf 96217938911371) (lf 684626316653428752) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702859460757) (lf 7822257243650597011486) (lf 134702859460757) (lf 134702859460757)) (node (lf 48934106587207) (lf 8855337977568157040698) (lf 48934106587207) (lf 48934106587207)) (node (lf 1711438235534573628) (lf 137454792163361) (lf 1711438235534573628) (lf 1711438235534573628))) (node (node (lf 10671562899) (lf 9298122862643030704144) (lf 10671562899) (lf 10671562899)) (node (lf 12685058221) (lf 7600896320263237877800) (lf 12685058221) (lf 12685058221)) (node (lf 6241869853) (lf 9150666042126304673878) (lf 6241869853) (lf 6241869853)) (node (lf 3244315) (lf 747674506507796492) (lf 3244315) (lf 3244315))) (node (node (lf 10551960982613844549658) (lf 7896017195049270280216) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 127007083520135) (lf 7822257251347178405932) (lf 127007083520135) (lf 127007083520135)) (node (lf 1925315) (lf 747686058761961492) (lf 1925315) (lf 1925315)) (node (lf 3457359) (lf 91269397528596) (lf 3457359) (lf 3457359)))) (node (node (node (lf 5033385995) (lf 981891931620196380) (lf 16778215474) (lf 5033385995)) (node (lf 8707709976289488437388) (lf 7822257242551085383708) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436465225) (lf 7822320306140008218676) (lf 5436465225) (lf 5436465225)) (node (lf 1135043461982617780) (lf 17248600134) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 44531361898505) (lf 6641584550441164013584) (lf 44531361898505) (lf 44531361898505)) (node (lf 16577388711) (lf 927828393113272350) (lf 16577388711) (lf 16577388711)) (node (lf 5973401685) (lf 9298140900131284402234) (lf 5973401685) (lf 5973401685)) (node (lf 69827243729007) (lf 738668413341253640) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 963870386017157254) (lf 6198817661073102192664) (lf 963870386017157254) (lf 963870386017157254)) (node (lf 8523341855) (lf 918826691416653864) (lf 8523341855) (lf 8523341855)) (node (lf 16980353181) (lf 725160912994074632) (lf 16980353181) (lf 16980353181)) (node (lf 3211559) (lf 16375709708) (lf 3211559) (lf 3211559))) (node (node (lf 99517413531813) (lf 7822320290746845429784) (lf 99517413531813) (lf 99517413531813)) (node (lf 972891882211819656) (lf 8043708252224643252268) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 8121098281) (lf 1056794) (lf 8121098281) (lf 8121098281)) (node (lf 3490139) (lf 11140382746) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 90117) (lf 3440993) (lf 13556596762) (lf 90117)) (node (lf 1368103) (lf 918817895323631640) (lf 1368103) (lf 1368103)) (node (lf 1486237360156401674) (lf 9298122878036193493036) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 15906726091) (lf 141300800765978) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624270987) (lf 878301994170105896) (lf 16376184902) (lf 13624270987)) (node (lf 11879702671) (lf 837755301054070812) (lf 11879702671) (lf 11879702671)) (node (lf 7583965257) (lf 7896125296833490157620) (lf 7583965257) (lf 7583965257)) (node (lf 69826975031351) (lf 17248698450) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 82209907429036952849072140) (lf 7895963147455695224848) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 3825655833) (lf 8855419026968287068190) (lf 3825655833) (lf 3825655833)) (node (lf 8120901717) (lf 1135009369135480890) (lf 8120901717) (lf 8120901717)) (node (lf 115457138711701987074490430) (lf 1062927586511929352) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 10330573028833030774804) (lf 7526983234382605828120) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 12819292319) (lf 9298086847040151207976) (lf 12819292319) (lf 12819292319)) (node (lf 6376087583) (lf 10805641224) (lf 6376087583) (lf 6376087583)) (node (lf 3424553) (lf 1126029658610941964) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1105927) (lf 3375481) (lf 16375906354) (lf 1105927)) (node (lf 2751782921) (lf 7895918118056491204636) (lf 2751782921) (lf 2751782921)) (node (lf 130306155323595) (lf 9297996778346138517550) (lf 130306155323595) (lf 130306155323595)) (node (lf 1135037413930401964) (lf 2105508) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 95118293049483) (lf 963880284506996808) (lf 16376512622) (lf 95118293049483)) (node (lf 7583703087) (lf 8855419025868775440412) (lf 7583703087) (lf 7583703087)) (node (lf 1522263958689046546) (lf 7822320307239519846454) (lf 1522263958689046546) (lf 1522263958689046546)) (node (lf 136905775554777) (lf 17249026170) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 3422773267) (lf 7895990169053459496976) (lf 3422773267) (lf 3422773267)) (node (lf 16711622825) (lf 6641611585233067819048) (lf 16711622825) (lf 16711622825)) (node (lf 51133398212635) (lf 1080973870188331080) (lf 51133398212635) (lf 51133398212635)) (node (lf 3318163) (lf 91268592222216) (lf 3318163) (lf 3318163))) (node (node (lf 85232590831888008332066826) (lf 7822176175558769311768) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 2105535) (lf 6641611587432091074604) (lf 2105535) (lf 2105535)) (node (lf 761945) (lf 1157540562351046668) (lf 761945) (lf 761945)) (node (lf 3522871) (lf 7305658328797149446158) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13356032135) (lf 3506557) (lf 1107996570014367818) (lf 13356032135)) (node (lf 12550774923) (lf 7527046286976412385308) (lf 12550774923) (lf 12550774923)) (node (lf 61029271330891) (lf 9298086850338686091310) (lf 61029271330891) (lf 61029271330891)) (node (lf 1080995317913796782) (lf 17248337958) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 43433863553039) (lf 6715299469142098378768) (lf 43433863553039) (lf 43433863553039)) (node (lf 1378131176279400466) (lf 8043564129339985739806) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 134704738771155) (lf 963870384271835190) (lf 134704738771155) (lf 134704738771155)) (node (lf 139105067229371) (lf 1157560357721391178) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 99516071190675) (lf 8043618164838932889616) (lf 99516071190675) (lf 99516071190675)) (node (lf 8389107771) (lf 8043591156435308150824) (lf 8389107771) (lf 8389107771)) (node (lf 138003407855819) (lf 9150566958536455831630) (lf 138003407855819) (lf 138003407855819)) (node (lf 3440913) (lf 639588114645499916) (lf 3440913) (lf 3440913))) (node (node (lf 846764701413179532) (lf 7379481339386699038744) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 47834058006599) (lf 9150395803058917769260) (lf 47834058006599) (lf 47834058006599)) (node (lf 1810593) (lf 17248141326) (lf 1810593) (lf 1810593)) (node (lf 3424585) (lf 81367216111636) (lf 3424585) (lf 3424585)))) (node (node (node (lf 756688309946753158) (lf 878294296514854936) (lf 137450094542886) (lf 756688309946753158)) (node (lf 12684992677) (lf 810733703289798684) (lf 12684992677) (lf 12684992677)) (node (lf 131406606491847) (lf 7896026217641687826484) (lf 131406606491847) (lf 131406606491847)) (node (lf 139104933028083) (lf 141300800766002) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 6420178585566483398790) (lf 7379400270195359711248) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1499191) (lf 9297996769550045495326) (lf 1499191) (lf 1499191)) (node (lf 12618104422856315822150) (lf 9150512904345811009594) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 139105067245789) (lf 1126030756914511905) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14429708441) (lf 6346382606463792283672) (lf 14429708441) (lf 14429708441)) (node (lf 16980091037) (lf 7600959370658021179432) (lf 16980091037) (lf 16980091037)) (node (lf 6241755165) (lf 9298239996915272777818) (lf 6241755165) (lf 6241755165)) (node (lf 3391773) (lf 945846091097194508) (lf 3391773) (lf 3391773))) (node (node (lf 14966841503) (lf 7600878297068635340824) (lf 14966841503) (lf 14966841503)) (node (lf 8486466157489704943750) (lf 7600959372857044434988) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911015) (lf 1157540562887917588) (lf 16040911015) (lf 16040911015)) (node (lf 3277139) (lf 115458653700116) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 155659) (lf 3539297) (lf 1998874) (lf 155659)) (node (lf 1324087979945549830) (lf 954846692342661144) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 120410282221707) (lf 7379508373079091216430) (lf 120410282221707) (lf 120410282221707)) (node (lf 1958123) (lf 17248911386) (lf 1958123) (lf 1958123))) (node (node (lf 42332338626571) (lf 878300894926897196) (lf 16376217674) (lf 42332338626571)) (node (lf 11745419407) (lf 8043681221830785957916) (lf 11745419407) (lf 11745419407)) (node (lf 14027448521) (lf 954862085505450036) (lf 14027448521) (lf 14027448521)) (node (lf 136905775538359) (lf 2105580) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 97316511015053) (lf 6715389541134645952528) (lf 97316511015053) (lf 97316511015053)) (node (lf 8120639541) (lf 1080950780444147742) (lf 8120639541) (lf 8120639541)) (node (lf 8120901657) (lf 8855365006862502707272) (lf 8120901657) (lf 8120901657)) (node (lf 1056889) (lf 738671711876186120) (lf 1056889) (lf 1056889))) (node (node (lf 12416393365) (lf 8043492068447412797464) (lf 12416393365) (lf 12416393365)) (node (lf 516153) (lf 954855488435683368) (lf 516153) (lf 516153)) (node (lf 8523604047) (lf 1157560353292206088) (lf 8523604047) (lf 8523604047)) (node (lf 3506477) (lf 81373390077966) (lf 3506477) (lf 3506477)))) (node (node (node (lf 2617368583) (lf 3539321) (lf 13557334090) (lf 2617368583)) (node (lf 101716168335525) (lf 9297870667660967264284) (lf 101716168335525) (lf 101716168335525)) (node (lf 130305886871693) (lf 7822320302841473335342) (lf 130305886871693) (lf 130305886871693)) (node (lf 69826572574767) (lf 141300801503306) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 112710479126669) (lf 981896882039767116) (lf 8781560015069509140550) (lf 112710479126669)) (node (lf 7583703057) (lf 1080949680932519964) (lf 7583703057) (lf 7583703057)) (node (lf 120410819158163) (lf 9150485880549023481910) (lf 120410819158163) (lf 120410819158163)) (node (lf 9445854497302812229816) (lf 129755660206113) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14161191059) (lf 6715425569931664982032) (lf 14161191059) (lf 14161191059)) (node (lf 67624059232283) (lf 7600842277067709333544) (lf 67624059232283) (lf 67624059232283)) (node (lf 67626072694859) (lf 8043735291414593568844) (lf 67626072694859) (lf 67626072694859)) (node (lf 3449251) (lf 115457848393736) (lf 3449251) (lf 3449251))) (node (node (lf 15944730714125) (lf 6641602569237720039448) (lf 15944730714125) (lf 15944730714125)) (node (lf 2105533) (lf 7600842279266732589100) (lf 2105533) (lf 2105533)) (node (lf 1056857) (lf 1157562552583929868) (lf 1056857) (lf 1056857)) (node (lf 3408193) (lf 945833992576712718) (lf 3408193) (lf 3408193)))) (node (node (node (lf 40133852274697) (lf 3408255) (lf 134156391841902) (lf 40133852274697)) (node (lf 128655344124076) (lf 774704906270769180) (lf 128655344124076) (lf 128655344124076)) (node (lf 100948774286038799349235726) (lf 8855401021365870575662) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507192107185) (lf 945847192018108454) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 81605370723237347941498886) (lf 7600743184681767469072) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11363464596172608782356) (lf 8043591150937750011934) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 134704470319253) (lf 981884782781349942) (lf 134704470319253) (lf 134704470319253)) (node (lf 1135045111048913082) (lf 1157555960211685458) (lf 1135045111048913082) (lf 1135045111048913082))) (node (node (lf 117108525703317) (lf 7896107262643771342864) (lf 117108525703317) (lf 117108525703317)) (node (lf 4094009373) (lf 7527091329569755938856) (lf 4094009373) (lf 4094009373)) (node (lf 1126021967399051466) (lf 1080977168723214414) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3178773) (lf 7453124193896525578252) (lf 3178773) (lf 3178773))) (node (node (lf 8117414157133615890572) (lf 783709906502271000) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1468216364308684806) (lf 7822239236948668891180) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 2105553) (lf 129751901806606) (lf 2105553) (lf 2105553)) (node (lf 3260747) (lf 90169885999124) (lf 3260747) (lf 3260747)))) (node (node (node (lf 900812294652559497) (lf 954870333587488792) (lf 13288128562) (lf 900812294652559497)) (node (lf 15906349229) (lf 7822239228152575868956) (lf 15906349229) (lf 15906349229)) (node (lf 8191291231262545068174) (lf 7600896326860307644468) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104933028021) (lf 141303216980018) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 7600842271574581174406) (lf 6198817656675055681552) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 11437512784544570728498) (lf 8043681222930297585694) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 16577667287) (lf 8043735281518988918842) (lf 16577667287) (lf 16577667287)) (node (lf 139104664527069) (lf 141304023384186) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12282224787) (lf 7526974227183351070744) (lf 12282224787) (lf 12282224787)) (node (lf 4228341791) (lf 8855337967672552390696) (lf 4228341791) (lf 4228341791)) (node (lf 16980353243) (lf 9298276037806919712880) (lf 16980353243) (lf 16980353243)) (node (lf 3522845) (lf 91268860657676) (lf 3522845) (lf 3522845))) (node (node (lf 270365) (lf 819738703521300504) (lf 270365) (lf 270365)) (node (lf 12101460473106039095304) (lf 900814491930394668) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1108016365720617126) (lf 1125988427461771284) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3391829) (lf 135249863294996) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1597575) (lf 3285391) (lf 1108000964973576218) (lf 1597575)) (node (lf 127005875314855) (lf 1134990677437808664) (lf 127005875314855) (lf 127005875314855)) (node (lf 8043708269824413548682) (lf 810743598894448686) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 139104396091627) (lf 141304022384666) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 42333143965709) (lf 918841538447507508) (lf 130855977467986) (lf 42333143965709)) (node (lf 16040452239) (lf 918820094346887196) (lf 16040452239) (lf 16040452239)) (node (lf 16174948557) (lf 1080962875072053300) (lf 16174948557) (lf 16174948557)) (node (lf 135805189939383) (lf 17248927854) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 7674566190327676371080) (lf 7895981161854204739600) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12416639157) (lf 6641602578033813061672) (lf 12416639157) (lf 12416639157)) (node (lf 14564384921) (lf 7896161336625625464904) (lf 14564384921) (lf 14564384921)) (node (lf 2105585) (lf 9127018504) (lf 2105585) (lf 2105585))) (node (node (lf 7969822190145161560200) (lf 711652312464211992) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 466977) (lf 963862687690440744) (lf 466977) (lf 466977)) (node (lf 14967070927) (lf 88520081489932) (lf 14967070927) (lf 14967070927)) (node (lf 3277107) (lf 1125977980355690510) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1122439) (lf 3277179) (lf 1999012) (lf 1122439)) (node (lf 101716168319113) (lf 7527028272577902870556) (lf 101716168319113) (lf 101716168319113)) (node (lf 1062963875027697804) (lf 900815591442022446) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1648386740367253550) (lf 17248977060) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 918820095555379338) (lf 131954482593904) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 16174686383) (lf 8043537107742221467678) (lf 16174686383) (lf 16174686383)) (node (lf 8929188018558074372242) (lf 7896134305132256542774) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 69827377979483) (lf 141303620354118) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 15944596496389) (lf 7896017190651223769104) (lf 15944596496389) (lf 15944596496389)) (node (lf 11585104751533025091610) (lf 9150368779262130241576) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 104576584825608357357961242) (lf 1135019264740130892) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3383707) (lf 135249057988616) (lf 3383707) (lf 3383707))) (node (node (lf 51131384569883) (lf 7527046284777389129752) (lf 51131384569883) (lf 51131384569883)) (node (lf 1450145) (lf 6862999537914772619308) (lf 1450145) (lf 1450145)) (node (lf 1827037) (lf 90169483206670) (lf 1827037) (lf 1827037)) (node (lf 3522881) (lf 111060204470286) (lf 3522881) (lf 3522881)))) (node (node (node (lf 79791760605864921497911300) (lf 3539327) (lf 945847186716246054) (lf 79791760605864921497911300)) (node (lf 1417261) (lf 7895990175650529263644) (lf 1417261) (lf 1417261)) (node (lf 114912858300559) (lf 9150666020136072118318) (lf 114912858300559) (lf 114912858300559)) (node (lf 1153054011731607728) (lf 1157555957258895398) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 96217938927759) (lf 8855121781696298680336) (lf 96217938927759) (lf 96217938927759)) (node (lf 134702591025301) (lf 9150404802561591132190) (lf 134702591025301) (lf 134702591025301)) (node (lf 9003002018649834406036) (lf 1116992771602710582) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1130536563082215610) (lf 141303218012270) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 954862087250813074) (lf 7896134284241535614992) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12685107373) (lf 9150404808059149271080) (lf 12685107373) (lf 12685107373)) (node (lf 6241869909) (lf 963886876946251860) (lf 6241869909) (lf 6241869909)) (node (lf 3473689) (lf 6124985642184786214924) (lf 3473689) (lf 3473689))) (node (node (lf 52231030431771) (lf 7527082313574408159256) (lf 52231030431771) (lf 52231030431771)) (node (lf 127007486189767) (lf 7379535393577343860780) (lf 127007486189767) (lf 127007486189767)) (node (lf 1990887) (lf 141303619895310) (lf 1990887) (lf 1990887)) (node (lf 3457357) (lf 1071946881200668692) (lf 3457357) (lf 3457357)))) (node (node (node (lf 5033271307) (lf 878300893853155356) (lf 15972810802) (lf 5033271307)) (node (lf 103915460010125) (lf 819740902544556060) (lf 103915460010125) (lf 103915460010125)) (node (lf 8781650092016033906830) (lf 837768495193604148) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1135043461982863540) (lf 13288128545) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 26939175854093) (lf 8043492064049366286352) (lf 26939175854093) (lf 26939175854093)) (node (lf 12819292327) (lf 7896134291938117009438) (lf 12819292327) (lf 12819292327)) (node (lf 16577650887) (lf 963872583295090746) (lf 16577650887) (lf 16577650887)) (node (lf 9445872513900345000124) (lf 6124949611188743929864) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 819742003801768070) (lf 8855139800492854706200) (lf 819742003801768070) (lf 819742003801768070)) (node (lf 8523341879) (lf 7822338313941447966760) (lf 8523341879) (lf 8523341879)) (node (lf 14832803997) (lf 725156514947497992) (lf 14832803997) (lf 14832803997)) (node (lf 3473695) (lf 115458116829196) (lf 3473695) (lf 3473695))) (node (node (lf 1319069) (lf 837753102030815256) (lf 1319069) (lf 1319069)) (node (lf 972891882211819656) (lf 8043699245025388494892) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 991305) (lf 141298384551962) (lf 991305) (lf 991305)) (node (lf 3424599) (lf 115459727441946) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 106662426919046) (lf 3211639) (lf 11141414950) (lf 106662426919046)) (node (lf 1035927981128999046) (lf 6641539521041959993372) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1679437) (lf 7896026214343152943150) (lf 1679437) (lf 1679437)) (node (lf 139104127393965) (lf 17248321586) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 81000833945388945089052676) (lf 981891933633462330) (lf 15973843054) (lf 81000833945388945089052676)) (node (lf 1450033) (lf 8043735265026314502172) (lf 1450033) (lf 1450033)) (node (lf 16174948497) (lf 7896044233139708969014) (lf 16174948497) (lf 16174948497)) (node (lf 1117028512710705334) (lf 16509747233) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1204243) (lf 7379481334988652527632) (lf 1204243) (lf 1204243)) (node (lf 12416622761) (lf 7600833269868454576168) (lf 12416622761) (lf 12416622761)) (node (lf 16711885001) (lf 963880279876485192) (lf 16711885001) (lf 16711885001)) (node (lf 3252619) (lf 945846090828759048) (lf 3252619) (lf 3252619))) (node (node (lf 50029859676187) (lf 6715371531134182948888) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564861) (lf 1080956278002286632) (lf 1564861) (lf 1564861)) (node (lf 14966972575) (lf 10805673996) (lf 14966972575) (lf 14966972575)) (node (lf 3424565) (lf 1071946880798015502) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11208351879) (lf 3391869) (lf 945866983428735050) (lf 11208351879)) (node (lf 828759099802173576) (lf 6420241642551826022428) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1695823) (lf 7896134300734210031662) (lf 1695823) (lf 1695823)) (node (lf 132507192058031) (lf 141298384650278) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1171471) (lf 6198790635077291409424) (lf 1171471) (lf 1171471)) (node (lf 11879653521) (lf 6862972508620426952734) (lf 11879653521) (lf 11879653521)) (node (lf 51132995624981) (lf 954863185017077814) (lf 51132995624981) (lf 51132995624981)) (node (lf 1702429936701104218) (lf 129755928674337) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 46732801187861) (lf 7822239221555506102288) (lf 46732801187861) (lf 46732801187861)) (node (lf 1548349) (lf 7527082322370501181480) (lf 1548349) (lf 1548349)) (node (lf 138003542139083) (lf 9150548944137946316878) (lf 138003542139083) (lf 138003542139083)) (node (lf 3211535) (lf 1062964969907830792) (lf 3211535) (lf 3211535))) (node (node (lf 85837127663781805736280084) (lf 774702707247513624) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1630403) (lf 7822230229749414133804) (lf 1630403) (lf 1630403)) (node (lf 1826977) (lf 141296774037518) (lf 1826977) (lf 1826977)) (node (lf 3227975) (lf 16375726094) (lf 3227975) (lf 3227975)))) (node (node (node (lf 92919001391241) (lf 900827137522073616) (lf 15839051814) (lf 92919001391241)) (node (lf 1351112876781576204) (lf 7600869292068403839004) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 113813078204559) (lf 6863008549512073887796) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443662547) (lf 1157562554328760358) (lf 16443662547) (lf 16443662547))) (node (node (lf 113810124955787) (lf 5829873768000938803216) (lf 113810124955787) (lf 113810124955787)) (node (lf 134702322458773) (lf 7896044219945569435678) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426915254355) (lf 9150485882748046737466) (lf 65426915254355) (lf 65426915254355)) (node (lf 14020102025499227422780) (lf 137454792482938) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 12282175635) (lf 1080943083862753296) (lf 12282175635) (lf 12282175635)) (node (lf 12685058205) (lf 8043618178033072422952) (lf 12685058205) (lf 12685058205)) (node (lf 6241820749) (lf 1080981566769725526) (lf 6241820749) (lf 6241820749)) (node (lf 3277083) (lf 9395453964) (lf 3277083) (lf 3277083))) (node (node (lf 86441664369572614550798350) (lf 810731504266543128) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 127008023109831) (lf 7896044227642150830124) (lf 127008023109831) (lf 127008023109831)) (node (lf 1990851) (lf 1157516373631746068) (lf 1990851) (lf 1990851)) (node (lf 3539279) (lf 9932521492) (lf 3539279) (lf 3539279)))) (node (node (node (lf 9597722763) (lf 878300893987373086) (lf 1108000964973576242) (lf 9597722763)) (node (lf 1433647) (lf 8043618171436002656284) (lf 1433647) (lf 1433647)) (node (lf 7583965263) (lf 7896107282434980642868) (lf 7583965263) (lf 7583965263)) (node (lf 2023543) (lf 13557309514) (lf 2023543) (lf 2023543))) (node (node (lf 44531361882121) (lf 7379454313390888255504) (lf 44531361882121) (lf 44531361882121)) (node (lf 1107989974287311014) (lf 7896161313535881281566) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 5973401673) (lf 981886981804605498) (lf 5973401673) (lf 5973401673)) (node (lf 69827243663423) (lf 639585917232857096) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 963870386419859590) (lf 6346391613663047041048) (lf 963870386419859590) (lf 963870386419859590)) (node (lf 12819325111) (lf 7822347321140702724136) (lf 12819325111) (lf 12819325111)) (node (lf 1826911) (lf 666607520298729480) (lf 1826911) (lf 1826911)) (node (lf 3227943) (lf 135249326424076) (lf 3227943) (lf 3227943))) (node (node (lf 98967590600869) (lf 7896107267041817853976) (lf 98967590600869) (lf 98967590600869)) (node (lf 118761216090248) (lf 7896161321232462676012) (lf 118761216090248) (lf 118761216090248)) (node (lf 7583899689) (lf 2105370) (lf 7583899689) (lf 7583899689)) (node (lf 3539291) (lf 945847186716147738) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 155653) (lf 3473761) (lf 14093533210) (lf 155653)) (node (lf 30239724216359) (lf 7896134288639582126104) (lf 30239724216359) (lf 30239724216359)) (node (lf 1486237360290619402) (lf 963864886713696300) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 1941739) (lf 115459526115354) (lf 1941739) (lf 1941739))) (node (node (lf 1663115) (lf 900827139132686376) (lf 115462277578826) (lf 1663115)) (node (lf 16040468655) (lf 7527172387765978988572) (lf 16040468655) (lf 16040468655)) (node (lf 5436416017) (lf 918833288486420532) (lf 5436416017) (lf 5436416017)) (node (lf 1684415537923153974) (lf 1933345) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 82209907429036952849072136) (lf 756683910691487760) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8120639543) (lf 9150566932148176764958) (lf 8120639543) (lf 8120639543)) (node (lf 5973385241) (lf 7822338331533634011208) (lf 5973385241) (lf 5973385241)) (node (lf 2105473) (lf 8781289765007005958152) (lf 2105473) (lf 2105473))) (node (node (lf 10330573028833030774792) (lf 7600770210677578252312) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12819226783) (lf 927833890671411240) (lf 12819226783) (lf 12819226783)) (node (lf 6376054863) (lf 9127862280) (lf 6376054863) (lf 6376054863)) (node (lf 3391789) (lf 666610811921399822) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1006706695) (lf 3408249) (lf 135250937036850) (lf 1006706695)) (node (lf 3288670217) (lf 8043492070646436053020) (lf 3288670217) (lf 3288670217)) (node (lf 114912724082829) (lf 837765196658720814) (lf 114912724082829) (lf 114912724082829)) (node (lf 1135039063399170220) (lf 108862657576993) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 112710479093899) (lf 981894683016511560) (lf 135255903092846) (lf 112710479093899)) (node (lf 3288703017) (lf 9150566931048665137180) (lf 3288703017) (lf 3288703017)) (node (lf 1522266157712302098) (lf 7896107283534492270646) (lf 1522266157712302098) (lf 1522266157712302098)) (node (lf 136905775554745) (lf 1157536168196784198) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5570256915) (lf 8043564121643404345360) (lf 5570256915) (lf 5570256915)) (node (lf 16711622809) (lf 6715398561528040243240) (lf 16711622809) (lf 16711622809)) (node (lf 67626206978075) (lf 1117002667207360584) (lf 67626206978075) (lf 67626206978075)) (node (lf 3326211) (lf 9127215112) (lf 3326211) (lf 3326211))) (node (node (lf 85232590957988797898440714) (lf 7895963151853741735960) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1548473) (lf 6715398563727063498796) (lf 1548473) (lf 1548473)) (node (lf 1056861) (lf 141303083008012) (lf 1056861) (lf 1056861)) (node (lf 3522875) (lf 7453232281387094294542) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1122313) (lf 3539325) (lf 1126010968523882570) (lf 1122313)) (node (lf 15772115117) (lf 7822194192156302082076) (lf 15772115117) (lf 15772115117)) (node (lf 61028197556239) (lf 927837189206294574) (lf 61028197556239) (lf 61028197556239)) (node (lf 1080995317913600174) (lf 1157533967026012198) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 43432789794823) (lf 6862873421732043227152) (lf 43432789794823) (lf 43432789794823)) (node (lf 1378133375302656018) (lf 8855220868584682405918) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 119311307530389) (lf 8855419040162426601526) (lf 119311307530389) (lf 119311307530389)) (node (lf 139105067163867) (lf 1126010965704917025) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 99516339626131) (lf 7527172381168909221904) (lf 99516339626131) (lf 99516339626131)) (node (lf 4094074925) (lf 810740300359565352) (lf 4094074925) (lf 4094074925)) (node (lf 9224371956933029675210) (lf 9298140911126400680014) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3457297) (lf 738668413609689100) (lf 3457297) (lf 3457297))) (node (node (lf 990879889489035404) (lf 7527055291976643887128) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 47833655336967) (lf 810742499382820908) (lf 47833655336967) (lf 47833655336967)) (node (lf 1777873) (lf 1157533965415399438) (lf 1777873) (lf 1777873)) (node (lf 3457353) (lf 9932324884) (lf 3457353) (lf 3457353)))) (node (node (node (lf 900803498022609030) (lf 900827138058944536) (lf 7453376409769309945894) (lf 900803498022609030)) (node (lf 11611185293) (lf 6863008536317934354460) (lf 11611185293) (lf 11611185293)) (node (lf 131405532684431) (lf 819754096684089396) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104664576213) (lf 141301337702450) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7600770206283894702214) (lf 7600761199080276983824) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 31339772796967) (lf 837756400565698590) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564384979) (lf 9298086856935755857978) (lf 14564384979) (lf 14564384979)) (node (lf 139105067245757) (lf 1157562559160598638) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12282175623) (lf 6420169582758764707864) (lf 12282175623) (lf 12282175623)) (node (lf 1564735) (lf 7822320299542938452008) (lf 1564735) (lf 1564735)) (node (lf 8389369885) (lf 1080983765792981082) (lf 8389369885) (lf 8389369885)) (node (lf 3440925) (lf 1071946880663797772) (lf 3440925) (lf 3440925))) (node (node (lf 999903581619609742) (lf 7822239225953552613400) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1646665) (lf 7822320301741961707564) (lf 1646665) (lf 1646665)) (node (lf 16577781959) (lf 141303083073556) (lf 16577781959) (lf 16577781959)) (node (lf 3293523) (lf 15838904340) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 1161938600137375748) (lf 3211631) (lf 16509747226) (lf 1161938600137375748)) (node (lf 1324087980348203014) (lf 9298122867041077215256) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 129207314800843) (lf 7527082325669036064814) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846250187) (lf 141303216979994) (lf 16846250187) (lf 16846250187))) (node (node (lf 42333143932939) (lf 900827139401121836) (lf 135253487173706) (lf 42333143932939)) (node (lf 16040452263) (lf 900805695837372444) (lf 16040452263) (lf 16040452263)) (node (lf 16174948559) (lf 8043744285419708792884) (lf 16174948559) (lf 16174948559)) (node (lf 136905775440087) (lf 15972810785) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 97316511015049) (lf 7379472327789397770256) (lf 97316511015049) (lf 97316511015049)) (node (lf 3825541145) (lf 1116979577463177246) (lf 3825541145) (lf 3825541145)) (node (lf 14564384981) (lf 9150512912042392404040) (lf 14564384981) (lf 14564384981)) (node (lf 1056881) (lf 6124985639985762959368) (lf 1056881) (lf 1056881))) (node (node (lf 14563877013) (lf 8855148807692109463576) (lf 14563877013) (lf 14563877013)) (node (lf 516145) (lf 8043744278822639026216) (lf 516145) (lf 516145)) (node (lf 6375989279) (lf 1157562552315494408) (lf 6375989279) (lf 6375989279)) (node (lf 3522863) (lf 90169483149326) (lf 3522863) (lf 3522863)))) (node (node (node (lf 4764852231) (lf 3187075) (lf 14094205010) (lf 4764852231)) (node (lf 92919941079177) (lf 711654511487467548) (lf 92919941079177) (lf 92919941079177)) (node (lf 130306155323533) (lf 7896107279136445759534) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129856700463) (lf 115459727441953) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 112711552868493) (lf 981897981551394894) (lf 134156392431726) (lf 112711552868493)) (node (lf 11879702701) (lf 1116978477951549468) (lf 11879702701) (lf 11879702701)) (node (lf 133605361377491) (lf 900819989488533558) (lf 133605361377491) (lf 133605361377491)) (node (lf 1153058410315055288) (lf 129755660951622) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1728659) (lf 7379508356586416799760) (lf 1728659) (lf 1728659)) (node (lf 34638576115739) (lf 7822203205952626606120) (lf 34638576115739) (lf 34638576115739)) (node (lf 50033349713947) (lf 954875279644983372) (lf 50033349713947) (lf 50033349713947)) (node (lf 3482023) (lf 15838806024) (lf 3482023) (lf 3482023))) (node (node (lf 33537051025429) (lf 6715389545532692463640) (lf 33537051025429) (lf 33537051025429)) (node (lf 1515697) (lf 7822203208151649861676) (lf 1515697) (lf 1515697)) (node (lf 729121) (lf 725160913396727822) (lf 729121) (lf 729121)) (node (lf 3440961) (lf 1107963581577969678) (lf 3440961) (lf 3440961)))) (node (node (node (lf 40134926016521) (lf 3441023) (lf 1126030759733182574) (lf 40134926016521)) (node (lf 128654538801290) (lf 6641611578635998052380) (lf 128654538801290) (lf 128654538801290)) (node (lf 100949364644900102929465358) (lf 9150548926545760272430) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1153054011731837136) (lf 1157540564095877158) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 81605370723245044522893318) (lf 7822104113566684741648) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1387141674337476628) (lf 6863008537417445982238) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 134704738771093) (lf 9150666024534118629430) (lf 134704738771093) (lf 134704738771093)) (node (lf 1135045111048782010) (lf 1157560358258262098) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 117110136316053) (lf 9150485859658302554128) (lf 117110136316053) (lf 117110136316053)) (node (lf 8389107757) (lf 7822239234749645635624) (lf 8389107757) (lf 8389107757)) (node (lf 1126020867820241098) (lf 1117005965742243918) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3375385) (lf 1062927586780364812) (lf 3375385) (lf 3375385))) (node (node (lf 1302559) (lf 6715425574329711493144) (lf 1302559) (lf 1302559)) (node (lf 1468220762355195910) (lf 7896026213243641315372) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 1712289) (lf 141303083024398) (lf 1712289) (lf 1712289)) (node (lf 3293515) (lf 11007066132) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1138699) (lf 981891931351760920) (lf 13556596786) (lf 1138699)) (node (lf 15906218125) (lf 7896026204447548293148) (lf 15906218125) (lf 15906218125)) (node (lf 8781587041621250719886) (lf 7822257255745224917044) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 136905641074869) (lf 17248976946) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 7600842271574514024582) (lf 6862900443329807499280) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 11437512784544570728486) (lf 9150485867354883948574) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 14967038163) (lf 954865384040333370) (lf 14967038163) (lf 14967038163)) (node (lf 139104664527037) (lf 1157562559697469558) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 14429708435) (lf 7600761203478323494936) (lf 14429708435) (lf 14429708435)) (node (lf 8523341883) (lf 9150485872852442087464) (lf 8523341883) (lf 8523341883)) (node (lf 14832853149) (lf 1117024657439916144) (lf 14832853149) (lf 14832853149)) (node (lf 3359007) (lf 9395650572) (lf 3359007) (lf 3359007))) (node (node (lf 270361) (lf 7822257240352062128152) (lf 270361) (lf 270361)) (node (lf 114912455614601) (lf 7600977387255553949740) (lf 114912455614601) (lf 114912455614601)) (node (lf 991345) (lf 1157562553120800788) (lf 991345) (lf 991345)) (node (lf 3424597) (lf 137448886583316) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1204363) (lf 3309935) (lf 16376496154) (lf 1204363)) (node (lf 127005875364007) (lf 6198817663272125448220) (lf 127005875364007) (lf 127005875364007)) (node (lf 8634004080183119200394) (lf 7379517380278345973806) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 139104396091597) (lf 91270471270433) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 42334217707533) (lf 954870335466537012) (lf 16376283218) (lf 42334217707533)) (node (lf 131404458746023) (lf 7896134290838605381660) (lf 131404458746023) (lf 131404458746023)) (node (lf 14027432081) (lf 7379535399074901999670) (lf 14027432081) (lf 14027432081)) (node (lf 1117028513516142806) (lf 1998881) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 7674638256168252850316) (lf 774698309201002512) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416639145) (lf 6715389554328785485864) (lf 12416639145) (lf 12416639145)) (node (lf 14564368585) (lf 954873080621727816) (lf 14564368585) (lf 14564368585)) (node (lf 3195139) (lf 129751499096072) (lf 3195139) (lf 3195139))) (node (node (lf 17044376608787) (lf 6346436649659320827928) (lf 17044376608787) (lf 17044376608787)) (node (lf 401441) (lf 8855419032465845207080) (lf 401441) (lf 401441)) (node (lf 14967070879) (lf 141296639623180) (lf 14967070879) (lf 14967070879)) (node (lf 3309875) (lf 11007016974) (lf 3309875) (lf 3309875)))) (node (node (node (lf 11208302727) (lf 3309947) (lf 16510124150) (lf 11208302727)) (node (lf 828759099802173604) (lf 7822176177757792567324) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 8707854109071898132620) (lf 7822338317239982850094) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1648379043718479918) (lf 137449960325153) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 918828891648401546) (lf 138551552360572) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11879686313) (lf 6641602572536254922782) (lf 11879686313) (lf 11879686313)) (node (lf 8929206032956583854226) (lf 8043708257722201391158) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 69827377979451) (lf 1157560357452955718) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 29139004497941) (lf 810727106220032016) (lf 29139004497941) (lf 29139004497941)) (node (lf 16845873339) (lf 783718702595293224) (lf 16845873339) (lf 16845873339)) (node (lf 104576584825608357357895706) (lf 7896161339924160348238) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3211529) (lf 137448081276936) (lf 3211529) (lf 3211529))) (node (node (lf 33537050976269) (lf 7600833261072361553944) (lf 33537050976269) (lf 33537050976269)) (node (lf 2105521) (lf 7379508371979579588652) (lf 2105521) (lf 2105521)) (node (lf 1827033) (lf 141298251186190) (lf 1827033) (lf 1827033)) (node (lf 3547567) (lf 115458251046926) (lf 3547567) (lf 3547567)))) (node (node (node (lf 84122371432583) (lf 878285499884830736) (lf 108862791794726) (lf 84122371432583)) (node (lf 1351112876781576204) (lf 6862999529118679597084) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 131405666967751) (lf 1080959576537169966) (lf 131405666967751) (lf 131405666967751)) (node (lf 1153054011597390000) (lf 134151559979046) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 113810124972175) (lf 9150269686876188377104) (lf 113810124972175) (lf 113810124972175)) (node (lf 103915996881045) (lf 7527109338470707314718) (lf 103915996881045) (lf 103915996881045)) (node (lf 1098999269854716052) (lf 7896107285733515526202) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 2072701) (lf 17248977132) (lf 2072701) (lf 2072701))) (node (node (lf 954862087519248530) (lf 8043708236831480463376) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12685107357) (lf 819747499614322728) (lf 12685107357) (lf 12685107357)) (node (lf 6241869901) (lf 9298140915524447191126) (lf 6241869901) (lf 6241869901)) (node (lf 3490073) (lf 81373255860236) (lf 3490073) (lf 3490073))) (node (node (lf 10551816850933027127310) (lf 7600869289869380583448) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 113812943986823) (lf 7527109346167288709164) (lf 113812943986823) (lf 113812943986823)) (node (lf 1892547) (lf 1157560353694859278) (lf 1892547) (lf 1892547)) (node (lf 3490125) (lf 1107975678219698196) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1812062219) (lf 900827138327379996) (lf 1998898) (lf 1812062219)) (node (lf 130304812884133) (lf 7379535384781250838556) (lf 130304812884133) (lf 130304812884133)) (node (lf 1712209) (lf 7527172400960118521908) (lf 1712209) (lf 1712209)) (node (lf 1117027414004367540) (lf 13288874054) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 44531361898509) (lf 6346436645261274316816) (lf 44531361898509) (lf 44531361898509)) (node (lf 135802505322663) (lf 8043708244528061857822) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798002144061571270) (lf 8855419042361449857082) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445872513899808129212) (lf 76974940848136) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 963857191877623942) (lf 9150287705672744402968) (lf 963857191877623942) (lf 963857191877623942)) (node (lf 4228243487) (lf 7896125290236420390952) (lf 4228243487) (lf 4228243487)) (node (lf 16980353229) (lf 1157502079175065608) (lf 16980353229) (lf 16980353229)) (node (lf 3490079) (lf 15838838796) (lf 3490079) (lf 3490079))) (node (node (lf 1319065) (lf 7527172385566955733016) (lf 1319065) (lf 1319065)) (node (lf 114362699792520) (lf 918828890439909420) (lf 114362699792520) (lf 114362699792520)) (node (lf 598057) (lf 17247387674) (lf 598057) (lf 598057)) (node (lf 3359067) (lf 137449960325146) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 872488965) (lf 3252619) (lf 891803996690890790) (lf 872488965)) (node (lf 1035927981531652230) (lf 6862900449926877265948) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1495245659191222346) (lf 9150404811357684154414) (lf 1495245659191222346) (lf 1495245659191222346)) (node (lf 1135039063399416012) (lf 1343521) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 81000834017453136196747268) (lf 918844288233209928) (lf 1999084) (lf 81000834017453136196747268)) (node (lf 3288719405) (lf 954848891365916700) (lf 3288719405) (lf 3288719405)) (node (lf 8855378520966094717072) (lf 8043618185729653817398) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1112522164304265398) (lf 16510099574) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1812111379) (lf 7527055287578597376016) (lf 1812111379) (lf 1812111379)) (node (lf 12416622745) (lf 7822194198753371848744) (lf 12416622745) (lf 12416622745)) (node (lf 14564270233) (lf 8855419050058031251528) (lf 14564270233) (lf 14564270233)) (node (lf 3260675) (lf 1071946880395362312) (lf 3260675) (lf 3260675))) (node (node (lf 50031738724379) (lf 7379454317788934766616) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564857) (lf 9298275998224501112872) (lf 1564857) (lf 1564857)) (node (lf 778333) (lf 9396297740) (lf 778333) (lf 778333)) (node (lf 3359031) (lf 1107975677817045006) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355835527) (lf 3416479) (lf 129755929411658) (lf 13355835527)) (node (lf 828759099802157192) (lf 6641602571436743295004) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 44535523106831) (lf 8043708253324154880046) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507191861423) (lf 11140382753) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 43431850270727) (lf 6346364587667236257808) (lf 43431850270727) (lf 43431850270727)) (node (lf 16174686377) (lf 7379481342685233922078) (lf 16174686377) (lf 16174686377)) (node (lf 12544200349672429731860) (lf 8043744286519220420662) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1702428837122097210) (lf 141303083515978) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 46732801122309) (lf 7896026197850478526480) (lf 46732801122309) (lf 46732801122309)) (node (lf 4094124085) (lf 7600869298665473605672) (lf 4094124085) (lf 4094124085)) (node (lf 122610245066955) (lf 9298122896727891165262) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244303) (lf 1071986462813962248) (lf 3244303) (lf 3244303))) (node (node (lf 85837127663781805736280076) (lf 6641611576436974796824) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1663171) (lf 7896017206044386557996) (lf 1663171) (lf 1663171)) (node (lf 1810649) (lf 9529729038) (lf 1810649) (lf 1810649)) (node (lf 3260743) (lf 135249460641806) (lf 3260743) (lf 3260743)))) (node (node (node (lf 110511187435657) (lf 918841536031588368) (lf 130853024677926) (lf 110511187435657)) (node (lf 11879686309) (lf 7822230220953321111580) (lf 11879686309) (lf 11879686309)) (node (lf 131406606491851) (lf 7379517383576880857140) (lf 131406606491851) (lf 131406606491851)) (node (lf 16846348531) (lf 1318962) (lf 16846348531) (lf 16846348531))) (node (node (lf 113810124955783) (lf 6641530507245635469328) (lf 113810124955783) (lf 113810124955783)) (node (lf 846777897163456660) (lf 8043618172535514284062) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 52232641470535) (lf 7896125300132025040954) (lf 52232641470535) (lf 52232641470535)) (node (lf 14020102025499227422780) (lf 141304023318650) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 14429659283) (lf 1134986279391297552) (lf 14429659283) (lf 14429659283)) (node (lf 16980091061) (lf 8855274917277769089064) (lf 16980091061) (lf 16980091061)) (node (lf 8389369941) (lf 1117010363788755030) (lf 8389369941) (lf 8389369941)) (node (lf 3293467) (lf 129751767531532) (lf 3293467) (lf 3293467))) (node (node (lf 10551960982613844549646) (lf 6863008534118911098904) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 7896134315035445444742) (lf 8043618180232095678508) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 133056612319426) (lf 88520618557460) (lf 133056612319426) (lf 133056612319426)) (node (lf 3162451) (lf 945837291111596052) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1155211) (lf 900827138461597726) (lf 111063962566726) (lf 1155211)) (node (lf 61026049777679) (lf 8855274910680699322396) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436465169) (lf 900818889976905780) (lf 5436465169) (lf 5436465169)) (node (lf 69827109511255) (lf 17248632906) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 44533509398537) (lf 7527028265980833103888) (lf 44533509398537) (lf 44533509398537)) (node (lf 1515577) (lf 8043735266125826129950) (lf 1515577) (lf 1515577)) (node (lf 8120901719) (lf 9150666026733141884986) (lf 8120901719) (lf 8120901719)) (node (lf 115457138711704186634747998) (lf 78074452492296) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 963870386419810438) (lf 6420178589958019465240) (lf 963870386419810438) (lf 963870386419810438)) (node (lf 12819325103) (lf 7896134297435675148328) (lf 12819325103) (lf 12819325103)) (node (lf 6376087639) (lf 88519813054472) (lf 6376087639) (lf 6376087639)) (node (lf 3260711) (lf 137448349712396) (lf 3260711) (lf 3260711))) (node (node (lf 11544101029) (lf 8043681219631762702360) (lf 11544101029) (lf 11544101029)) (node (lf 1663051) (lf 8043735273822407524396) (lf 1663051) (lf 1663051)) (node (lf 8120770601) (lf 108862456250394) (lf 8120770601) (lf 8120770601)) (node (lf 3318163) (lf 409626) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 90119) (lf 3490145) (lf 1933338) (lf 90119)) (node (lf 1324087980348211239) (lf 927825094578389016) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 120410416455883) (lf 981879285223211052) (lf 120410416455883) (lf 120410416455883)) (node (lf 16846282987) (lf 141301337702426) (lf 16846282987) (lf 16846282987))) (node (node (lf 1155085) (lf 954870334661230632) (lf 15839346762) (lf 1155085)) (node (lf 131403519221927) (lf 7822320292945868685340) (lf 131403519221927) (lf 131403519221927)) (node (lf 7583965201) (lf 7822347327737772490804) (lf 7583965201) (lf 7583965201)) (node (lf 1684412239320891446) (lf 1933473) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 82209907429036952849055752) (lf 6420241635954756255760) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 3825639465) (lf 9298140884738121613342) (lf 3825639465) (lf 3825639465)) (node (lf 8120901705) (lf 918844283602698312) (lf 8120901705) (lf 8120901705)) (node (lf 1056895) (lf 9076437670186895654920) (lf 1056895) (lf 1056895))) (node (node (lf 84628054252200188107194376) (lf 7822131139562495524888) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 860289795624386718) (lf 7896161319033439420456) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 8523604055) (lf 17248092168) (lf 8523604055) (lf 8523604055)) (node (lf 3440941) (lf 738671712278839310) (lf 3440941) (lf 3440941)))) (node (node (node (lf 2617319431) (lf 3449251) (lf 137449960325170) (lf 2617319431)) (node (lf 10920724719606218145800) (lf 8855148809891132719132) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 130306960629963) (lf 7527172397661583638574) (lf 130306960629963) (lf 130306960629963)) (node (lf 1957999) (lf 141300533067846) (lf 1957999) (lf 1957999))) (node (node (lf 112711552835723) (lf 109964250038344) (lf 137454926381166) (lf 112711552835723)) (node (lf 3288702993) (lf 9298140883638609985564) (lf 3288702993) (lf 3288702993)) (node (lf 1522266157846519826) (lf 8043681236124437119030) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 1153058410315284696) (lf 945864784204152902) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 5570453523) (lf 8855220860888101011472) (lf 5570453523) (lf 5570453523)) (node (lf 1531963) (lf 7379481348182792060968) (lf 1531963) (lf 1531963)) (node (lf 52232909905995) (lf 1135017065716875336) (lf 52232909905995) (lf 52232909905995)) (node (lf 3350935) (lf 108860778528776) (lf 3350935) (lf 3350935))) (node (node (lf 85232590957989897410068490) (lf 756688308737998872) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1548465) (lf 7379481350381815316524) (lf 1548465) (lf 1548465)) (node (lf 761889) (lf 1071945231396356108) (lf 761889) (lf 761889)) (node (lf 3350935) (lf 8781397854696597929998) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40134925950981) (lf 3359103) (lf 1108000968060878930) (lf 40134925950981)) (node (lf 12550791307) (lf 7895981168451274506268) (lf 12550791307) (lf 12550791307)) (node (lf 61028197523471) (lf 7896161322331974303790) (lf 61028197523471) (lf 61028197523471)) (node (lf 1080995317645164718) (lf 909818394999078950) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 43433863667727) (lf 7379382255796850196496) (lf 43433863667727) (lf 43433863667727)) (node (lf 1378133375436873746) (lf 783713205037154334) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 134705007206611) (lf 9150566945342316298294) (lf 134705007206611) (lf 134705007206611)) (node (lf 139105067032763) (lf 1157562556744679498) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 117110136283283) (lf 7600959357463881646096) (lf 117110136283283) (lf 117110136283283)) (node (lf 4094074909) (lf 6863008542915004121128) (lf 4094074909) (lf 4094074909)) (node (lf 999920078253867210) (lf 981897976920883278) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3490065) (lf 639588116256112652) (lf 3490065) (lf 3490065))) (node (node (lf 990895282853224596) (lf 7600842268271616311320) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 1468220762757857351) (lf 7379517379178834346028) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 2105561) (lf 1157536164438687758) (lf 2105561) (lf 2105561)) (node (lf 3195211) (lf 945837291111399444) (lf 3195211) (lf 3195211)))) (node (node (node (lf 900812294115631238) (lf 918841536568459288) (lf 8781541983078813581350) (lf 900812294115631238)) (node (lf 15906218149) (lf 7379517370382741323804) (lf 15906218149) (lf 15906218149)) (node (lf 131406606491791) (lf 7379535397975390371892) (lf 131406606491791) (lf 131406606491791)) (node (lf 139104664576181) (lf 15839010866) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7600842263877932630150) (lf 7822122127965194256400) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 34638307680295) (lf 7600959365160463040542) (lf 34638307680295) (lf 34638307680295)) (node (lf 135804250415303) (lf 927843786276061242) (lf 135804250415303) (lf 135804250415303)) (node (lf 139105067180253) (lf 135256305745953) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14429659271) (lf 6862891440528599253016) (lf 14429659271) (lf 14429659271)) (node (lf 4228341815) (lf 7896107275837910876200) (lf 4228341815) (lf 4228341815)) (node (lf 14832853205) (lf 1117012562812010586) (lf 14832853205) (lf 14832853205)) (node (lf 3473693) (lf 1107975677682827276) (lf 3473693) (lf 3473693))) (node (node (lf 1318945) (lf 7896026202248525037592) (lf 1318945) (lf 1318945)) (node (lf 5436416071) (lf 7896107278036934131756) (lf 5436416071) (lf 5436416071)) (node (lf 16577781927) (lf 1157555956050935828) (lf 16577781927) (lf 16577781927)) (node (lf 3342675) (lf 130851816718356) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1138823) (lf 3244399) (lf 16778215450) (lf 1138823)) (node (lf 100617059377319) (lf 963853891597418520) (lf 100617059377319) (lf 100617059377319)) (node (lf 120410416439435) (lf 7600869301964008489006) (lf 120410416439435) (lf 120410416439435)) (node (lf 2056427) (lf 17248976922) (lf 2056427) (lf 2056427))) (node (node (lf 15944059559941) (lf 900827139535339566) (lf 137452510462026) (lf 15944059559941)) (node (lf 12819226767) (lf 7822338307344378200092) (lf 12819226767) (lf 12819226767)) (node (lf 14027448465) (lf 963869284760207412) (lf 14027448465) (lf 14027448465)) (node (lf 136905775440055) (lf 15973228654) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 97316510998665) (lf 7527046280379342618640) (lf 97316510998665) (lf 97316510998665)) (node (lf 8120639529) (lf 1134993975972691998) (lf 8120639529) (lf 8120639529)) (node (lf 14564384969) (lf 9298086864632337252424) (lf 14564384969) (lf 14564384969)) (node (lf 2105597) (lf 81372987424776) (lf 2105597) (lf 2105597))) (node (node (lf 14563877001) (lf 9150296712871999160344) (lf 14563877001) (lf 14563877001)) (node (lf 499745) (lf 8855401018067335692328) (lf 499745) (lf 499745)) (node (lf 8523603999) (lf 725157614727577612) (lf 8523603999) (lf 8523603999)) (node (lf 3195187) (lf 78068681228302) (lf 3195187) (lf 3195187)))) (node (node (node (lf 4765048839) (lf 3219847) (lf 1933476) (lf 4765048839)) (node (lf 101716168335497) (lf 6641584557038233780252) (lf 101716168335497) (lf 101716168335497)) (node (lf 1062970472298815690) (lf 8855337970971087274030) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 69826438094895) (lf 141303217422446) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 112711552966797) (lf 981902379597906006) (lf 137455329968250) (lf 112711552966797)) (node (lf 11879702697) (lf 1134992876461064220) (lf 11879702697) (lf 11879702697)) (node (lf 133605361344659) (lf 7822338321638029361206) (lf 133605361344659) (lf 133605361344659)) (node (lf 1153058410180837560) (lf 141303083483206) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 1220629) (lf 7527082309176361648144) (lf 1220629) (lf 1220629)) (node (lf 67623924949019) (lf 7895990182247599030312) (lf 67623924949019) (lf 67623924949019)) (node (lf 67626072694811) (lf 1080976069211586636) (lf 67626072694811) (lf 67626072694811)) (node (lf 3514795) (lf 130851011411976) (lf 3514795) (lf 3514795))) (node (node (lf 51129237069845) (lf 6862963498122637312024) (lf 51129237069845) (lf 51129237069845)) (node (lf 1515681) (lf 783720901618548780) (lf 1515681) (lf 1515681)) (node (lf 663585) (lf 88520215707662) (lf 663585) (lf 663585)) (node (lf 3473729) (lf 1125977980355887118) (lf 3473729) (lf 3473729)))) (node (node (node (lf 40134926082057) (lf 3473791) (lf 137455329378426) (lf 40134926082057)) (node (lf 128655344107658) (lf 7600842270470639566876) (lf 128655344107658) (lf 128655344107658)) (node (lf 100949364644900102929432590) (lf 963865986225324078) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1153054011731837104) (lf 129753513467942) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 87420906365067) (lf 7895891089861657165840) (lf 87420906365067) (lf 87420906365067)) (node (lf 101716973625493) (lf 7896026205547059920926) (lf 101716973625493) (lf 101716973625493)) (node (lf 1098999269854716114) (lf 1080963974583681078) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1135045110511911098) (lf 1157562557281550418) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 810733705035423890) (lf 900799098767605776) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 8389107741) (lf 7896026211044618059816) (lf 8389107741) (lf 8389107741)) (node (lf 1126021967331868874) (lf 1135020364251758670) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3408153) (lf 666609712409772044) (lf 3408153) (lf 3408153))) (node (node (lf 34636696870927) (lf 6862999526919656341528) (lf 34636696870927) (lf 34636696870927)) (node (lf 1468220762757849094) (lf 8043600165833586163756) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 9445732885817342951584) (lf 1071945231530573838) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3342667) (lf 909817294615035924) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1006739467) (lf 878288799225069596) (lf 14093533234) (lf 1006739467)) (node (lf 97318390243469) (lf 8855256896282189807644) (lf 97318390243469) (lf 97318390243469)) (node (lf 8781650092566125297806) (lf 7896044232040197341236) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104664330421) (lf 141303753916466) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1187857) (lf 7379409277394614468624) (lf 1187857) (lf 1187857)) (node (lf 12416639143) (lf 8043699237328807100446) (lf 12416639143) (lf 12416639143)) (node (lf 14430134471) (lf 8043744288718243676218) (lf 14430134471) (lf 14430134471)) (node (lf 139104127525053) (lf 5460866824533992112136) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 14429905055) (lf 7895909108658213191704) (lf 14429905055) (lf 14429905055)) (node (lf 4228309039) (lf 900812292907139112) (lf 4228309039) (lf 4228309039)) (node (lf 14832804045) (lf 1135039055949430896) (lf 14832804045) (lf 14832804045)) (node (lf 3408159) (lf 108861046964236) (lf 3408159) (lf 3408159))) (node (node (lf 270353) (lf 7896044216647034552344) (lf 270353) (lf 270353)) (node (lf 119310502125705) (lf 7822338316140471222316) (lf 119310502125705) (lf 119310502125705)) (node (lf 925769) (lf 17248321562) (lf 925769) (lf 925769)) (node (lf 3490133) (lf 1343514) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1597579) (lf 3342703) (lf 137455329034266) (lf 1597579)) (node (lf 819750800968704134) (lf 6346391615862070296604) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 8634058123378647646346) (lf 7527091332868290822190) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 139104396091565) (lf 91270472015910) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 42334217805837) (lf 981891933230809140) (lf 135254024044626) (lf 42334217805837)) (node (lf 131403384938639) (lf 8043708243428550230044) (lf 131403384938639) (lf 131403384938639)) (node (lf 16174948553) (lf 7527109351664846848054) (lf 16174948553) (lf 16174948553)) (node (lf 1117028513516142774) (lf 1999009) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 7674638256168252850312) (lf 6641611572038928285712) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12416639129) (lf 7379472340983537303592) (lf 12416639129) (lf 12416639129)) (node (lf 16711885013) (lf 8855401035659521736776) (lf 16711885013) (lf 16711885013)) (node (lf 3219847) (lf 11006967816) (lf 3219847) (lf 3219847))) (node (node (lf 17044376608779) (lf 6420223625954293252120) (lf 17044376608779) (lf 17044376608779)) (node (lf 1056817) (lf 981877086199955496) (lf 1056817) (lf 1056817)) (node (lf 14967038159) (lf 747686058225090572) (lf 14967038159) (lf 14967038159)) (node (lf 3326259) (lf 909817294212382734) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13355786375) (lf 3342715) (lf 16778559610) (lf 13355786375)) (node (lf 792726454291169416) (lf 7895963154052764991516) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1062970472097464460) (lf 918829989951537198) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1648386740299874350) (lf 137449960644730) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 918828892453707914) (lf 5756068777307456864272) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 11879686289) (lf 6862963501421172195358) (lf 11879686289) (lf 11879686289)) (node (lf 8929206034056095482002) (lf 9150512902146787754038) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727731871803) (lf 1157562556476244038) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 46731190542357) (lf 7379517363785671557136) (lf 46731190542357) (lf 46731190542357)) (node (lf 16845889723) (lf 6715425583125804515368) (lf 16845889723) (lf 16845889723)) (node (lf 121510733439179) (lf 8043744299713359953998) (lf 121510733439179) (lf 121510733439179)) (node (lf 3178765) (lf 1062958372837965832) (lf 3178765) (lf 3178765))) (node (node (lf 85835946946058649289785356) (lf 7822194189957278826520) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 2105505) (lf 7527082324569524437036) (lf 2105505) (lf 2105505)) (node (lf 1827025) (lf 747686058359308302) (lf 1827025) (lf 1827025)) (node (lf 3162439) (lf 15838855182) (lf 3162439) (lf 3162439)))) (node (node (node (lf 92918464454791) (lf 878288798419763216) (lf 111061815083046) (lf 92918464454791)) (node (lf 164930771091501) (lf 7379508363183486566428) (lf 164930771091501) (lf 164930771091501)) (node (lf 122609439695047) (lf 1116988373556199470) (lf 122609439695047) (lf 122609439695047)) (node (lf 16577896691) (lf 141303620091942) (lf 16577896691) (lf 16577896691))) (node (node (lf 113811198713999) (lf 9297843639466133225488) (lf 113811198713999) (lf 113811198713999)) (node (lf 134702859460773) (lf 7600896314765679738910) (lf 134702859460773) (lf 134702859460773)) (node (lf 1761367) (lf 8043681238323460374586) (lf 1761367) (lf 1761367)) (node (lf 1711438235534573660) (lf 141303754883190) (lf 1711438235534573660) (lf 1711438235534573660))) (node (node (lf 954862087519273109) (lf 927820696531877904) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 16980091067) (lf 7379535391378320605224) (lf 16980091067) (lf 16980091067)) (node (lf 8389369947) (lf 981902374967394390) (lf 8389369947) (lf 8389369947)) (node (lf 3522841) (lf 90169348931596) (lf 3522841) (lf 3522841))) (node (node (lf 10551960966121102983182) (lf 7822230218754297856024) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 127008023060679) (lf 7600896322462261133356) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990891) (lf 1157562552718147598) (lf 1990891) (lf 1990891)) (node (lf 3359055) (lf 1125990076729212948) (lf 3359055) (lf 3359055)))) (node (node (node (lf 5033287691) (lf 954870333855924252) (lf 16509747250) (lf 5033287691)) (node (lf 130303739076749) (lf 7527109337371195686940) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465229) (lf 7600959377255090946100) (lf 5436465229) (lf 5436465229)) (node (lf 1135041812513849524) (lf 13288611910) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 26939175854089) (lf 6420223621556246741008) (lf 26939175854089) (lf 26939175854089)) (node (lf 16577454263) (lf 8855364983772758523934) (lf 16577454263) (lf 16577454263)) (node (lf 1777753) (lf 9150566947541339553850) (lf 1777753) (lf 1777753)) (node (lf 9445872510601273245884) (lf 1062926487000285192) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 963870386419859602) (lf 702645113209454616) (lf 963870386419859602) (lf 963870386419859602)) (node (lf 8523341871) (lf 8043699242826365239336) (lf 8523341871) (lf 8523341871)) (node (lf 14832738461) (lf 725157614459142152) (lf 14832738461) (lf 14832738461)) (node (lf 3522847) (lf 130851279847436) (lf 3522847) (lf 3522847))) (node (node (lf 1319057) (lf 7600959361861928157208) (lf 1319057) (lf 1319057)) (node (lf 118760746303624) (lf 7822347323339725979692) (lf 118760746303624) (lf 118760746303624)) (node (lf 8121098313) (lf 1318938) (lf 8121098313) (lf 8121098313)) (node (lf 3391835) (lf 91262820859930) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1409359877) (lf 3277175) (lf 1343538) (lf 1409359877)) (node (lf 1384489) (lf 7379409283991684235292) (lf 1384489) (lf 1384489)) (node (lf 12249052440094493458444) (lf 7822257252446690033710) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1135039063399415980) (lf 1343649) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 86321394720907) (lf 927851487487967304) (lf 16510713974) (lf 86321394720907)) (node (lf 3288719401) (lf 9298122869240100470812) (lf 3288719401) (lf 3288719401)) (node (lf 1728595) (lf 9150422830154240180278) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 17248993398) (lf 2039929) (lf 2039929))) (node (node (lf 3422724115) (lf 7600842263873569800208) (lf 3422724115) (lf 3422724115)) (node (lf 16711622837) (lf 7895981175048344272936) (lf 16711622837) (lf 16711622837)) (node (lf 16711884953) (lf 9150666034429723279432) (lf 16711884953) (lf 16711884953)) (node (lf 3285391) (lf 1107975677414391816) (lf 3285391) (lf 3285391))) (node (node (lf 50031738740763) (lf 7527028270378879615000) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564849) (lf 1116985075021316136) (lf 1564849) (lf 1564849)) (node (lf 778329) (lf 891801246301208588) (lf 778329) (lf 778329)) (node (lf 3424567) (lf 1125990076326559758) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1368199) (lf 3441021) (lf 1071967772995338314) (lf 1368199)) (node (lf 12550791341) (lf 6715389547731715719196) (lf 12550791341) (lf 12550791341)) (node (lf 61028197556295) (lf 8855364992568851546158) (lf 61028197556295) (lf 61028197556295)) (node (lf 131407143362735) (lf 11141390374) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 25840603766799) (lf 6420151563962208682000) (lf 25840603766799) (lf 25840603766799)) (node (lf 16174686353) (lf 7600842271570151194654) (lf 16174686353) (lf 16174686353)) (node (lf 12544200349672429731860) (lf 8855401025763917086774) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1702429936633724986) (lf 1071967769371164705) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 83418980840616371454885892) (lf 819734305474789392) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4094124077) (lf 7822230227550390878248) (lf 4094124077) (lf 4094124077)) (node (lf 138003676356819) (lf 963883578411368526) (lf 138003676356819) (lf 138003676356819)) (node (lf 3375377) (lf 1108015259832991752) (lf 3375377) (lf 3375377))) (node (node (lf 85837127663781805736230924) (lf 6715398552731947221016) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1728707) (lf 8043591158634331406380) (lf 1728707) (lf 1728707)) (node (lf 1810641) (lf 10805690382) (lf 1810641) (lf 1810641)) (node (lf 3293511) (lf 137448483930126) (lf 3293511) (lf 3293511)))) (node (node (node (lf 110512261177481) (lf 954870333050617872) (lf 16375922726) (lf 110512261177481)) (node (lf 11879686285) (lf 7896017197248293535772) (lf 11879686285) (lf 11879686285)) (node (lf 122609439694991) (lf 7527091336166825705524) (lf 122609439694991) (lf 122609439694991)) (node (lf 16577880275) (lf 2105394) (lf 16577880275) (lf 16577880275))) (node (node (lf 113811198697607) (lf 6715317483540607893520) (lf 113811198697607) (lf 113811198697607)) (node (lf 1098981675520925860) (lf 8855274911780210950174) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 65426781003847) (lf 8043699252721969889338) (lf 65426781003847) (lf 65426781003847)) (node (lf 1711438235534327868) (lf 141303620681838) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 10671562887) (lf 5829873772398985314328) (lf 10671562887) (lf 10671562887)) (node (lf 12684992669) (lf 9150422822457658785832) (lf 12684992669) (lf 12684992669)) (node (lf 6241820701) (lf 1135024762298269782) (lf 6241820701) (lf 6241820701)) (node (lf 3326235) (lf 11007000588) (lf 3326235) (lf 3326235))) (node (node (lf 12819095695) (lf 7379517368183718068248) (lf 12819095695) (lf 12819095695)) (node (lf 8486430125394151096454) (lf 837764097147093036) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577847527) (lf 10805739540) (lf 16577847527) (lf 16577847527)) (node (lf 3195219) (lf 108861583835156) (lf 3195219) (lf 3195219)))) (node (node (node (lf 13624254603) (lf 981891931754414110) (lf 115462009143366) (lf 13624254603)) (node (lf 11142328850567662002190) (lf 9150422815860589019164) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 5436448841) (lf 7600977391653600460852) (lf 5436448841) (lf 5436448841)) (node (lf 69827109511223) (lf 14094180434) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 82208726765350394861289480) (lf 7600815242275805528080) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 3825655861) (lf 8043744273325080887326) (lf 3825655861) (lf 3825655861)) (node (lf 5973401625) (lf 1080966173606936634) (lf 5973401625) (lf 5973401625)) (node (lf 115457138711704186634616894) (lf 7453124191697502322696) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1253401) (lf 6641539518842936737816) (lf 1253401) (lf 1253401)) (node (lf 12819325087) (lf 8855364989270316662824) (lf 12819325087) (lf 12819325087)) (node (lf 6376087631) (lf 141296371187720) (lf 6376087631) (lf 6376087631)) (node (lf 3309863) (lf 8781559983183671934988) (lf 3309863) (lf 3309863))) (node (node (lf 12080971941) (lf 900803496814116888) (lf 12080971941) (lf 12080971941)) (node (lf 50033081294923) (lf 954857687458938924) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040960235) (lf 141300532297754) (lf 16040960235) (lf 16040960235)) (node (lf 3375457) (lf 115454224252954) (lf 3375457) (lf 3375457)))))))
set_option maxRecDepth 524288 in
private def p28837 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c2c27e857d0b6146861dd83e2a33f2d540df519d874616e40f2519b80fa006a8bcc5b122f213028ccc7070aa61ae48cac5b1232a1bfa8cbc5b1225e465642387fe828b0d6c0f98145038d464e157820f047546461aa918f83e6071a8c6c1f306aa0dec1dc4ae795ce151a8c5c6590bb946263dc83cca2c31c4c8b051878ade10c232ac7130ca946163d5839895cf12c425986610a952af657380c301822af2573cae7017e30a28b9d17307311a6e32b869687ab0eec1ea801a8d331a642e9869aa307176c00d51818e62202a5aac5b10ec620f44004b2596aa0ddc592517b8aa645ea8bfc83d0f0945ee2be917aa2d30d9c8b4517d83e615dc05781c8a2f713e425085b1097a45e640087eb907a1faa403c72f100e16c28bbc07d04991f5640487d4a2eb0bfc3418399225e45ce3d488479092211a8b8d0490a5a41128b4c33d05fe0b04165c39922d20b2a8b7c83d0f3145b611d804307f145ae166839922d31e6441e87aaa2cf146c356514d808645328b2c81d0eb1458e2de83faa2c3125c32a4e398c02188a71bce371c720ee28afc1f9047945760df82cd0eca456e413879aa2b319742ee51578bd217728aac49107f5376e30085dc9bb337646ed83b8a2a716542a35151859e453e11581fea29b17a410e473b8e7620bc3e350fda1fa1f828a5c75d22931ff441a51478bc217728a2c6110bb9450e1de8f70a283182c2ee513f869e44b289ec60b226d44ee3bd873d903a1cf289cc3bd0c221062381c7070b0e1c0a89bc5df0bb944d62ef869c8e371cf438d877b041144ce3e988190ecd44c6383858b0e0544be3838702a25b1c242b28399037e1eac895c83d0ec51c7e0028003034e1d6c38f87cb080944a63f08831903a20c2893c07d04ca02c2892c8490fad448e16d8200a24314bc885511f8b960edc1da80ad02292d76389871116be2d5c2fb8b5ca1d3197c874510fa21e0f2a88ec7fd0f7d1c9e3c084a70e4e1f9a88dc11d0042437687c800d21ba1d6287cc11d21f14446389871122211c8e00687218e461c82884c7270f0136563c083cf1aff1c9c3e047179b2a181c38987110e1e17042dc8d7f0cba177c36486cb21d2190432186950d2e148419385470876135c171829308b2442485982c721de1e3c6e48ea90e2e00ac3dc83cea21337d46dd8e651cc200ac88450e5a1ca083288cc4ef008205f26bfcd950c0e1c4c3878e5f1afe190432285d30bc209ec3658327047e187c757802f22320ba476b5119841a1de438b878f058e048c7054d7f9cbe365430387130e1e35fc36786c9064e174c32c86610c8642cc13d82931dd20ba4879878f0e2e1de4106802b1ba5445e104910f8f7e1ff43bf4d7f8876397c10183a307620bec6ca86070e261c3c6bf854308b2101c859861d1d5e3a7c01786070e261c3c174910f0e2e1e3c16383270d96174c321827b041a1dfc39187bf079e3a0e26f8e82a21f00bc88b4d7f8a4210ec72f820307460ec417d8d950c0e1c3c2e585c10b72151c1df86610d960c9c2ee85e108d602046bf8eb51bfe3a94091807921e61e4438d87c9080935fe2e085b90a8e0efc01791191c220ba488d83cb07d2443c6bf511b8f721c5c3c782c70236432288cce9f024600bc87982e90f1e1c5c88bc7790f72082c66683caa22b07340be4ccd8e261c442fd85fd1999444e2539103a2060f3a888c5fb0bfa3562887c031221b04b400d510b89be44261e790b522071ee441787dea1fb20743e44d958e1e183c6ca90fba1f61b22879c2e9058d3b7e731852d1be93ace389870f21f936566ca8e5e8e9720b43a54d958b8216e46ca85470a42183c38790b321e6174c3658327010a3b7c7598e82a1f306ac0d24eb38ba60ef4388870f07620eac88184a7094a135c25c867122120b1c3c787170ef243ac6e990f90bca3acc01780390416087c719801b03fe04a417050f984061c4c1d883a305f63ba426f8eb308b643e433e8ccf8bda333a884c71105c60ba434c8ee8a207174c388870f0fca1c8c3ca82c5059219cc74c4edf8e221c3c7658edf0ce219cc25c82c92205441e17484df21dd4416019801aa2070b1487684a4a2031ff43f250ff90261f8a87ec2670c3d43ce87990fb8cb23a6287cc7130e22334c6668629196d43de017820aa1eb04a400d50f39b2a17042dc8547077a43c630785dca167049c85950ef894e0b1c876c7e50ffa1e52875c02b04fa0832874c7111c3713c434a4d958c1e1c3c3898d951cd2187c1338e1aa1cf12ac00d413f823a06ac010813e9b2b183c33085430e1e1b2c2908d94a1cb1de438b878f058d3af600d8243040138ae015802f1b893656389870f1b2a3af430f82671c55365619387130e1e3654872841b0c3a3a2a6cac7130e1e01e40398e0b1b2a09b430f50e58e261c4438784030f921c6c3c890e50c3a382c0918ed50ce60b2416250e58e261c3c2e585c121c6172c2e0842ea1c7187c870c26d08611e4e4098792a1bf00343e490dd903a1c6286dd0bb041143663418c56a1af1a046a650d580f6433a869c7fd0f99434603c8404a19f00f400d50cd887e432e20283cf21861f1a864c0390035431e018801aa18b01ec00d50c3905e1ee2860ce0d1d8214b476550bf9a8e18ac6a050bd89de12da85dc82f0ef142e621f83cea16f1c4c1468642a16b049425350b38246381a858c02f0419) (q (ReplayFast.packedGroup 6 0x142c3878d6f0e0a17041db83ab074604a40e38aab0d4215941a78823104a1ccc394879d10760bb436d83670d620ce467f40ff80b21c4c45987111ada01f400d80ff161605ac0b68ccf1ab61a643408e111cb239bc38b91b71dda0cbc67f40ff8e1e1c4c6b783ab00b222cc03e801b0b820edc09481c715560d3c07e8a110e2235b4188850b03da1c141da83b1074603fc394874f0f5620940c286a1008a19ec11d82fb1736333c11291fc81ff1c3c3898d6f07560164459807d003617041db8129038e2aac1a7856501fa284409681ed010e1c142dc8763107606f436d819b0d6215246b2405980b21cbc2e583b7076a00cc08b40598e26256c07f814100b2348c2428035008a0ed41d882350e2603f450881ed010e1c3c6b7826518120d341538255020e1e1441e8740828303fc3898141029645b407f4141876a0ec48ee40ff8e26256c008800f01fa28440f6808717360124154882b1a5e362c3958743020e03fc23e80bb1a960f540a04d8b80921c443898d6d0622142c0f68751030920ae07e85cb0b8e00dc1f8806a8fdf07b40c381070f471d4441387428e5f00f4018803b0b96171c1da83b104760fe469743f38e5e1fba0a5cd871a45050638985cb076a0edc08b895b0b8e12141f98d2281fb021c38787131ade1c446b687050b960edc1da81412376057c019816502ce00e40a5812f1616333c34c8d5b022e2aac0f4830506e213f42c4868112b615941a7913f233e03f46c54141a40a1c4c3888d6d0e0a05640a0815d02b62c2c5558d5b199e1a6427e8681060a0dc4708819919fe1a848db882b05da1cc43d152058e2622cc8cd520390921e720a5d1bb02961c443898d6d02ca059c66786991ab61a0477441418b820edc1d58141038d2d565aa81bc88131c4c2e585c1076e0ed41d584310816020c2048d65022a07248ce8d4b12b62aac58580c1033636c2900c70510761b7a3aac8090ea93a0e7418e9ea3ff020c8e24147828e006a8fec371073147ee1a781bea3f304ac2594d879b0e0fa473c51f7876a0ec48af51f58e261c3c30f51f3a3d61ffa8f8c5b123df1d444138802a3db01ec8ce472d8e5a1d128f5c8490ed947a6297852b1c05479e1f88d10a3cb061c8e681be903720bc40d51e3894643b416151e18efa1e4c16151df831204a40bc51db8b72171c27a8d1b23b33abc76484df1dad474e7348ed707620e8c8e9414b8e221c3c0a581490cf1475638787111ae21c4c6b785cb0b8e473e1fd91c8a3971c3c3888d710e2635bc2e585c707e647262fb8d26a2bb17e45d04d33a3523a2a698cd2f0bee17e45b74d2f8e261c446b68b9b0bfa348a578c5cb0b8e0fc24a8c33904a11d2639887488c8f1c4469887131a5e34cc323915d076a1c4469887131a5e0ec411e8af123520eac1da864704f2472c04380450e2234c43898d2f0b820edc02f806112a202cc50181ef0556121c083850b06221d0c3958751030e04bc0e3515d8c8e46a43888d310e2634bc2e083b7076a0ec41d58bf50bee17e46838b79047a017c4a891c9152607246f2c07d0169191e3888d310e2634bc3238d338bf22de2323c7111a621c4c697864715e317dc68347998e221c3c2e385c10ce619e432d84d08c8f3794043870f1a661c4c6978647008a017c4a881ef0556121c08387410e521e143cc8c8503f22fd41a6825a8f33191c0308a0300be473c4a846479bca021c3888d310e1e34cc2e585c7076e0ed41d8864712a2045c03d8799152602dc2b2834f03f23214185879b025e04d48ea479b83d645723ccc3b71bca46a42e083ab01523b543cc82008c8f37948d485c1076e0eac077864703f202e476a879985b6071a323c7131a5e121c15581ef1bca021c3888d310e1e34cc38285c7076e0ec464283490616473c5018193025e0b343cc879b0e521cac3a087ab0eca040c1cc8af10c8e2a4a578c0bb0e221c3c1db814b233a19e457881cf1c1d473e2e083b7075647640978135239d47663888d310a160c2c3878d33069207bc16687990e521d3c0c14de5a3521c44698870f1a661c4c69785c70b820edc1d883ab0bee17e46838b7923b225440f791db03f232141a491df03962a4c8f08193140604d46f251e1861601140308a030a1604d40c3916f859a45bc3a751df8e2234c4185870f1a660d243898d2f0bf22de42fb8d07025e0b343cc87290e9e470c02280611406142c0c350b78c1642da8b6c5cb0b8e0ed41d8805922d94776021823aa3b71c4469887131a5e17dc68385f916f247644a891a90b820edc1d58bf51b4a3b540488a932246072a8ecc5cb076e0ed402f8118a3af0ba438b8eeca3ab064c50151d39ca20bec8e8c2e9199d473e0e38a92a39b1d8c41e874ea3970ed41d5807d04f147260d48253012202e46d251c7806201a23e2c8190f89015e02b801aa38b00ec00d51c38b96171c1fd51c18a623ae28dfc3490dbd46f641e883a8eaf1cc43ab4cd38e221c3c1da83b10bba19cc2f481f90469333e3888cd30e26333a323c565037d191632385d10c8946ee2e383b7076200cc0c951b98102006a8dbc3ab07461c5c19c51b580ee10028d9ceb7087e3b928d8c12721dd46be25387e3801a1f8c409871ca35b1c4c38786070c82174c3654d7f8bc246823c0c7811afe0f328d5c4ef234146a6389870f0c0a18728d3c56d039146961bf81e4a347) (ReplayFast.packedGroup 6 0x8fc62c430b94260c4428587ef008a4752182cd33014e0c2c18241b783de03042c681030e7e1d1442488190eda1d9c0ed8389036d0c2e2e585c104ee10ba182c70f116a43d4122c0410066016438785cb0b8e0ed41d8823d07f22e842fd8d2682d3036403e83bb21e905962778174828f20243b441418cae177206cc3ab0746036419c80d907761c5c32c8d33028205a4389870f0ba217a430f8e508283036432c83bb03aa016406c87170cb20c1430087110e1e19c433982450b820eac1db81c902820eec1da83b1074617a46698d99028e37640d58164860b0eec0ea85e91ca109161dd82450e2e19646f985e921e109161d183ab067203620b4c5cb0b8207540b491450869075612285dc81b317041d583b703920504387838d061603642e985d7049e094418281431c2637bc13381d5155e2aa435b8a828287050c5548a83033e28b2182c3bb076e467407083e302da006a0eac141071a0c2c69985cb0b820edc21a8305233a382c0a1c14315ca066c67d40d98b82172c06c86110c0a075206cc38d061605041dd83b50746093c12885dd0bca17a42f08299060a036413391d281b317042e580d8871b1c3c32c860f0d950c2e2e085b90282152432d83bb0e221c3c8738670860b0eec2e585c108b6104c20c8603087109561dd812d0cb642f20ebc7310eed075621a8d3282d31c4c38786050c3d036621880d882cb2ab42fc8a38828706740cc8b08828302142e585c1086234ca06cc3b50756050202cc7130b820edc1d5805901b207245554141a35209e207ec1eb01f903fe28181eb062204dc07ec187239a06ea07cc72b0fda130207bc031237103d6042801a81e704bc17040d98e1e1c4c6b7834f01b21ca441d85650e0a1b7a06cc71303d601643888d6d0b96171c1db83b50e9e0364508850b06220614022811912b6012c1fd8d2281b3016438887131ada172c1db83b501b2256c0ea811881b31c443898d6d01ee356c27e80f3192620043b7870f1ade15940f580590e0a03f406c838b061e0c145cd8ccf028205840c48b0b0b1216c40ee80f901ea35d206cc8250e2603cc64987111ada03dc6ad84fd01fa1eac3878d6f069e07ac4598705073203640a186a10d02333c0b081651616006c1ba836b18aa091c67f40d98f5607ac38787131ade0d3c382882501fa0e6440091bb0e221c4c6b684fd11661c1406c801b01fe1a8206cc7110e2635b427e870f1ade15940f580590e0a0364585858904aa16c206cc7130b720edc0b08ccf06ce0dbc67f8c5501b246920a0c3b70762171c0c980450e221c4c6b684fd10021d043878d6f0aca07ac38280611a4612142d881050b1202ec8ce8b0a81fb1c4c1d883ab05520a9c5cd8c0903f20b740c491f681ef1c4c0798c930f561c3c6b7834f03d601643888d6d0e0a172c1db83b502c605740b481671616333c1828371073203dc0c4811912b60aa41538b9b23ee302207bc7130e2235b42e383b70762064c07b81d512b503de38988b3054e0a846048c550482006a079c7ab0ede1d3c38787131ade0d3c0f580590e2235b438285cb076e0ed418580a5142203f42cf84fd1ab6058c0b48b0b199e0dc41cc81dd017604544ad80f70e260e3407981dd02c62c2a07bc7130e2235b407e85071a4613f46ad859f0e9e0294508830b0f561dbc3878d6f069e07ac02c870502c605a45858ccf06e20e640ee82a901ee2e6c0308d7481fb1c4c3888d6d0e9e0294508830b104a1d040f588b30e0a171c1db83b10d4203f409781932376011407f801b028207544ad840903ae041a204c05904ab1204204864683af1c4c15382a11812090462a41d580b601746984141876e1c4c3888d6d0e9e029450880fd06161c3c6b78705104a1a843d5876f069e07ac02c85cb076a06ac0eb8d5b02c605a45858ccf06e207541cc80bb01e605020ebc8010ede1c3c3898d6f0aca07ac02c87111ada1c142e583b7076a1a046678161161616242d881d7017603d40a0c11512b503fe388871301fe35b207ec7110e2635b43a780a514220b2407e87991bd103fe0ae815b1ab61a0466740fd81fa1c443898d6d00b222cc2e583b7076a0ec40c481290232256c0498647238634c411d803f0812006a07ec7110e2635b4185870f1ade0d3c2b2879a814b0c2c0f5850b026a060a02cc70f0e2635bc3888d6d010e03f450881ed0a160c4407f8c9304aa17041db83ab038e1c4c02c88b321ea029469940ff81fe0ec41d5814105ba1d8e13281fc8ea307b48f2469b8252466a07fc0ff028334cc09780590e221c4c6b680fd14220c4428581ed0e1e35bc45981290306006c3a780a50e522aac2b2834f240103fe07f83b107560b7411681f90281052e388869a82831c3c3898d6f18120d340a08b0b01fe01643888d6d01fa284418881ed010e22cc38285cb0b8e0fec6918d870bd20f7c0a5820f18aa0dd414e874387321eac394878504b5052e38787131ade0d340a08b0b01fe01643888d6d01fa2844188850b03da1c14667821d06e2052c4ad82a700961cce1cc81850f5a1cbe41387508297172c1db83b501ae045a0a0c14b00b21c4c459814107ab05ac00d4141999e052c02c87131166050400d42559556159409a91fb239a060a112c7ad0731050638887131ada0504340816d1ab5052e1db91ec828303fc10187110e2635b407e8a110622))) (q (q (ReplayFast.packedGroup 6 0xeac1d18339049e094c2dc85c10a9200e42e585c71cb639c47678ee51c2600bc8598955025205746f687b70e6e02640348b5d044636323dbc5d1076a0ec411a8eb31db91cde01785cb0b8e2abc04cc3e507f20f3403187b701de04244168dab0e6e008403881ab01312abe0348aaf12ae00bc1218c09172a06842968aab1d8e10ec89c4b958e261c4468e8d610bfa2e52604c02f0c522e6c0d08aaa8ef3090c2e883ab07460ce4128827b0b7217042a487130e2230243bc8e3b1c9a37cc618c52f065e33d4617c5ed19ed1de62e987110e1e00bc106877f0ffa1f943bc8df51cca049429784a5097219c47364779841a1de4417878f0ba61c4438790b305864394164832f0ce6383a604c2430ba20eac1d1833904a209ec2e987110e1e396c738802f216630241064af98e261c4457c4a398486175451c4721801a1c843bf4c1d8bf2336a5d0cba10bd5249e017892698131de4417878f05860b243398eea958f0e8c1d882fb1d623adc75a8e45158e39825fcc2e902460cbc8724ba187462e7c12185d107560a4c4a84b9f8ba236d47598dcc9737129c3ef882f0f721de41e783cd086a17d41044b998c5635224a0c713128230ea5c7c27b21c92e06659867f1a752dfe38987111ab219fc65f4b5392ae2afc3158b318e262cc24aec5d5007a25725a8c7171c8522d64ab87130e2222d435a8b5d19fa17f466c48b58e261c4438788b496632e3c8888d1692af1c4402c8d3112ae17ec6924b0f8d7e44a42534abf8e261c4455f4b0b8bf217ec6184af998a62cc42fe8c2e95ef0e8c1d882fb1ba236e46ea8dbb158f1be48e84ac58e2201646ae85f917252afe6268b2f0bf2312a557c01f1b192aae1e78aa9801a1ee44178714952f20bc8c44a118e261c445088ccd195217e46554727805e3bb47388ecf05d2137c09387270419293e26f91b0947300e48864a2d9c263bb4738812305d24392509c5ef16d92846389871116a22d4c2fb8b4892bb090c00d495b96fe2e042fb8b6292af1c446988b9e8c6f1be431b49558486175400d47778e221dda4a3c7130e22310461f85f71851250669f862b1a711dde3bb89410cfe19f460d49418e221ddc6678681189d2036417880c924f3654106492585d2399248fcd550d6a355a472c4d7079d22d66b58b990bfa3482459ce511dae0ba4734483b8e1e333c64e86b31941029e35c86b7014d20ae38880590be217b45cf48259046351c35a8d4490471c3c6708ce70d6633923ebc629124e030456247ad85c6083221ac62f0c5a0162123ce0d0a623b92121c5d30ba21c3c12386cb0e26090c30f8e8a848f0204042807d048e1c4c2e585b90bc211ac32282410ba21c3c30f8dcd0b8210d42a58e7d0b820eac1db81c91b4a382c76e85310f5a2fe454b80971a511eb62208eae848f02142e085b90a960edc040919d075601f40e483b50b9604541d1846f0f5a380c7638dc71d821f5c12382990286179c37c8ec28faf1c4c3eb88231c9209f4493891f0c5224a2411c5e90bce3a9476184470df2255a3ebc713104603040618ac50c522b1a3d6c0850b8216e42a583b70102467403e83b50b9604541d187ad0fae11142208e0d1dca3ac429885e90532209447980c71249209606080c315851f5e1da83a31ba236c46eb843f0a6237142f485e50532375437c80590c5a31423d6c0850b7202042e5846f0b82152c1db919d075601f40e483b5022a1c3c3d68e0d1b52374477285311a8a2a5c6a3895515ea1ad404880bf19c22fe411f8c3c8f5b02142e085b90a960edc040919d075601f40e483b50b9604543d68dd71c26209412082430fae208c4a0819911c920962e887130e1e187c76e48238fae02fc527819b18791f5e3898af915ee18ac55f47ad8f5a14c46fd47ad8e261c3c6a08d451a8e18ac35a8c3d048e33823d5cc291a2218ac685479d957a251a3ccc1eb026e0c340c3478580960a9c04887ee8f030adc08a4777983a4364626476d8322054a1fbc49b057e045a1fac3f50b8a0fda3b4c3630de91d1e24885690b9d1d1624c81148e7f19bc2b886f2839707cc0e546dd869e1b72398c5b30b6e10d2395c50f0b2e122c2e747298bfe1922382c47f0841191e01c80e28b1316c48f981dc889b14041f5441383d60d040ce81ba881313fc0c143e383de024c2b181be871b07ac1a58091037d0e2632d83bf0256132c25a430b8622142c182c5b123de060a122c65d0d95071e3c0820a83730a2c12840a7814e3a620b4c1370abe1d420b3c8090e8d057e1558487020502be1db85cb076a04640188114814f029c1db85c10756071c8ea80330e1e1c446b880590b96171c8e7870f155e07ac3888d7100b2172c2e38045015e0c4428585f70bf2349c5d083f100be03644ae80870556121c083874510321d4c0c240af8e1e1c446b88059142602bc030915c815f1c3c3888d7123920162053c70f014e05a43888d7100b2172c2e383f12391029e05391230489029e0538041014e00cc8e540a7814e34cc38788b50b961704218808521e9029e699870f116a029c87a8d33060a016438780ad12ba121c15580af155e021c09787111ae20c2c1fe8059090e07bc38787111ae2057c58783891a9e101c6b48559033606e43b587b51016468c0b38d5e8713016424382ab03de1c3c0db80c10b1a06640818d030e7e21243eb844d0c5a) (ReplayFast.packedGroup 6 0x293c3d5895710561cde315873690571c4c388895a818b17ac12185d1018a20ac128863f12792afe3888c1d16b92abe45a87110e1e2abc35a8b590bf2338a49ec5d30ba21c3c36587bf01321f941d183b105f6090c2e085b9076a152489c883b127a08d475991d88f7f3adc3df8eec927b2e8459886831d6a39bc7088ec3065e1104411482b818a46dc3f2cb511cb1031655f83a307620bec2e385b909ea170449e863f0fca46b40628e5b0a920f1a062c5c70b7213d41d183b105f62afc49e863f0fca46b41d183b105f6026405d83b70b8216e42a4919d078e03148eb8e708fcb174c2e8870f159e1b2429091b71c9a37cc71d8127216a1f943fe879510552b3e1d583a306712b0612185d5076a0ec4882823a927b026438987770c8a3ad472c843b005a2dfa062cccf013202ec12185d10e1e0edc2e583b518363304567863f19660304062893d022a2b0412791ad193609b435a8edc9583306c38787130ba20c9c11f861f1cd23944764812721c92afe1d182430ba21c4c1d5827b0c8a094421d83390132174c2e8870f0d9214848db8e4515ee3962527ce45088e394a491c0bb0e261c441db85cb076a30ec6258c4d158203044918abf0bee045c02f8c2c815f293c0578eb095f32be45858b330bee2c9a5bfc7130e22312c62683cf0bf2445a5a9c549083128e62e085b90a9228e25a8ce4509be393257bce4d1be600b48854a4f888a111c75247c98d6a2e723dfc4df1d9d1d6675884df1d9502be2208ec08133174c2e887110e1e02642f185e915ee1b2c36483270a4202bc6e28dbb1ba236c409187bf0a86371c21f8079080a1f2440e87910eb11efe57b85d30ba21c3c36580af1b7636c409180990bce37542f48dc50d92148419387111b92137c85a87e50ffa1e543acc2c505922d42057c0990486175401d80af0035084e7708eb11cd6293c76540af825a046c12185d101320a2c126803b0ba61c3c57b86c90a421b2c19385e70bd2178c38883b70b9617042dc83b507620eac2a3875916fe0b8c109816b02b604a407680e3015e10ec3df826503fe046417080690ce20f9425c8e69058e1e543fe87e516a612947544b538f2a1ff43f2875d0f1e20bc3dc83cb094a001c7038de321f2368a3dfc5b915ee174c2e8870f0d961704364854701320a2c05785e70bd2172c2e387bf07f2171c2dc84f523b22d4a5bfcb7f0132179c74f4b7f81320a2c01d82170bc617a42f385d30ba21c3c57b86cb064e1b242908243049a1d642dc85c709ea1c4c38885cb0eee10d45cd8eb3045a0fe46c391db0c562dfc33e8d1e973702642f185e90bce174c2e8870f15ee1b2c19386c90a42090c145824d0eb216e42e085470b8e13d401d85cb076a0ec411e87bf02b20fc403280d512822e567418e788f7f090c2e880990516093401d85d30e1e2bdc36486cb076a0eac07180af021209e23accee11d623b2c70684df216a1f8440e875902521efc1328e2e95ef2bdc5cf4b518ce6374a57bc099048617444aec3ab07462546145895081332d4404c482b9c760c9c2e987110e1e0b1416486731cad026657b8099048617544ae882b1735257604c8af70bca090c2ea90cf1ba920ae5ca809915ee17441da83b10df225746e68eb3046a20aa5cdd0cf1bad2e5e8f491c11c0d2e5657b80990bc2090c2ea90cf1ba12cc638880591ace17e45cb4af7813217942f08af7166204b42e085b90a912cc61218b9516612bde57b8dd6966304b4598483b9076029c6044b318bc217945cd83ab07460ce45988e5b1c7637cc72c8e4d065e1be42978cfa96630eac1d183390bc217945cd83b105f61c4c3888b311dda384c7678ec71ce214b41748ccf198e331431485f7196a0f4c6534b318486174412785e507460ec417d87130e1e172c2e08ba118122cc44594c098e1e333c41d86b519912e86053883b17420ba470885311d852e8676f8e6497370e8c1d882fb07563b947298ee11cd60ba419c8e0d065e20ea5cac45b22712e0e389870f00b2358c35a8cf49663438430e4099848617542e985d10e1e026436586c90e2e36e459890c90e2217042dc812d0a8e2e5434c816d17052e560b58b83815e3942598cb31048617548644b318ba6174438786c90e2617042dc85eb05261914230812d0a8d2abe5c185fb1a1d02be12185d10e261c3c30e861f04da101c11f80ed015e03a22f8c7110be22cc23d5c7130f5528e63878d3d1a7e1acc69b43c78e1e0f1c0538cf30d6633c2407c81d101d284e2968d368c6b1c4c7708ec31d9a10fc2958634923f247c8d98ec692ab437c202491f9cb63bb47678e131d8e00bc296910a905b1be435f47bf9c1a379c6d487bb80e243e22f8c5ed0be2284a3dbc0790ef314c420247378bfa352231ad0bf18790f1e387891f19dd02665cf8ba1147202647548eb71cc21c4c38885c10b720eac1d183390a9230c46ff40999472177c12185d10e261c442e085b907560e8c19c854904a209ec3bc82e30d32135c04c86351ca638ec7268df30a5e0cbc85a8cf519ee33ec3ef85f70c5220bc3dc83c68c6b00bc31a8e6b1bea399409287368c6b00bc12185d50ba242cc0ae8635087610fc20c8eb91c061cde2978b9a8c6b00bc1e787bb0f7e20743fe880f0efe18d42f8820882bb1c4c3888e0d1d960cbc29790b519ea33dc3ef85f921b5026626b82430ba2)) (q (ReplayFast.packedGroup 6 0x14b48d987130e22350c2f68d40848b1c3c122415d82ba208c3028eae9047057475283d90132080c8748ea90a56090c75885c10b721ac42a285cb08d20ed41d88717014e2e0c75786291d6608d4598415d8d620f6404c90e907560e8c0ae8737867218d62e085b90d6215142e5824308d2029c21f8e630b8216e43588545172e380c5c1832f0c5233ea053c823014e18d20aec3d9048605743028ed282bb026487482431d963b042958e6b0b8216e435885450b9611a438b8635015e3744040825104f63b2c093802f0e2238340ae832f09ae1cdc87247178d622b3a31ac70f10490f662e085b90e2e46dc1ec86050c22152c76e820307460ec417d863487b30f641df80990bba196c3e44727810203b21ecc24307b2183c3028eaf0b8216e4308854504060ec41d1891f05f646dc31ac8b310750f6612185cb0b8e0f641f882030e2e17042dc83bd0a8a18d47588eb51d6e1be45cb88b08c6b17042dc83bd0a8a172c23485c709ea247c5cb88a5115a0f0c45743d9a36e080c1d183b105f6171c2dc84f5048617041da83ab0e2e1524563802f0c6a09ec14c8081049e0f64738891f1c263bb451687bf0e4e105c174819d22fa29b21ecc5b90b821c5c2a4820307460ec417d87130e220f1c41d83d91c223b346188e6e8c6b16e42e085490b8e13d412183b70b960eac1288081010a01f4238919d123e072431a83c715f2137c37c81431c0d23c607880ca916b389c7598eae905702643ebc5dd0cae1f267198eb31da90f6626f89248487026430590b70e221c3c12190e907b238ec72690b30f92197434b86950d921b2c17184d70a420c9c87747c9813243a471d8e4d1be61c442e585c70b8216e41d583a30672396c2a4832f0a5e2e0c67b85f707e2335a1ecc0990e26182c3218293048643a42e586410b7211ac04291b7049e0ef42dc85c10e2e152420b83d91c451eae29784a48487172c04c87130c1619042dc8643052611ac21d90b7048636e47228e59005a1a043d586591cad1eae6f98e5b2242393432d8e568d030ef41edc0990bb9090e04c87130c16190c149827b1c561c5c1218eb51d6e39845fc8dfe84873a7c04c90b70e26182c32185cb0c8216e4149846b010a46dc12783a307620bec1db919d0b8e17041da83ab07b6135c34081c904ca08d41214681a36e1c5c388870f0d02333c33e8c9f15a6334453886b50332384a340d1b70e220ba434186811bea2ab4680819916190f6e04c87130c16190c13d86410876249c1748e5e84870fc41ed8956817f14bc85a40998486026405f8ac08eef00dc00d47198e221c6486b8cce8e3319f43418cb681330264121c0bf0486175401f801a8be31c6400643d3888e3a4a062c0350035026604c80bb076a0eac1d180c5053218fc2f085f11c8a38ec1e984350882392457b8e5b067237cc45a832f16ba17ec55f45f1813202ec1d183b5018a0a642ef8e9f013202ec1d183b5018a0a642ef83b105f6174438b85e10c7e090c2ea87110e1e0edc1d583d312ae10d4508867f05d239c473084411cc6105419c919d049e22d488f85f10bf61f245af43d3813202ec1d183b5018a0f4c14c40bf825a02fa2f8caed0182253221ac713105610d42fe85f91a1510d638987111a9217ec68643db947217c21e9c5e115e1031604c80bb048617542e887130e220edc12680c507b617842f28e591dc209f44ad83d3124611147618415223e46743eb88f087b7031404c80bb0b9616e421a83db1cb2177c2388a4f12451cde1718698886b031404c85cb0b8e0f6c72c85df07e224f21ebc223041503161eb80c5086a19ec4a94435817e13bc3bb40c587ae172c2e380c487b7090c2e891b704a10f662e585c11d66099421c43d78cf6090c2e88251017e026405d83b707620e8c59985e105f646dc729843507b61cdc1ec83d7233a04b40be43db87a61eac1ed4b338cf6090c2e88251013202ec38985cb0b720eac1d185eb0c8a11ac19c8af7817e174c2e8870f15e7150c364481f9026207a419c813106528e63418a1092a70ec41d182fa92471c4c3888b2b188217e461f48f180b2315c2fc8b34817f090c2e88099017602fc2f483a3076a178414c8af68f570ec41d18e5912ae1a0c47847378f561c4c388873712ad23c617d8a1087b70f4c1ed85f0818b0fc44ad40bf8ba216e404c80bb018a174c3878a390b821b242a385e70b8e13d41db919d172a02fa39bc82b0e6e251a05fc2430ba217542dc85cb013202ec2f18471082a171c05f821107e217c205fc0990176090c2e8824d1246447c4788af3017e254a557c8b512ae18a45574a39818a179c59987bf147216e42e580990176178c23882430e1e17042a49139015e2e5c4124b33818a090c2e88a3904a208542e385b90bce13d42f185c10a9216e42e58099017611c4121871122720f1c0578eed16172e0469f4af98eb23b82478c0c3018e23c251cc5c70b7203142f384f50b96026405d85e308e2090c2e887130e1e17042a49139015e2c2c57c823f0c3e476451c8edc95f3171c2dc84f50e1e2be46228c43187a1acc3df4b0b8b7217042a485c709ea1c4c388827b15f21efc5cb8d431a82351c33e862b1dc12be64a08a391dc9031604c80bb07460ed406285df0532090c2e88af784a246dc721495b8e222be249ec0bb07460ed414c85b90b9611c438987111ca6) (ReplayFast.packedGroup 6 0x1f2638591be8f6b07ac8fd41bd83d606f20ddc1eb037506fe0f581be8dff1c1c37f47018e0e1c0237ec7070df904060f781008d431c2c35046d98e121b62083c1ef020d040e0f78102830f07b40c3418183da06020c1c1ed030506160f681848db71c2436d46df8e121b7a36bc7090dad1e963da87a48f1b1ed43c6476b8f6a1daa3d3c8090ff11dd64048774801b1e9c00647978f4e1e5a3afc7a70ebd1d763fe875c8f8720643ec47bf90321f4a3c4c8190f111ece41387f28f63209c3f647af904e1f0a3cfc8270f3d1ea641e87f68f0720f43e8478190921fd23adc8130eb51ce640e87388e6b20bc39a45b1901616c23b4c8050b611d6640185b08e8b20042d8473f8ffe16c21ccc7b107311c963d78398801b1c9400647158e2a00320ecc1e903b1076e0f481da820b07bc08241dd83d2077239bc70f0e7d1c4638891668e331c3c3b4471783ee1e0237bc1f70e89057e0f7815e8827156420946f5808246aa379c3bf23f11bc60f991a68d5f07c48d246ad8922461a08cc1f70231044e0fb8112822307dc088411783ee045a08ac1f7022907160f981c4838707cc0e141c983e6072220ac3bd0829194e38986528ca31c4c328464f8e26193a326c7130c9912ce1df84b289630efc25843e187760f821eec3bb07b90f7e1dd83de896b0efc25a44b7877e12da20cc3bd0831064e0fa8192882f0ef420b46ab8e1e1bda354c7110d5d1a9e38886ac8c6b1c4435545c78e221aa22b6c7110d4d07960f881e4895f1c3c37a44738e1e1bca236c70f0de110d603e882287ef07dc1fb41458ada05121edc35f22f90f66042913887a700cc8ef43c7904e1e0a1dbc3990b6246043d943ab8f520e62123c3990f6a1eca122c5e108ca00f48d0400b80f6042405a400989be14ac00580070012090e20290fd094d002e26f852b0486002c889424389be14ac86541c7824e441a0dcc4730b6e11b20aec65b0bb9052e01781c6814f049c251405980b218147454059916a02643888059014e197c70d40af810206e2053c05902ba0264388870f014e183c32e82450d921a5c34a83270a420b8c26b82f91c7646c472640a780b2026438880af0bae184434b82f9014d02be02c8099015e0be40a587c8815f090c057815d076a0eac1d18e531cb60a6419c86350427021412840af815e0ef44158058815f02041d583a312a2029e121815d07560e8c72987371cb5016638780af0c220164053866115e5029e0538ea280b3090c05780850c220ef41e384190a42091c05383b704260f4c04c8059088e462c6e94059848602bc0428611077a0f1c20c8521048e029c1db821307a616e42e384f500b20f6c32c8ee880b3172c2e383f100b10f4e7708ecb1c1a374401683d32215084e1098ee4848f02bc30883bd010a0f1c053815d07b220940578611077a057404c824687b3257472d43c7815e021430885b90b96090c23883b712ba1c5c05786110d010ede0578611077a029c0ae80991cb6091e8c58e568427375c22383c6815f029c0ae82430132172c2dc8469095e02bc10983bf0e321f941db83d880b3091c3898711086a01641078941128e19f45cc43d99d8e375c01683d9236a106c8d48edc8e330efc41243b78c1e0eda109c0a70b96090c2dc846902ba12bc05782130fca0f1c307870f0b82151c87d47178cb21f221e3c5c70b7213d438987111dda1efc1238d3b128234e42fc820f16f9084e2e582430b7211a404c870f0b820204145803b02e21c9c0b585470426183c8c186c88427172c2dc84691d8e46cc2dc85c10a8e171c27a8ec71d9e1efc5098e12815f057405384af04860264772860f078e090c770860f1cd61d6476581270426374401680af2182444a109c24301320204145817104a20b8c8608327042512be2e582430b7211a404c85c707620e8c7298e591c92396c21f860f05f6091c27a83c7877e0ede33085dc848f1c643888b0a814f090c04c83b70b96171c2dc83ab07461ac41e383bf048e029c04286110e2e0ce4128828b08e2079420c84af07e200fc2ee84ad02fa083c55744af877e026425785dc8f731be474f40598e2201646a685f71a211c5e308815d0b96171c1da83b11cb21be47288eb3046a0fc44ab40a7848e0f1c1df86b102ba090c2e585c10b7211a43dc8717104a1f942a580a6907700b4865482581320204145803b02e21c9c0b591c48f9b1afc8a487cc90471814136824e8fcb02bc21f8dc68f731c442e585c71cb2392437c843f00b235342fb91e6848f05741218e53078e091c04283bf007e4432123c2431cd61ac438885c10b720eac1d18ec10a960ce47068247065e30bc5c143d98e261c443e3882f0f720f2c2f985ef1a910f1e35885c70b8216e427a83d90c0a18442a291d9078d0f661ec86b10486172c2e085b910460ef404287e50e2e0944145847116a51f962e385b909ea05741da83b11cb21f9437c91d3158a3acc11a482387b21ac41d583a30e6d0f1e35883ab07460ce41e343d984860f647698eb31c5d1c7638e800c8faf00fc0be43d98c0a090c7694171851600ec10e415d87b205743088099077a1f5a0aec3d90132090c38885cb0b7211a40ae88230bae183c34b86951d8e3adc77282e309ae05c40b791b3124e09ec13e87271bad208e0ae85cb048616e423483d9013243a42e091b7048a3b3c2a28ec71c26)))) (q (q (q (ReplayFast.packedGroup 6 0x10e2411c5e3104535a625786769acf093c128826304ba359614483b8988309946204d63891a18f4126825d04ce19526b0c2670c413106126824f188235026aec2b101ae04526adc26504ce10e26acc5b30871355e36686d30cb21aaa320c6410c92355615986549a9f184469483d907be4684686c5911a19353613386229a9716645854d4184ca1d8c69d8d41040124f6295893c9a932dfc36d4d47801e350e127824d03fa080469f83511a8535061a88d409a8b182c1264d4386fa350615783b89a7f080418d81fc9a7b08cc0ff4d3b84ca1d8c18d8200997f010c65f4d39892e194a699c22d1a650a5e01d85e3052e087269bc373076d34ce0fe835903fd34c627981789a5f010c8d04cb58c0a098c1d3820106ba32d2694c0850829349e29584a6886f12242374433886e16fc2194d2584c6449c1ad82009a471444354422f806a08bc10b42438a56090a67ec081051600ec30585e319fa02ba690c4df0d9d347e12883530499347614082bd05720864007824c9a2f0a341264d0f8c16178c3244d0d8a1e1d1a685c445080933c62f4804319e1340e1358335049d33c610c8cf104a134061368de499ff021430885e90086084c67ec21919e309341bd831519a5339e1288cd3049933960dc80430b3606e423785e9091605bc1f04ce3888a1cee202873b0199336e2e8821c99b3166c32447b98c221ee2669c2b506a60ee2668c5310d7d333e10c82170ba20dec1284cc580763312666c3d108d533260fb81f5006a08b40314cc783ee07c4662c28b01c5313e2f28c4e9983187c310835d0aea11ca31ec48d0c7a0acc3294cbf8bd20f7a65bc5d1196b188c659c61f1957124c3294ca98a1a32862cb85ce993f177c34a48238c86192441182189927150c20b41138232044c1588abe95e3144435345ad8b4616ac2d686b506da2bc262cc12d09e2197c2594c5786461aa262ac1350811314e28f832503253146287851d02f1313e02084f3234131368e68182989716643574a2f8a3e1aa20bdc999167e04dc517417782ee00440bd4c458cba44da621c28d172d310603e824d06fa093a567c5690ade12d202cc059159d253602c894c8e8f01643a3472b80b21caa61fc0592319173e02c85ce877301641dc4c3d8ca619341598c3b84c20932618c02d079530be290843b083130965878b069503066c5404c23984630943598c20985b116c20c4c1d8b1e0de48ca4c1b86f21c02604c58f06f20eda55cc65d21e12ade4238700942f285c55c819d156d2fe625485469743057c5cfc72d0ecd2e761f283ca96ab13cc17d4b0f99f206645534ae589de12da55fc0810499202e37c8b0e8fdb1acc57247b9810a093a389c04b0fdd1c3e5b58b6f0c562c9a340c04307c1172e03c880a8b8300d411680688b730eec87843b583d60d2c04b8b54874707640eb85b080b33a2c389870f0b96170402c860521c618720eac22d03f9036610f8abe813317fc2ee405983aa3a6402c86b10d02196c301870f0e2618742dc87ed07b10166301870f0e261874215868101320ed41d1805908b2116c14c804301b21ee474941d58c060ef474c91f503aa3a8a340c6030d010756387865903aa1b2a5cdc4a9099d0ec613e802b041102661d88059077602645ccc6050bb92e5e302826d22ed2dfe8de87448d0b17b434243b196fe3a645cb86570f720ec474f4b9796fe016402187130e1e175c30f8b970f73196432b87b91d452e5e13680d88763390c1d883a305f6474472f484f845a213a5cac60123152dfe5bf8e929707180c03f842b0829213e01a82188f871f0c4274b8180521a7a5bfc0990e2617fc3214b5f8f061d025aec3190d4d0e460f787690eb21cb439781050722061a5acc00f022a044c15d806896a707140e4835b02a52d462b9835503912cce2b3854a966303845854b0d8106006a585c38503c92be6030832103252bde6df8dc30b9d1a7e55483ca8d0f1a7c3434401887e1002579c51303252b160938ac495e31b6c576d1bd230902760d5809d0e7217c2569c59b03c92b3e1ac82ad07712b1e2f083de958b0ba41614ac18926195255fc2c903fd2abe0c48152916704744594aad857e126c32a491f89be247a54bc48d07bd293e1bb8a39a2e61c02516c31b0475284e25c84a494230b440ff495d85f605ca4adc7930e39255e78b801f1f99254e1ae86aa899304ac26484b492a3148426b8946929b14e429f85ce928f198425b4941891a194249ec40521fa1292493c793058d202601483cc8d9f14b440446cd8d9e175c36649258eea0e62491c2e90419247e01783cc916b1a1c2fe820a9167008439148b190061c02457c3e9079922b6391879505852126168914e907b125408b482f8a3e054a415c2d50401209e2bc836303950a1e2f1828704520862412c127203d208e24682bd0ca9207670e83b690331014409c4d708764682405c52d07be0f8421d84d71013101487e87f4900b181c1dd85e12315200e403885090030b2410047ff803e1ff654b87148fe700b43f947f9858e1fde3cb87ce8feb14b485a47f388820f3a3f6c5690a911f961b991748fb307ac8cf47d386da46623c2c4850f0906de23e81b683ab02640ea430b83da0c2a3cdc3470f351f460f5912c82d314140b440ff8abe03fa3ccc5050f31113623f844c881307b420447058ab61c1236ec7090db9) (ReplayFast.packedGroup 6 0x19b462b4aeb8b920ebc0f88853108a1bfc33d86350cd22c1a2d0c1f103e638121c5c1f11bea06640ca81f307162acc0a18469061a07dc0f8819911e60aa4024834103ce17341d9870706da374c12383990356214c0b381070b42121c3808b030c4e19421c5c1f11bea06640fb88f308d206540f381f30752170c7018aeb07160c0c188830915a22c14565820f1606121c0a18e070cf61a4457f85870dfe214440387cd1c1719ac3554e078b920ebc3534aeb83e207cc5758e0586da050a575cdf5033207dc0f888f315d638061558e0095d737d40cc8e0303e20d040ca85c903ce091c4228aeb159638145828c570cd61f34583c6db160d38166fa819903e2083c2f68b0295d7079c6fa81991c060d04112872f08d204d457581869c0707c43868e01841e2c0a575cdf503e2066423481f711e6012c57580450b9217341fd4dff810e10e26e9c0490552374c0c34df583e637d45538dfd8b860ea425786ab0cb237ee30786d29beb1b54670c19519af1b3476d4c238eb21ecc2704ae183ee07c447682ab15bd29fe0f881f315c2066c53f4a8183e207cc540496783e207cc0fa8967033626020afc15f0356060a552caa503322c123e6c1990aca2c1a234c1f103e607d44c5819912e106562e183a90d6212bc0fb81f103e617341d981431a461acc4a1819508d20aac492446983e629ec2e183a90d6212bc67c8565069e07c456e858f06f21c1c0f385cd076611a41238853225e19ec3e689258caa33d23e6c1e703ea27c40fb89430b920ebc24383b70a161a9c67b446983e22b742c7837903ea27c40fb89430e0e17241d781e706060c441848c9d19ee31c41078cf5090e1a9c6cf867b0d2233ac8978cef09f2200a107c5cd076619520cac5c307521ac425781f103e6050c69186b314f633e42b28add0b1e0de40fa89f103ee250c38385bb03ce17341d986270ca233d431584870c52308c670819508d211bc05d858909fe142467783d119ad06562e183a90d6212bc69186b30b9a0ecc313865119ea18a40fb8943055618ac37c81f115ba07cc53d819519f215941a7858f06f207d44f8870703ce0e843e68299040624945ad820f193a0c0c1d5920305d92496155830d048e211436f47cd99c2189c3e681f7128617341d9865119ea0aac0f98a7b069e07d44f881f115ba079c05d8ded051624947568e4f005e43947334925860624940ee4d2383e207cc35c86b518491ace0f881f30d662a065408ae28f9b16ec2e68081010a11ba34bc6971a4644d23bcc079065e14c43bc86f90f9937ce15682789adf35cc6b74a1f83d607bc0f488db00ba287a6f7c5190325379e14582189b4f13ec2c285b09b4301a408b4d298c2234a26cfc31f0cda1aa26cdc2b70231365e03a81230019364e305829304a1363e09391ae9afb00bc00646cf80f21b3a39dc44504fa1cea6b9c3e1091646826a3c717091e126c3224ca9882e122420c46d18c02196437086d0973b18e4246865296ab00942228954959f1f3c2024ab1851e0a0c1dc4a858b6a16dc1fd83dc928b18146a3470f891219845678661128e32a425a4197824214ac25291290d79038e32c80b38c1e1b84365408b8b8616ec045849f0a8e038c203806d0166366c0388df681cb0ebc0f883a103ea01040b98b5502e9038e03680e303ee07c407240e381c62bdc0378d9a81d30c9c16240e383ee07cc5c19127205d037e0b98177008213d2045cde71b4217240fb81f10b9a01b406f8d9300de36bc6f680e307f237f4074808b080e039601c80e481d30fa46be408b83ee07cc045894501122a12071c06d03ee368406f8de71b2601bc6d78ded0b9217340fa803107e2019206fcde71b4207dc0f885cd076607d4003806d00ea01c46c78ded198a367c6cb80e91b4e194c6f7843b01be038c13d81970e1e087c104877f00ca44745ce470f83ee07d4031419780e2365c6cf85c9075e07c40f985cd076635cc11d83f904460fa451881971561037e6cb8d9f0b920ebc2e683b30062037c6b9823b07f2088c1f4870e9bdf365c6cf85c9075e07dc0f885cd076603940188d7304760fe411183e916de2d8c3148b6a81d307dc0f8829308c203a26f6c1f703e237a601e845b01c9379e0fb81f3224e387a6f1c1f703e602c26d0ce7b1b4201dc57bc5c90b7617342e18af6816707dc0f980b29b4307dc03681f10072039407185bb0b9a0a4c2348da100f205947024da19bc636840388e0082cb07c40fa812d02c9378e0fb81f3224e38a26ebc0130bbe197c2ee4dd5837607648f587609ba71cbc1124dd1989a06fa471c58f06f2076a046c11f1159022e0fb81f3011602344714d5d891e35726e6c31b0626086a5fcc277040103ae2b3859117f103a6074800f01d53726031806909321c5a6e3c02d08822aaa6e2c31303fd1e8e188850b030a1e8c0824dc38902156c3ac4dbb877616dc2da83f09b730c548c94db5806605f23d5c1250f5509ce28a850d07c109c613a8271077109be137827307711cde1ae87369b63020c22d8414952f34e454b86529b57458454b86549b5317a40218cbf2342143c1fd4da5856618f469c8cbe9b47179c8ac4d998c12118420a4d8d807e0bcc10e4d8b891e361e2c984709aeb15e48c74d71885609dc05a45c1806a170418e81fe8b83018c37b85c09adf0fec1f04d6d8ad612ba6b5c49122c6)) (q (ReplayFast.packedGroup 6 0x7cc0ca8a251bee059c0a1858f14f60dac0e9838b03ea25c4188850b03ee23a438581e706560a9c15585251492226c36d86190db22a448de84810ac21d12195c70b03ce17341d983ab108e1c042f686270a510b2e0f881f31bee3a5c0ca814314f6074c1c585cd07660cbc691832b059617b4294c653113514960f981f711d229ec6fb8167054e0aac524861711350cae0fa81f312e219943338a9b14c2055c09c8ddc8597059c2ff819503e621e40e9838b0b9217342ee85e10be60fc454541959bee07c40f9819505961ae40a141d18cae0d220cac1671d2e1b4475081f103e6065450e858303ee23846fb896703a629fc285870b03ce14c429281d114ee12043a28783083907460ca8df703a629fc0b381f103e617b453e81430c2a1aca0cacdf712ce074c53f850b0e16059c0fb81f103ce066c2ac88ed032a2a0416585310a520cac56a861503a10cae24080930e8a1e0c20f42cb82ce3a5c3688ea0832b07c40fb8df7033623b42ac896703a629fc285870b03ce07cc2e683b3069e1b7c41c88430bda211c56f86530c4e050c0ca85810e02201c1bb847d157618f456b41d382ce3a5c3688df703e207cc165832b0286074c3598ea083a707c40f98df702ce1b4419585570336050c2c0870703ee23b42ac896703ce07d4334866b02ae2b645648505026e0c240e945579bee0cac4b381670da207dc0f881e703e607d44708a1d0b06050c38385570cd219ac0ab8a7914aa154c28283090272074e6f585310a5e378425f860303a61fc43f58d910eae1d1407d81868aaf07c40f98a1d06f2160c2e483af15021acc2ab86910dad0cae0b386d11bee17241d781f103e606740cf81430d7216041b6832b14560d0c36c86919072211c37f85a18cf61a9a195c1f103ea07cc4af86690cd6055c5108a1b027237aa165c5c9075e1a9c6fb87a30fa2226c38684691d2e07dc0f881e703e60cac0cc834111e6168415581430d22348c19786690cd62bf4565813706120b2a348c1f103e637dc0b386d10332050c2d083410cf611a40f3887f0db61f3436f8839108a211c12386ff0606161c568869115fd21fe0f881f303ea19a4335815715fa04dc6f5432b9d2e19ec6fb87a30fa2226c386846902ce1b441d781f703e207cc1d483b3074223a451282ab06d6050c2c7832b0dfe212c4298e37237a21fc19f8267149121fe0f381f30db2091c55383090cd62982195c1f103e637dc0a18a2506d611a40f3832b1a460cbc334866b15362984184813905951f463d181671d2e37dc0f98e0710fe066443c87d090ff07c443f87d0913707c40f98aa303322c0a3f6c5e507e11e8e0b38e971136381c32b87a317311f462e683b30cae0d2432947a383ea07c4346868f02ed0e2e6fb838b19ed1b6e6fb81f103e63092355c0790a5a363a336c267049516b60cc8a60871707c40f98aa486eb179c2ee43718bbe05021a4c5df0131083e30181d380fe10ac20b41cf973e041a0d8c30d1ba506560ca86b70d6a2c220cac7ed15b9059e6fb81950752170c0b386ab19ad059e0e781f302ce06c40cf81f703e2067446d820f144e121c155870d03ea257c0ca81e71bfa28ac2ab83430db6210c40385050a162884514866d1436050c18485ac839f059c0f981f106e106c610781f10362059c0e78a7f03a317b456f41cf83a207c40d8816703e6074c1a481cf06e316040a141d183e206c42e683b30e1a07421a4c1f1036207cc50e816712ce17241d7850509fe2b6456d8143041e2b841b886a70d52367c348866915922b345408349026a0c241b987d086e307c40fb88ed03e628742e685c3010e024c21c8ad483a707c40fb88ed0b9a0ecc24381d0839f059c0f881f3036228742ac81e7100e1d1442187eb039d074632a8ade839f059c0f881f3036228742ac8967032a07c40f98a1d0752170c36e8ae30d5619a456c8137098106c60b3896703ee07c40f381f30752170c0fa819b0b0623840a18707041e29f42438ce1095e1aac6ab860d036229fc334866b14f229540ab85530a0a04e43a28de10fd614b425f41b183e6059c0cd820f0bda29f20b3c38b0b9a0ecc0b38924835f163c60d416783ea0e2c4f88ab319ee142c1888aeb03e629ec0fb894303e22b741d781e707660aac243816702be0d1c1a581ad036231c45ee87ef008a01248af8b5a82cf07d44f881f7128607c456e81cf06ea0dc43d18c21193a01140248db916b5057e0af848705560edc1cc81af0eaa060a0afc2ab03a607441cc81670eaa057a559caeb071607d44f881f303ee250c0f88add032a17245838ab3061a0c245ad8c71041e33d40a184870b1e315c0fa89f103e629ec0f88add03ce19b43358ceb161e157c2828d4895d707c40f9870702852ace1c58df5160e2acc0fa89f103e629ec0fb894303e22b740ca85c9075e079c1cc91850eaa46f45828b5b00921e646758aeb0d512c161c58df5160e2acc0ca8b049beb07c456e81f306f2050a583c1f3071629ec0f88add0752170c1a3834f18e2382c5874b0583ea27c40f98a7b03e22b742e481e7073246143aa91bd18ae2bac6758505026e060a575c669161e159436d4ab383ee250c155820f19e90e2e0ca81f703e2079c0f984691bea06641a088f30716167c2d585a30a0a142c57e8b050b42050c5758ab31c02091a559c5c903e20c341848ab31596) (ReplayFast.packedGroup 6 0x7f268bc5ff04ce345a6a1c6051a85050630281409a8700541338d429b3f179400c8ab894fb0e842e183a9067229f2070c5e5002203825aac07716a9365e660820081c304a40704a7b8efe082a1efc3df14f646826c9c75710a5364606c8ac48e4f14843934d8f84c620aa6b8c0731eb1213e664884e943b0a343058a1c9acb18348ac4a7b8db6116c53d8db084270b1c13d83270425343e132912299ff33fc6874d5784ca08026a4c60f04a1350633a85578aae19ca697c6750ce61b8c268484f9a66213c11681d5043607fc15683811b9a0ee2691c4911b513486307918a9a1f182c6204d038aea10e2680cc4119ff09946f14cfd85ae080267cc28b143933de33b8671063e2bc2212c60d084909160128d9681c309141c580e1189e166c5854cf58daa33d2343c6870ce933d6164867681c3313c12280e107151c9e20d858282db00440b644658f7e1d4a122c2f909e633d4552416d88ca0a4c122816d0e4d33d610d86c302ed33c60158d9699d709f40664b8f972e2e3c21a4ce18e420ec25adcb5b058d337e29687e70f9e1fd426b91a10876434229dc0711e95115e3718546884b115c2a0853b08492e3e1938b8e88af106422b841689cf139c1f783e0998f1b6c6634cd788b61b6c6a74ccf8832333c20a4b098efe1e54584820c95172a2c1064ccf880e32fc68686d8998f36c422d8cbf14f61b6257fc2230411100e03c84028da7151c3694acf80f2110457f8ace998b0c64354483b888220ea650c12d2059327e19b825099271efc3b44c71825a04a47f14c5582523f3a200c7cf0801312e6178f5e91cb10ec4724c4580de3e32617c0211f9930962bb81c49843070c1aa835f049d30767ba80211fc9306e7be80211fd9302603186f700d12f760378722973f0a341c54b7fa3c2082a5adc1a70eba1e52587c27b04112c2654582c6960f00b40178fa0960b087418a821895ff00b457f423384660b3c0fd4b03a206128a57fc07500190f3e3e087e7079d2bf6145838a847b086410e831504792be63cb883695eb14b403c8a7695df0a3410e4aeb8a1a1342058c0b1016a15dc8c74ae589ae1b62568c3e509ae1a02228c4ef07c1109603f84250b9e114420a445788ae109241ec0b1107a02da565c31f0d512b262158ad1170506a60d481a494c316fc2384a5583d2298250dd0ed094505160a280b68b5b0124496442986f60ee2212c4250851067e52a819f14360674565419f833e16b252aca5518e2066c5644ae386ae35d2570c4191952328256fc37d04392b762d985b509a92b6e2df85c509a92b562598ad5096d2b6621f877895af07d40f9814e95ab159c26a4ad18b26310c680848f08e12b3608f82c4880714b42014ac3851a086255dcab3099d0f3e85a8c2f079d2ace2b3856f082d2a9e28b856c89cb1394259487f879e30bc253470f8a8621fc3878418954b13cc551c04107c12a2e193827b04a12a0616382e30d3929fe197852f236110a621485ce94fb152407c4a7b9a1a106253bc7e3094929863838c088fcb1c1c3f245258a4a092a0cac5050329057e0f6815e836307bc0d84a4980ee371a517c1e918390ed62b183b48fa716043e945618ade1582515c4791b4d170611685c0945307bc6e14a2580f23482510c37d1a812876678914c8f0b14243c2430b8e160c2a50bc3151b8927c6094910492cf181c6224945861231524a1c289199d044e6cd8112924b33fc8a6466d8c0a19b21a1c66b06850b2e19182ca847300ec6f3423784720eb411b48f384ce2512476c0831bd123a60968ae491c301fc6b8429799fa0a5a44dc60f1a0521fe3068c928fe3020466347d1810233123e6c65d22691ed632e8c9e8f470a346874733805e082236ec5650db91c662b287b48b0718442c1438b807e0e2a36fc0811b25059602081648db7020c6f646d98bd234ba340c5e90d011b461928a2e8427184410946c38a3a2be2359c5790e311a461de91448cdf148426b84b68ccf099c10046658436087411582291ac917ce24781148b07021420b456189a2171421c455786c2153e2b884ae8a9b0eec8ab4525849a020429245298a9e16cc2a64525802a003c0c483d3189605ca234c80f0ef50e2e2f382f904390d0e1ae831f065711cc2de86a88597145c35442a186ae1b0c23941d383da0c248c241b3857a2e720d6c27703f9065609b8167830e13043f5874e82bf142c1888732828719746ed40f99bee059c0fb81f103ce07cc0fa8e9703a606541c5870b05960a8456e89f11286142c0a1858f02be0d2c1a381b3035a0d3c5ee8c7119f219bc30d8ceb19be03e46e1415f832a07c41508add03e637dc0a1837903a60e2c0fa89f1062207dc4a182cb0e16079c0af8bdd054e02443a1415f832a0a840f38df703e22b740fb8943059607d44f881d307161c2c18881f302ce050c1bc850b02be33d42c786170c321b6c66f85650dbe12045bf42a18596074c0ca838b0e1637dc0fb81f103ce07cc2e683b308d206641a0831111e6050c1b685ed11360cac36d8d230f9a1b7441c88450ca6211c123862705421c04561858b0c7a2bd2195cdf7032a079c0b381d307160b2c1a08469062207dc0f8819911e607cc0a1836d0bda226c38586150c2e2bbc50b8093054e1d0a165c1d3032a0e2c0b38df703e629ec165833f0686292455386170bda226a165c2cb03e2))) (q (q (ReplayFast.packedGroup 6 0x7160698383187e079418a803302d616dc6d08dbb0035043e02a85a7072a0e3c0f681eb03ce07bc45b88bd06aa30fc2148319062a230446a88bb04ae1e2442087c90bf2235c46985790c2a37940e440c983da07ac0f782b10506215445b81e513e216cc8c840a980aa07b40f781e9117209e47428605038a02a40f6805503d607a44af835503ce30fc2148319062a25fc4c78979019225ec13381ed03d2263c0f5895f0bf2263430b8b510cf238c2064c1ed03d607a44af83550b4e0e541c782570f1221043e48e83132102a60f6805503d607a44af835503de22e42d785a7072a0e4c1c781e705c601140438109021e02ac0548b97187e10a44c1897b04f60c545fc825912f21e2c3c387d5078e36cc20f8227005601dc106913b019109e60f7805503d207b445c81e703d6257c1ad8981132609e43028435049e056c1338319062a263c4bc83810ae6185c2fc898c8ae707a40f689910d6a38d21c0c1ed03d607a44af835f07021bc4366438183da07ac0f4895f06be3a0a13cc1ed03d201544c981e703d6257c0f788b906b626042b9824f02b60d7c1c082788ae707a40f681eb12be183c35989910d6a3b6215bc2510492181415b835f04f20ee41c0c3131a790d6e0f681eb03d2257c1cf838106f625f41288d491302264c302860b0d66264435a8ee30c5e18ac4c28941131901560c4805484bf14b40d141c5856e0ac4126415b84a2093c158835f077101560b0831703d607a402a803302b6097c02d81c510de287c50a80f7003601f41ad84c7893639ba1adc5fb144d07162b981c500fa043c054801b187e1764127425f83d607bc0f4885711b6006c2b9807d0389015674a81eb03de07a4612825f06b6236c4378055098e056c00d44c783d607a40f788db074e01f404084c7022a0d641ae849b0c4a3a121adc25f06b60d8c33b86790cae147c5ae425f9432097c0e184c783d607bc0f488db00b607fc70e425f82b607ac0f781e900fa097c46d886f098d097e18b8c2504be30fc2eb425f84be043c6f245d780fa28640ad83171a8e175c2ed865704a203141c082fa9a8f35d433b4a1983ce056c18b81eb03de07a416e8eb31d6a0ee421483811d6e070c46d886f1432016c07b81fd1a8e36f471e827d1d193ade03e826504913ad612e823103f93ace1798e6d07713096019815b03d607bc0f48c2500fa006c43780ab10ad309607a81eb03d210cc3028c25092a10c42bb857510de03dc38b8e6f0c3d30960f581ef03d2309446d4a7b80562f7453d4deb870637aa5eec02b17b9247e2f4884e898f015400d44b5898e12d2214c313085122d609287229037206c85d90c3005e137c17488b5123d204631b86f910213ac614a8d8c9d5f00cc0c48dc896ff08040fe82c9043e2dfa148c14f02a615cc0e4416d810205b400d428585220a12754cea91d5b3ab4296852f211d3ab684c853121093aa680790050a56400a68ec60b0bc634743214ea59d4a3fd47f9852b1fe13a968b885310a5e40ea672c1b919ca166c585914c9d4700fc0b94ea1810a18446b34e99857a07f26a6c6051a9920ce04286110499204635f8833102114a674c8528901b1f1c40686369d3f356c6944e998a9215a46944279856e02a413c4e938caa1912736c2291cd939c619e8e709d1700ec10b4e838af2072273ec6b30af22e5c0e44e798aee0722738c307075505260a4918e9cdf0afc08a4e6d84ba07f225ac65b096939ae1c082b3077139a628d856c95c3174c2e88417096a12dc2b7850d15c1399e30386c897030fa45c04e658ace14342c885ce9cc720bc33a4e618ace132c2a44e5f87060bea72dc51f064a1a9a72cc06f0e4123c639e88f09caf0b6c0ff42138efe1e54109820c9bdb1f043f3887e8fcb161c3f24943806a250a41dc077107506562af81948e7701dc39d4a2f8e0e28ba680c07d1a012bbe3018dec909f00d4427470f8c1a1c3a2e0c3ad0b81139e2f284e6954b178c57747f18bca2a9214bc29700761fc207ac3bd01e9394e1dd90d49ca30a342f182189acb0ef46b24d639ac6190a142c285077136ae15e8daa9c9f1964300854c99f3010c3f8808119f139361dd91b89c9300f48dc4e458dc21b22721c2672245310603e8c4099ff01f467f477787761dda71dc081049d0f7e041845b007a0f7a71cc3bd23fd335e01e8cd6998f020c6634e3786ba0b82719c6e11c71051600a81449a03183c6804e2f84ce38ae370861e9bbb0b4469e422f85de08ba664c6591bb9250e6998cc9045a075412e89429437137c50d84a30fbe1f9c85d87971c4e2b12714d16f030d389e16482c103fe087c87b4a1b89be286c8794e238c0a184481e4e1b83fe0804115826e9287250c1dc43718c120dc2709c60306e9202e26f880a9c23195c3484e0f89721af2706c657227933d625c86570d7b1e4c41982c519ea1af21bac65706e92b26564820e9c170dec19c4e07865e1eea702c267183937a63028de89c0714b48684145841e10ac13b814517f1380615d81169bfb2be435f4dc38ce634f46e14df592b643ca6f6c26d086a083c21586c70c4537ae18a82fa9bd309b42158620814f1f7c0534de780322e526f1c02b00ea1c8639090ea9bbb1b8433b4dd39b1e45441dc4dc785d243aa6e2c32f0a5e202a6e1c5170d4d36e687690f29b531de4409880a87af009c1eb4da784ce) (ReplayFast.packedGroup 6 0xf343fe87bd0f26052c278817716ce252c68489fb15122ba417182a9011e04cc0db8199058d052e0f3803f015605942e685c907e203942fc80f9011604b41d781f103e60e840fa82fb029605da0f3c5cd0b9202ac0b283f101ca17e407c808b025a07c40f981f502ea135c0a5c4a902a2360c6ef8029023e1ffa06fc0ab025a066c1d083a901f2150c19c85cd0b9205941f883af03e20ecc0fa85f90296079c007803f01be094413d8299042a05dc6eb82fa842b02ac0b285f909ae13c41e687c1221208fa06fc609081a037a0f3c0ab025a066c0b285f901f217342e483f1077e0ebc0f883a103ea05d40b984f1095a0bec00d840f0822177410a8624833700e407a40f9815605942e485cd07e203941d480f9074202ac0968339128e13c40f384d70c1e19841938165077e16ec2e685f90296066c04283d90b0610ec23883c90f7a1e4c1ff84f5049a18fc87844f58b9a170c6ad85771d3a43cc71f43ff8cc20efc2f190f0833702ac1d083a901f20ce433083bf025a251c27881e7033643c211fce9d124638fa0f3c0ab025a0ebc0fb81f1074207d401c87d112b9066e05581650bf217342e483f1025a0e841d480f90672251c26b83270b760ebc1d9846b02960f343de8793033608ec315823f03fa387a0cdc0ab025a07c40fa8ea3042a0b8c1ff82c7024636ba0a5c029005a35da079c71b0195029672a85c9075e07cc1d483b303ea1aa40728d8904760fa41118a31133a2db428583110d4220a43aa80a5030603cc59c40e583ee07d42f940ab81563a5a06fc5cd0766194c1d7823b0742052a055c6b301ca0f042e485bb03e207d427a80ab0d9a037a055c6b301ca0f042e485bb075e17341d983a107e202ac009803f007200cc2fc823b12ce194c238814b85320ffc6db8dcf1aee088c5b58b270c5a2d8a055c1f103ea1acc27a817302ea1a4c6b281f103ea1acc27a817302ea1a4c17c85cd0b9203941e083f10cb216ec0f985c30a8e183c69086c9002e1b840a585f9015621d4452819b1c11052e2dd85c30a8e03e419381f503e205d426b817305c603940f3814b0bae46c227ac5c902520394008811b0cb20f042dd83af03ee07c42e681f507e201942fc857309ea1a9c0bb8d2f05c60b24161878f218639fc6c18e9d09be20222b9c3c1002207dc0fa85cd0b920fc403285f90b8604a426883af03e60ecc2b985e70476377c6c18e3f044628c44ce813716c915ce00c8d2081cb3a5c07286b31cea15cc2f28de71d0d15ce73a8e7f01ca15cc74b83af03e20e840fa86b505f605dc26b86b5075e1acc32c85c90b86134474e8df71c7e1b6c16486a70ce91b6e1748ac50f1e1e5485d9101100a1fd47478e7b21d61b6c6df46b580321ad2072c0e51ce91b362e485bb075e07c41d081f509ea0bec01f817481cb3a5c1dd80e50d6b17a469086b28ae739fc0948e7500821ad425c8573024e07c40fa817302ea0b8c26b91e28d6f256c16246b583e607d40a846b38b7629f20f3c03303e207d40f3817505c60be426b84f31c963a9c0a5c1f703ea018c032821f07ca052a2fcc5f91ce919e62f180988c5717242e683f90bf218961ff8af68bfb1cd438a45f987d2360a2f9c03300c9175e7238e4b0a5a37c22bbce5d075e07cc1d481f50236049c08f8e7f1bbe2b5c0a884cb05bd15ce1648ad6898f1974733444f809e23321ffc1f703e20ffa1c0c3bd07010ffe55e83ff1236031c47743ff83ee07c43ce43d5a202434c008811b1032129a1e8c0411a610e562bc81ca87270c8c1c7c2b504750e060188b0c86b7145c417435588da35b425a84ae856f144c28c84b285633e947d3843f1f450ab632981d10ca909e628685710b9d09ae1c1817884b30d74239420d807205e20f3c03302e507162448431086615d430f41c387fe15543a287a90a6905ae1e1844e82b701fc00d410f8522070a086c4930861032632d8676815721f400d40a9815639e202ac1ed03de07a402a80a9001e0054042807d0102032408688b9021e123c2f98b59074e07242d9846b07a205d2087c1e903da07bc45c84c7001e26140878b590b7e12540e4835f06c618946e58ebb088a11047688ac71d55043e0f481ed03de22e4263805f0dee37241d386f10392262c2bb8579130618940e2410d819202a4040807d010a0054007805503da07bc1c181e50b6616dc2ca859b16a607245a883a706c6045446b86cd00ca234446588c50d6e1ab476283ff11910326054808100fa021402a81ed03d607bc0f4895f116e0e0c0f284c712ee16cc2db85950b3625cc08a897112da18a415886451d7e0ffc218896a815302a40f581ed00aa0964054816b021e02a41c1805503ce03240ad83550386072414885b3085204340f240c98152043c064838300aa07b408480ab03ca08342ca859b077a219c4368869038b0ffc75d415b87060adc15880d30dee00cc00d80690bb20c540ad410f80aa02a401981ed03de21541ea40c980aa02a41c180c9086a1814128824f04d60ab40f383b9062a0c6408781c50066018a0e2c0d30e2e16fc75781ca821f0ab40f681eb03de22dc06986f7021d032630280a900aa079c064826b04da098421481c518422d440b58152838b02a402a81ed03d60962087c1eb03da25d44b085fd12d1032630280a9070601540f681eb049a032408781c504b32184106c03307a9)) (q (ReplayFast.packedGroup 6 0x35e28a851d116502861b0835d087a03fc5dc835717660dac1b18a3d03321c2c0f5888b06760e9c2a885a30abe158c2ac8bbb176e2efc2c98407081e146428a89ab176a0c440ec877123d61cbc1d58185008a012c02789091626046408b80a101ae034400d8ba309560a8c2a28bc10d8a1b040d985dc887b0d841ae8363147a16dc2e2843d0ac615645db8bbf095a124c5da85f7178110f623a836106ae0d745d98363147a066438581eb061e23148f5873f0a0e2ed4248876f176d0c3e38581eb1776140c2d881d7118903fe1b0835706ba2ecc1b58363147a066438581eb06760e9c23d8bbd087a0c3c3b0912b108e47ac3c081db017603044848117008a14345dd850301fe1d144d5847900ba2ed2286c36106ae0d745d9836b06c628f40cc8693177e2f14270c6b90e02111429a443d86ba0d8423d8bbd06c628f42af84e10a1a2eea187c35d06c20d5c5d9836b06c628f40cc870b03d60cec0dd843d1776140c462830f0b12242221ec35d06c211ec5de835717660dac1b18a3d03320cec2b8850d04f213b421e44e38c2a194223dc36106ae0d745d9836b06c628f40cc870b03d60e9c27e81d923d6138c39f847b08ee2342271c35d06c20d8c51e8357176606641b581d90ee21ecc27e855f1776138428a8bb50786235c27144e186c20d741b18a3d0ab22efc2a8840f06c20d5c1ae8bb306d60d8c51e81990b222ef45e2867d09c244c4428877503b113861b0835d074e189c314865317810786207857b03c22ad40cc836b03b21dc43ba87b310a223545dc887d093e13b45de84fd09c2235e33e8bc491ab15ec2c98597178a2efc5de86b90cfa1bfa43ec40f0af607643ba8851087a15645df8693177a2f1433e91310c4e18a43288bc0887b375409784d083c31c2c2bd81eb03c216542cd859911a62efc5e28bb9177a15641b686b909fa19f47c990190dfe313c4289011087a201a31ac6690c691dbe1b0835706ba2ecc1b581d90ede44ac0eb91eb0b8a11d42df8363147a07ac19d85631baa06f409780931212126c24c848f17822ed45dc870d14561cfc5de85070a122f0c4d5866910fa13c426948d38332067455a8bbf116f16540f2430f86761dbc89581bd010e075c8f5836106ba04ec25c88b3025e0e941d3830f032601745da850111a616c43868bc1093622dc2ba86150871234e1b0835d074e11fc24188d1976e232e5e0861515810c3e2e2851f0a3a144c08c8bc3176a2ef402d870b162628ac1878bb90756357414f8ba2918b2ecc1b5819903b122e623f8745225606f40438093022a242245bc8b302762edc3b791eb225606f4043811900ba2ed423f85011bf21cfa459c8b3135604dc5dd48b3827604d44db48a5914a22cc5478553152122ce2aa855b153522962af85630ab234aa2c4c1e908fa03042c68588913b28a43d7844c815b1254056487d8a3e0c9431a48758d061bfa0b5c58502d5142e0f6850b100d1e762548548890f121c3ce480d86122032437c7af07d51c4e09c848506121c4a436c6a9046e08ec15a912290d30d441be83b890cf04948d7486180e23112124c3a70736093c124860b05312156223827d01e520be1118fc886830d041a58347176520a65c3855b16e920662508e8122f509ae13581e4901b04e40c34809824e0b123ffc6270e011f4602681068f9315fc23b81c28f7b067407e479d855604123c3c3a7075a0b821afc5931509043e2f486d91ae6164c20740a3802a06240a780a306be043a228c04108a11d1e222880d08091cae31580f48e3704a40c481748e2f15e41b1918e8e1f0efc3308dda86370e9418d82908db7049c03b844104851b366ca8732850b22742ee408b81160a1213cc08b04f11ad60458e6a8d67022c57046a181163a82349c08b1cc910a604584288ccb022c70d463f8116374a316c08b143918ae0458d428c4b022c62046098116333a212c08b084917f6045870e8bf3022c332426f811609ba2f9c08b1acd09c604582708baf022c47945cf81162ac22e6c08b1a1917260458ce68b87022c66945bb811628822bbc08b1a9d15ce045892480b3022c02c44f581162532256c08b0e8d1046045872a881f022c2e743b981160ee2206c70706e60892056c0ad1b350f3603b8441079300b45548c30862f05d418b81928767087c02843af8cbe44f21d4c345048d0e8621f87b6847f135c3fe4215810636620fbc5ff228d07d602180f483e723c42f841f1851a35120f3c02d0e4506de09a89f882cb0eec55c414b8bca0502099c0711165014e2fe805281f300e48dc40e58e0e0eda06fc04101e902ae2228e02814b047486e408b81163972047ca3d12c604e4522408b8156059473a80ab02ca04b42e485bb03e207cc2e681f501f20fc407285f901be079c01f803908d6022c08f808f014a05442548176814b17342e480ab02ca0fc407285f901be079c01f80390b7611ac045811f011e0ebc1d082fb0cf6316426580a4811f0ebc1d9823b07520e846ec8d791bc236b4111844116c5022e2e685c9015605941f880e503ce00fc01180f9011604b40f881f5011e135c0bb82e302961c8c3bf813282970ebc1d9823b02961e3c16182c915ae07fc4ab414ba17604ce71f83d71b05023e2e685c9015605941f880e501be16ec0f3803908d600fc1d783b30476008c2fc80f9011607dc0f881f303ea) (ReplayFast.packedGroup 6 0x46448440fb811a0d841ae805f176a0d8c51e835717660cec1d385750ae215ac5db8bbb177e14040af40d786c20d745e2836106ba0e9c06b8117176d035e04480ff081e035c1b0835d01f62f0c1b18a3d0386163c2c38ab5177a09e428988b302ae05bc5d8867f1fd5070e1b0835d00be2ed423f808906ae2ecc1b680fb1786141c0468363147a07ac39f88470386189c897867d0cfe2ef45d88279061e05bc55a41c3874e194a0afc47f03d6067435c87c90b0222e45dc85b101761dac0eb81db037a2ad404980d5121103fe1b0835706ba2ecc1b6805f176a03ec5e18507011a0d8c51e81eb074e15d4377856b176e19445df847f0c4e1ae407ec5811161035e1b0835d00be2ed407d8bc30a0e02241b18a3d03d60d5c5d9867b01fa103c2ba85710ad6035a07ec67b06c20d5c1ae8bb306da017c5da80fb1786141c0468363147a07ac1d386530caa189c30a8bb708fe465c2c384eb177903ee046836106ba017c5da8363147a07ac44583a5074e194c32a86ed0c2a2f1435486d10b8e2edc27b85170a2226ac45983490d1611fc5de8bb10b0e0c0c18240d7976e2eec5df847f0fa502361ae836101f502261b0835d00be2ed41b18a3d06ae2ecc19d83a701122edc06b808d01f71c1c5e240d78b6a0d841ae83a50a02141c5dd8bc3017b19a4354408d88fe11ec2bd81eb117216c405d81d703b62ad42ca859b177e2f145dc86b9038502261ae836106ae2ecc1b18a3d08f615ec02f8bb503d60cec1d380891212023455a836b017a214c06b80fb0b6211e42418bb91782164c30a8bc5177e194435c87fe81f70d741b083a70e1a057a06bc5b50af60d841ab835d17660e94280850709f62eec5e18bbd0c6a164433d8bbf178a1ae437f40bd86760e9c3b581d7037a076c04380bb0229023623d81eb0b2a166c2cc8bbf178a2ee45de86b90e0e0db451587a5066502261ae836106ae2ecc1b18a3d08f615ec02f8bb503d60e9419d8485011202344d58509017a2ad42cd8599178a2ee45de8707078621bc3ac40bd8af60dac5e287070745023619d836306c20d7451e83571766017c5da83a5011212142bd81eb074e02f455a88c5011a07843b940bd8af616542cc8161177e2f145de8bb10d721c1c1b684fb100621d2046c4850af607ac06088c5177247ac2cb8bc5177a1c1c27d873e81132ecc51e847b0b6a15ec022804b1356064c09780fb0375017e1b1836106ba28f41ab8bb3074a0cec151805f1212035c207847b01fa06ec0de812f010e024c5db8089008a064c4598add0dda10e2044c35d06c22f1419d835d06c20d5c5d98363147a07ac151805f1212035c207847b01fa06ec0de808901262edc046857b0e0e02f42ca85930b9a2ad45dc8bbd11c603fc23e91eb17861cfc27c84ff1776067e4d586690da102f619d835d06c20d5c5d98363147a0a8c02f890901ae103c23d80fd037606f40448093176e0234043857b177e1ae405e853507fa1cc437686e9202d02f61b0835706ba2ecc1b683a70ff61e9c3a48851090e1c045e0862709c502360108087081e15ec0ec8ab50b2a166c2cc8bbf178a2ee45de836d0d7202f40cf87fb0f4e1e94428833110ea02320ecc40f0af60dac0608bb90822164c5de8bc5177e1ae40cf87fb03ae07620cfc5330a6a12841fe86ad177503f65d98a3d081e11ec2bd80fb8ec2211c8f5878101f603f42038ab481fb15ec2ca859b177e2f145dc836d09c103ee3b0878123d6211c3b58bb3147a11ec2bd81eb033e2ef40ed8ab50b2a166c5df8bc517721c1c1b686b90dfe11f429984db0b61035e1ae836100be24241b18a3d06ae2ecc19d83a7073613dc28d851d01ae2f0c4d5831101fa02ec07d8751030e024c3a98bb703c31cb4243815f9782045e30a865481fb234c62681ba81f70d741b0851d1356146c5e1850f177a0d8c51e80d7067603f407d830b0b0e2f1207ec51d1356146c5e1831101ae13dc6e8405f86c60d841ae8a3d06ae2ecc445833b074e0e6c15489ab022e13dc28d850f01ae2f0c5de831100be011408c8087037e1d94069c72f0811017e188870b01fa1d440cc808711a62ad408c80d300be2e8c5898369053e057a08bc35d06c2222c15489ab05460d8c51e835706760e9c20781170dee046405d804500be2c4c18684ab025e078445944ab976628f423d80fd037613fc3b08bbd23d6067a23dc199033a2ad42ca8bbe83c30a8c26a835d06ae0a8c1b18361147a2ecc19d83a707361b94376866903c22f0a08bc2a3081e0d741b0888b055226ac0438117008a017c0848b13061a0d841ae833b06c628f41ab8bb30736234c0de87610eca47ac397847b156a16645de84ff030911ee2bd836106ae0d745d9840786d6076208bc3a7080e045a0cfc57b176616642c88ab5033e076e1b581da880f01ec1b0836322aa02da154c3a5074e147402e81190326045c01c812921890a8e1b1836106ba28f41ab8bb3074a0cec1d385bd0aea15c42b58bb7177e06740d987650ece1cbc39682a30552017420342a9947a2eec4d582a90232045c03d80b68553011402f879916250a8e51e8bb705462ecc5df819d0172242404984810552055c7a742a98552101e0c9812902a90aa60228061020e0aa458942a3825e22cc0c986c3008a01745898909012612041548106836706f40dd8093025e22cc484805d0325))))) (q (q (q (ReplayFast.packedGroup 6 0x1b1c6b6437986f21bfa047c8b3011d11f632c86011c890e4e16d91231cae0e4c33a41bd854e06f223dc071223510b613b842d1c65023e33a8c53011d11d62e9867482cf14140b343f98cba17742f283f884bf07ac0f4825e88b315bc207444b8a4220ea21ec295104510a617c87cc884b34940584413892a18821fbc5ff170610ac13b88e108c20fdc31044118fe21b0c1e8440988123c3c00e8f548813008400f8ef4880f01dc68543eb8b2a2c2a052c071005e02921f1c1cd09ae05f21d1c08318590e6e25991a11ae6164c2b38273081d0e5e152834507310e462e285bd0861060e1818182871b181461d436b80fe10921b4c35108510cce2c98489081d0cc615783ad073e183c2e441b38bbe06ca188cb971bd218f45c1430f898a1392185c5e108b215da182c31305f60e6c16f42cb8bb20b2a176c60504ce369c165c24f049a080469f82af10d10aae17483d68553048c09390048547183432c854c83c30104551871b02ea06341fd41db810a17f20a8cb5302a107660928071003a1c720e7c3571d05070e1a88e0a837b0e3404881ce83770af41568c568367181c321419f86020814176419d8e0e0cf435c8a38833304a4864418180960c0c284818482bf164c237415986720df4126411785d222b2080c37b0b8503fe1ab83b881f71214284804b061204d43f74093812604d477740d786460ee205ec35301730cdc1dc40a18cb6132c379408d8b1611e44034089857a34e202fc50122f1016e1b0835d06c60e9451e805f0b8a02240468909093612645e08bb5014204bc459819300b617ec58940a186c20d7402f808d121202245dd849509362f04386848f07360cec1d2835717660d8c51e80fb0abe16dc23a85bf03d602842d887590ed61ec40dd8413097a06644698bbf093e2ad406785470a921b1420a40a186c20d7402f808d1212123c05c408d8112017c1ae836106c60d5c5d983a506760e6c06b808d01422ed424580b881430e6c19d83a506c60d741b083571766017c04480d7011a28f45dd855f0142234c0dd87670f7e02f45dc8489176e024c38240bd86ba0d8408040a187360cec1d2836306ba0d841ab8bb300be022406b808d147a02ec05080b982022ee2050c489091a2edc5e0809317420f8a046ca3d01f62eec2af85b708ea16fc0f5888b0142055c05c8bc10e1a1f6439f85b1012644943b58bb70376104c248819911a62efc5da8ab5017605640b18ae7177a0ff404683c3089502e60778a3d1776157c23a8493176e02e40498d9d0fb1028651e80fb1776157c2e280bd032626ac050870d1af62f040258497176902862e2847503d61f642d880930ed62edc0dd849111a62ed405d80a1072102f651e8bbb0abe11d40f5804501fe2f0438687690b621cb43b58487017a06ea07fc0ef147a124c5db80b901263d5206bc0ef07360cec1d28bb3147a03ec5dd855f0b8a11d40f5812f1166064c0228117178212342498bb9176e02e407f80931b3a035c2d8411791660e942e2812f032601141cd833b176603ec5dd855f08ea07ac386811701262edc2488489176a2ee407f873f0ed247ac3e288c5156a058c5de83c307d503fe2c2858d01fe2ef208bc2ab0e1a2eec2af85b708ea16fc0f5888b01ae041c2d88741225606f40cc819d11a62ad45df816302b22ef4573858508a62ee207dcbbb0abe17142cf85010a06141427c8bb5178626ac5de84910916125c5db8bb917822f141b6862901f606cc0cc80ff82c62ad207dc761108e1684897408980be0d841ae80891782125c5da80fb0a0e14240cf8bc281f70d8c1b0835d147a017c0448bc109262edc2b1848d1772126c484847503d60cec07d812f07c61d9c3b5872d01fe16c4080c58b178903fe1b1836106ba28f402f80891782124c5db849b1212024c24b8bb508ea1c2c1cb8bc3020e19a4165804d162503ee1cd833b06ba0d841ab8bb306c628f402f847501122f0424d890909262edc0498563074a171424b8bb50142035c2468bb90b7e07ac56d84d10cd22f0c38585b1145615fc5de84a9177d035e3b58749037a040405ec0bb11a50286022804b032626aa044c35d06c22f141b0835706ba2ecc1b18a3d01122efc0ce855900be17142df83a506da1ae42c080a1178619a431a867b0dfe212c89587a9082614cc097849f09a502862c0836106ae0d745d986b906da0d8c51e85590e1a017c23a81eb087a2ad40508851100e142c27e89ab02c62ef2050c6ff0cfa19fc5de816f1761022602f85c50b7e0d8c1b0835d147a02845e180d70dca2f140448bb70ac602f45cd8bbc81af0d841ae80a11786017c06b80898922022206bc36106ba028402f85b70b7e0d8c51e8bb70ac61e741b0835d17862ef45e280bd89fa1c3402f847506c60d841ae8a3d03d60d5c5d9836d0cfa161c8cb85f70c522ed42458bb88143017c2e283a5017902362448bb880bf0d741b08363147a0e9402f855f177602345e18517017902361b0835d06c628f402f8559177e157c5dd8563176e16742a883a701422ad42ca840f0a2a232c044c5f71769017e1b0835d178a0d841ae80d71782022402f8bb501f6103c0468517022d023604480fb081e0d841ae805f176a035c5e08483011a0d8c51e833b074e03fc08bc5f7178503fe27b81eb0a22147c5de89ab1166161c3ac87d90e5e021c0c080450096) (q (ReplayFast.packedGroup 6 0x156c23f809509f204163b487bf0e090136183844f179a2f245e38bd112162e9427c855b08fe013438381ef06ee22745148769232e017c1e283c70e5a04c409e8227020e3964082444f860e0d142328707089e305c60a89190ab611fc28081ef076e40c437d903688cb24fc6568cb1090a013404a870516be041a227c70706ee113c49b89390a02156c23f881c889f0ddc38381ef06cf461412bd17f04ad06060c08cbb179632bc60c893b18c21c1c1a2809506ee07bc1838742830307ec0c08395182106060c083671222013478b840d8066019a1b3c34520360814624892106e61c1c18081ef009a10348c283c722fe089c12d8205012a30d20c0c30117ca3454682894918f20d143838373012a07bc3a140e580d6060407281bf1e2d0396072846506ce0c340f6844f121a246c496894f068a0dbc206879f033d11961b38937089f013c78b436780923c5a072c367137e27344f088c3135a279c4ef89eb06ee0c1c2ad847f03de0d1427c80e486cf0d9c45f8395840a406a1b3c30103de0a844e889c313f627fc4d889f506de13e438383450ab60d0624083b68543013478b418180d606041508995134e266c4cc89a5133e267445d83450e0e0dcc17f84f90ab611fc0f783b68543141417582a1162a2d2c59b8b490677025438942eb8a0a07b447c88fd120a23ec09c855b08fe1c1c8bc42a185420baa192c345076d0bae181850503da2c5c59c8b6116de0d142ad84810e0e34da150c04b1e2d060658e8b4d1716268c5b28901167e07b41818181068a1cbc20641bf837e113c4a441bf809a01244fc41839716081465d40fd8bbe193432982b305721a3c34686e10da21744126800f002a05e202dc0fd00b61974150405b81fa19ec1a182a10cae1a2434586d1064a185430b832b0ca6189c1a0833b074a0d5c1b186a909ee145c28d815706ce016c0c18fe9027604e44b741839d2a060c09d8fe8830706fc0c18a9312d629a409c8394837f2a3453382eb14e9060e2ad847f030625dc5398a83027212420c1c7070b0e465c1b6837314c9016e74a836306ae0cec02d81bf090e125c64289db18ca31f404b818308ca1c120dfcc8314be276463d855b012e04dc3829133037d0d9e0ab862706ce11cc64443678c4e11b45358a99153a29e4175c2ff06ce0dcc160884d0f3e0baa236c6270932131409a84bd08d913160f589f9141628044f6847f0e0e161c2b1836d232d12f63138135097a34b41ca8cae897b04d42b18097037e1d9439789448933282465c8ce9026a1242243ca6314b2295c38385870932121a24bc55f0e0e161c24c912f10962134895872f092e04dc0c181bf012e317a24bc9d313a2025c24b4183826e060a239c9d7190229746308c8b18f207b42b183730e0e161c239449185823f6a243c55b08e711fc8cb4341864a185c1a184730b7a315c1a0446d97962ffc1cac3671b26060a1b3c3730e050d060fd903286570e9c1d6832a864b19541d3846c854303f42ee8613227a19320cec0910f3503f607e86a70b8e16f433185dd0c26195432683a70c0e121a07ec3ad074a0bf4192831f06460c6432a86530c26185430b86270bba07ec3318e690ada16f427b85110a2e11cc15086b10cc21b041a080fd033a0e546398b4518fa32146488c651916323c19f8367054a11fc2aa857d09423a041db4395872a32b46588ccb197627ac661847f027220621cac49119da33ec67984a1205906760f689eb13b627cc1608e1881fb0e5407e819d097a13143418ee6898b07b44f289e9094238b225ec3450b0e1c1c25e82a50fca131464e8c971932277423f813922f51316383836d156e39c225ec707097a1c044288853048e0a7426284d389a615542ad8b8889a72ddc2a98b72898b1c1c403808d08fe2dc431e8b28897b0db41b98b46833b161c38384990e02214425e819d16862cec2aa847f100d12f60f685a70b5e12ac4e6419d854a161c24c870110a61c1c123833f139e013c0ce449986da0dcc62d419d8b0e1c04426872f030903f638380fd054a06746468c8313b231bc2c0855508fe07b41b6833f076d03f63838b4f16ea20a44d28b8d06e611fc0f680fc833b0d141528499193632f44f3836d0b0207b40ce44998e0e0dcc2488cef19ba27bc2c0855508fe07b41db44918582407a1cac707072a329463d8d1313f633545b381ed02720a948b443958e0e161c1ca8c5d18ce2ce44e88373067e0a940f68a38872b0e545ab8b4916ca12f45b44395868a0a9424c8395194612444fc4499994e27f4248c1ed0fc90e562c384a1208e38b43418c9506da06721a0c4d5072a2294248849911660d040f584c513722c7c6008bdb009e1ef2262c7070b0e131423f84d30eb226dc58e872f009e061a26acbd1178a301c6028bdf17fe0b04250906e872b0e5424ccbc717ca2ed45f38bd3097a2fa21cac707072a26e45fd8b1f17e230045de81ed009e156c23f858123e220321cac7070b0e131423f8395025e1264269c47f0e0e156c25589ad179e07b48bd44ab8b0e1c1c1b986831d36465a1cac395010e12aa262cbef17e62f245ea8bb7097b128434182c120f512ae2c3870708fe125c24ccbcb136e2ff41b9868303da15548cb449788fe3a54382855b1925124651f8a431482292c4528a4706e611fc74a87070b0e1a0c8cb448788e612bc33180988907) (ReplayFast.packedGroup 6 0x157c0ce40fb860e012409c894f123624343838377068a45aa047c08f118e24b407d890c811f055c047817b18f2274452b830d069602440b4417b9e1605ec543813912d105ee09d81b6811f055c4d88bb517d62e9c0478a410e0e0ddc1a381b080bf02540058e5b0302067c18083ad15e206d415c81fb057e01ac35385bd09ee0a8402f40d3825e1c5a02fc2b9057e030c15983a701a60c34027817b01f624d449889171266161c1bb805f025e04dc38b88dc80bf1c1c0c3805f0e9a24bc423810682f7244448489071226245409c880d0e0e161c1bb874d108e017c48781078c2a19342578627020d017e23f855b00bd05ae3838377044903ee186834501ca38a409781350e2e239a072c13922de2032069c2bf05660ae41d3829b119e230446688bd117e0c1c1a280d30c4e192c46c84af0b0e0ddc35880fc81a7193430a88d911921c1c2c3837708fe156c1db40c383de07b44638d8107d2088c71286811c29025618081b50016067c0c08e5b01ca034c1d682bf15e21a9c2de809503de07b445d4095857e0acc15c83a705360d0407d80c3083611fc0b582eb02f62d1458987070b0e0254082417b82f6064a175c8bb05d6161c482417b812a05ea0c9c55b08fe2c844ca87070b0e04e402f417b8ab611fc3898705134e1e0c38385870e8905ae58f89a516820cec48140c385360e9c15c82b3057e03ec1a080c3134a2dd45a089030c2a37fc38940c3857e0acc15c83ad074e0a6c1cf83410186185459d8b29133e2c6447e830902720d14242871316f21e14026808714661bc426940c38c9a12bc31386390bc2178c358832b02d62c8c59e8b45018623e20b5c6b102d60cac1a0817b16422c4447a837700961c046c9880c82d70cac4d089a7132e22ec061c47901860ddc0b587c30e0105ee1a2806b061205ec5c289050786012c79b417b86561ac407e82fb032503f63838a3881f70d044d18b2d167e2c745c38309068a03ec5b986150c9a12bc31386390d622e2c1958707149d03ee480804b090a2cfc1848b1d012a1fbc07d812f0e2e28d2069c00b1cb6067c0da830101ca0d040c086550ca62e7430a86170c4e18ec2f081fb02f616f42da851105fa034c5b98b8b13462cb459f8b7b163a2e1c23f870706ee161c14e830907860d14123804d10a61f6c269870108921ac41fe854a81a7396c0cf82fd0682060407e8b3b1652267c58c8b7916ea0c2409c829d068a1c1c1bb80d3044903f623f855b064a0dbc5c98b1f165e2d045be870706ee162c07e436f8ab611fc81483c316362e145958b3d068a0a74184804c865716142c38b84864b26844d283c320510bf60f689a1134a0f0c739417b9cb6067c1a081810d4e15b45ae83a505fa1bac207832508fe0cac0bd81e903da169c4bc899b134e166425589a486571c1c2d28b8b168a269c09c816707d239da0bdc47f0af60d04195855b00be04140978087039605ec09c813b12c10cae2bd819317162cb459f8b1d068a0a7419583b68683140428489a28657156c2698b4d0b221f9441443258af6064c5b98b3b1652267c5b88b1916962de428081ed08f20a741a287e50e0e0edc5ba859109a50c06005851b0e220eb432985e107e106d60058181057a195432986170bc604c2072c00b0302396c4ce8b3903da0c240728b610c2a2b046aa864d05360e9c15c8b270c4e18e458b8b6f16c60d1438383770756211c2ba84af0b16041e358870081cb002c72d899d033e2d9428281ed0302156c07286550ca62e7430b863b020d067e3348aa683030c7c33585c682630c8c1008234820f2c5c5b18b6f164e2ce44ce858b08ee1c1c1bb80fd853a0c2419240e585360eb415c82b3057e0af457886a70e222c9c58b8b6709ee147c59c88fb133a0c241a281ef09022dbc026c70706ee161c1db400b8cf61a342ef85e70bca1a3c329864d05360eb415c82b3057e0af430a80fd06860cac0fd86a30cd21bac1f8840f0af6039402681070326002c58b8b3916ca2dbc5a48b6711f60bfc1a2855b0e0e13e40f783408017064c083857b08fe002c58e8b87169a2e2c5968901167e13ec38381ef05fe0d141db87e509a618bc2c98b7a8017060400581308327064c592400b8e0e390473b8e9116422cd4482827d07d202546e08d85001636720c9c37306de2cd20c0c1e903de3a3447588f7120a18bc2cd88fe8263156c23f857b00be04bc2068192820f15ec5b08b7311fa2cec5948b7916962dd458c850103de121417f834506de1c1c1db87e509a618bc2c98b70809b15ec0fd83a70536060402681070262067c1ca8ba8833f0dcc383857b0ab606d44868be7174e07bc24084f9100e1e840cf41b58ab60c04280847f083e017c4038105076e04bc0da87a1010e072c0cf8a3a883f07bc71e8205120d04c61ca8bae820f15ec0838131072a30da098c13108fe406c7108e1d040a041404a89288263156c180894f18fa346c61981ef09020d1427c836f040a385c1db41078af61c1c1b981070262107c1ca891a883f156c180850108fe0f141ca8916878b0d1440e4131872a2472083c3730e0e0c042bd81070bea0e54613410783de156c2408095020a041c27c8c7b068a1d0a083c095090207bc3b488070e5a1efc1cb8103083e302c05d80c307fa06e463b41058ab61404082404d809a24ac6328bb118be318c62e81ef0e0e))) (q (q (ReplayFast.packedGroup 6 0x140423f855b145d041604780e5040240ca04bc40f012e1b8c37386a9075a195204bc00b01ca0ef402f840f0af20efc069808f0ad60eec1f88105002e02dc1df83bd11222254449888b10e6225c280847f012e3ab46ce91431ee6149c1da410581f6103c2bc856b001600641df808f01ca080406986d5064e05541df83bd205a40ac81b8fcd032e14ac09d887881f7002c00b85d901ca093a069c6690ae2133a02fc57500bd0156072808f0016004c2ea8323057a315c09886a700aa194c14a80d30439039615c86170ca9034e18c808f057a195402a861705ea04c204ac0c3110d024e009806910ee228443588a9112a221c42f804f0125023e005835d063e0d0c33581810d5216f428889530c2e023c0fe82de811f16d42de83bf0bb617641de82bd0ca60ee43e6837b0da5017e30a842e80b70af411a40558caa1bb41dc400b80b617440058181033e06d4180809500be19543298b9d0c2a185c313863b0bc2178c0fd808f00aa07b41868509009e034c07d80e5176e2f145dd8bb908fe156c0828169010e1d5c3cc8187026a28f2072c181033e03940278509061a07b408a81570e0e0ddc0838bef17ee11fc2c58167076e0d1c19e8a4515c62f620b3c5630e2e2912083c70703da041c3aa8399068e0cf40b38a4315c62f520b3c1390ab6059a0abcbff02723f3208ac50903da067c0c08e5b025e055c0c3874d0e9e1cbc3ab88470f061fac08a8bf5030a2ffa08ac37702d60cf408a816f17aa2f5c23f855b02d105be0b78bed0e0a021c0e7416f86c606da08ac363036e2fda07dc0d30302067c072804f022a406c78b80fb02de067c0c183190b8e1bb41dc837b049505be1a2870706ee095c0e94115809e142418681ed033e060472d81151902322c643847f0e0e0ddc2c5816f03260edc1a5871714b9064e2a8856314ba46444138c6d010e0cfc3a1416f825e055c0c383630e9a211c0d84115809e142418681ed033e060472d816f0e9a1d3c3978757108e1e0c3f58115025e055c1b1819306ee05ac19f819d18fe06de2c581b18e021ac473e419d88fe156c3828169010e073c6354193990a06162ad84c0822b06146428705012e04520c2c16b06960cfc08a870514b22b8c634416f809e142418681ed03021e640c3812f022a05bc38b8a5a82df14240c3812f03da060438b816e820b11e4082416f88f2296453181058e0e162c0824115810e209c52d8a6314b20ddc383855b08fe162c0b487590ed21e343d787bf089a1074220827e81a706040cf80e5009e142418681ed01a604546098c11181a303c383847f0ab6162c3ac81050e5e021c04b8187149a04d60978826822b013c284830d03da067c1a28f1701f630d46248c3908fe1c1c2c58115030e04bc09a8a5106c615e40e5808704b645fc8c2836d2322307a08ac707068a1d3c3aa872f22fe0e5c3ac825b06da158c0438c1f039e294207dce5b00d60d14083874f22fe045412d40d38a1207b406940e5809e14240f682a5053e034e5d68ba917562e8c5d7810708fe156c3ab816880ab396c02a82a5053e26a202ac19f0302396c02a89c9137a272c4e289a9138e1404183870708fe156c2c583c51c3a04141b9836d012e26fc4e08965063230fa02ac0c3033e060472d8055135626cc4db89bb136a0c1c23f85010ab61c1c1bb858b1c3a04141db8087068e0cf44b181cf135d01560cf81811cb601544eb89db13a62754383847f0b16034c70e810481a7045403540559cb60c1c1a2901b040a03940698a0b00aa2792072c205068a0c1c72d8a0313c20156383837700aa0d9a069c5011cb611fc2ad8e1d2052388406989eb140e0c641e18af1141d034e1bb8a55009a0edc2c58a0513c605bc4c2408f836a002c0c0805f0caa185c0fd8301033e185432985e30c762e7404a8e5b01860114069830701ca023c4e189b113f227fc4fb89f5068a156c2c58477030a385402a80fa830b0ddc3838e5b02d60edc1e384f7044e2d7407dc20513bd0396152829f174d023e0f68e5b0302067c02280d3060e023c6828be11a0e309c08383450e5e05aa047c1ed1cb606040cf804501a60c1c04781070e5e03946148d1117c60d140b540e5820e1d5c2ad850503da11dc07281691865039628281ed060e03ec0b480e517d505a6383858b0b61023e0358be5011e045604391c7022903ee0f6875701f6041c68a8be506ee0ea2083c505101903ee38385ab101a3452069cc7913a2302c63e8bb518ee31d428281ed061a0a7c1bb870708ee162c2ad85b1076e1d5c1a5833f030e295c633812f15c5030e78b82232035023e183834504b61e2c3c487d5011e34546888d0708ee156c210408f83da1c1c39283771856309c61485050ab611dc2c5880680bf025418081b50016067c0c08e5b0ba60a6c1d383ad05720acc15f8af10d4e171c0fd806b0b7a13dc061805f011e05a418380fb138626c44ff834502d6456c06982cc81f7041c07d81be820f06140728107121906161838d1518562f943838377072e1d540c24107901a1d34397884701ca2f9c5f58ba70b0e1c1c1bb8a29020e2f82072c307068a03920b4cc7913a2302c63d892d18fa2ed41bb85870e0e034c024830d0ba2061c0d8872f067e28a46338c750c2a19342178439090618e403f8418811f023c0df81690b5a27420b4c30701f626c446389690276) (ReplayFast.packedGroup 6 0x166141828f00b221a471d421980f201dc7a1410f8086043a105c0770e450816220800883e3049c0f7c4df1bd907b626b844a83d70b8c88a40ff86fa03fa027c495009d03b601c80ec83d309a403e824883a70d8430d8df282b70ef40ad41cf88be103a0e5c01f1e3906fe010871c837b0a241dc40b5816a17e20ddc159049d06de33986770a2e2d720dac03709e6313c0a481890b3609aa0d8c0db15a506be2cb8ccc833f0be43eb410f8ace09cc08740f3805603ca0cec4cd1cc5065e0158e588127182c04940a5804202920cac07719c5064e191886c830f00bc42a418580ee1d1a0b6c03d02d9060e3008e2e8303049457a417b80f2097a0b7c0170595043e021810e82d70ef41b8416980561cea0b3c1270585015e1de805682af00a4457415382560c3a0a8c5d70e550526019871a828f18146b041378502347207ec5e301f904d62f18eb0826300dc2734119824e286a08ac12316b5041e736863e820b0a041c6408f9b4a023a081c5d70c56006a080c03701e903f60088015154a0a340f8860b04322c14080825081f7009c57f40e58bc22a8a060c49b082502a601786cc81231224246861c811b1484866405d8246049c809405b8b2a1aba026c6cb06f60bea025c82f1e15004e66480130cb21b84338831f06b2180413083b9066e1b2a009ce3300960ef41df801308fa15a48a940138cb21b843388e330c02187c249804b00b6004c00c80171992124c30086e10cb205f4365804d06d1016e288847d009f15a42c8840e809b192c61e404b9c6611f42b4804b0c021b8430f849301ca103a025ce3319921b8430086590d960d4430f84930ce20c7c28f85110096005461e864b06d20ee41bf81768097196437086711c6611f466486010d96012c1a8849f0c02187c18f804d05ba07f415e80b8809b147c2da85690a8e10ac0a8404b8c021b8432c86cb0cb21b8433886010c3e38cc249804b0a3e396c156847d056615a42078541172e10c2025c04b009a013c1bf837b09ae05da027ccc906a2196437086710c02187c719831f0772192c159847d092618042b48c3d172e00540a8404d9c66332432c86e10ce2180430f8351063e0b74026864b017101362498e990ca5012e71986010dc2187c24986590ce2332418f804d00961b2c1a886a7037607f416e404b8c021b8432c8cc900960d44365404b809a11f45ca86590dc219c4288851b0a3e13dc71985690c02187c2498cc9063e1ac4365919100960ee45ce836910d2194c1bf8627009e35446a98bfb188e344c5048a991a6a32e457d834f053a159402d404f820a03f40278a9f15422a244b78a4714a62a545368a23069a0a7402dc47906062952027c1eb026e27ec5078a0d140a1c1c36b808d1085012e14d82bd05660afc025810500b634646018a0d1722256454f830d009e02441a581370ea1016e38486d7107e210442287b10e5a12fc02d896f148e28dc52981ed069a0c3412383771541016e09b89fb1372233c4d28091090a1f42025cd510096354c5fd8b87188e282454c8709069a0c341bb8aed0db9013623e804d0b46167c27b8cc905b204bc71986010dc2187c24986590ce20c7c3588569081e16542c8805b1aa22bec6a986d71072211c353867b06f1016e24984f70ad2103c2a085910b2a0ccc2d485a3063e196435885010a0a016c36b884110861cb40a38431010e1c6402e8149015226e44c48a05119e0304153810280bb2a242ee87ed0e21016e18f8d191806283438883f9029201740228a9f037a2562026c0fb19920b6c16c812f1c661804370861f09261964338831f0d6211f42b4840f0a3e144437985dd0d96151c2058c3d0856189c2f1864b0c761bc402d83b906ca0dfc02680fd020b157c2ae8a9e81fb041425f404d988e01346a88afb1aa62e1c5048bfb053e0d342c7830d01f904163f483f3108e210c36b8b01035e357a07dc47d0b6a16cc71986010dc2187c24980e58cb219c4664831f0a8210c435382ad05662e5a069c0411ae502de092852d16a902d617a82f1077102b632f84b680ff1844312405780fe06b40a2805711c1025e21a85bb172d025616d815481270a4c040824d015a039a047c0430bd20862033c029003a1c8a02fc2e90415015626f9112809b07a40f68986809707bc0f588e68093004c2ea804a8017002c2ea8013011e039407d835700920c8c15e81310772012e1bd8ade8093023c0058019009a0d6c28d851f077a017c0728013002e01a402482bf02321c5c05b4049809a147c28d800b002601a4047801906b6145c07d8357077a017c0728201002e02d441380930092012c009806904020152025c0130baa0c6435a82190186220442c886310e20c2402540558026175410d80c311022164441886310e20bfc025c04b0329013607d804d001603941ab80170bb20562024c01902a6004c03382011122221442d817b00922192026c0970af6002c1df80d300aa0eec1f880fb077a017c04780e50402004c2ec85d50d621b1c08286e11aaa195432686410432336414d83ad057e189c2cb86a700ce19ec08380950026019c2ea82190bb617640ab8115111a0a14442888f10b6229c4518345060e07bc24084f9009904562808135022a11fc242885c82af156c2a988aa826b030c44441158e0e1bf4517885110ae07bc403410791222254449889910f6)) (q (ReplayFast.packedGroup 6 0x4a406d429b80820a6a1afc59106bd0c2e092830a855b159c1564099877e026210cc073043105761df815c87071804715414b8776052a0d7c48b035d05ee092817a86fb015c1fb404d862601320f0c12903c104de020829d0bc22a8c561813700c20a921bcc32f0ff21eda1bbc07906e714c44aa43718bc245021b6c5e119bd0d0603c812506810dae027902b203e0db41b5902c86db40b41b6811b1fde40a4818836f8a5a0d2c3e5902f21fe0d3c252436da03e40b41b78fef2052206c26f836c86df00644b3903486db1f7c3fa40a79036029a1b5c11b1fde14b48198d9f206a40bc059c659069e02cc25283271b710d9e09590c686cb02046a4416d877605b21b1c03d1c99030e061830c86c314b47f740db81b61dda182c0791afa205c3e0802f087e0c1485c89550d3e11fc2be852309f6308c38687070c610d6e2b784d0869710fc7014341801a1f3c701430f89ae1b3a183c44523690bee21f831883db0e240f680a081530ec4054877f09ae434c25b8521080d0a062f0832484ff17941924261877e259a11bc0370cc223a42778189042614fc135421389de0522104c661061d07de79283071ed9074e0458c9f0771002e3e687b505c642c413d81b30c921234005846b0b26131a0d0c1cd1b690666092852d159d063e1dd82fa82ef0eec0fb413185d22a2c87940f380f201d429d404f809e32840ed804f2059035600e8b80812700ac00e80f107d2088c029404f809e3fba032c03900c9013e098804e80cb11840498214809f03cc02780d51ebe04a40328039005e407c04181250c1a01c46be8723079e084c26b82e302fa05e40ef818b205e058e44d83b90b9e0e3206ac06501aa013c1e080830c1a080c61083f5046e3d7c7e68f17018606ac1f48a3081ab40bc032860d203e013c1a780d500e23d7a06ac02f010604946be87230f821f9c1e78213094a135c17185210832105c21d845f04ae0f2c0c783e501aa05da027c065009e020c1de81991895013e032901f0c1a013c0b1903502463d7c78b80710681058e814806b8bca0f7a027c065010600e480f81230c1a40a41ef8db108b60e8c2e985210a82068414084d709d2013c85a826101ce1f7c3f081cd02c609ec0e990bb22ca01ac365821f064e082400381a683430fbc256406580ca04c6577902e80cb0194079c085077a312c065c9f1049101a61ad822480cb0d74032802f203e048c3068d7d116a1dfc04281a104260f3c17184d700d240d43e6903080d33e5401785f10e7a080c1d8844704fa087c1e480cb07ca03bc20680c280cb407c1a58f95205201d4128836b206209f4098804109d2056c0948957031e0fbc034806504fe087c077843b01e504c601581230406378c1a382e9206a04c4061434ba03e40a47af834b1896092401b812901e90d2e7ca82512062048c0cb82e9069640d21aec07100ea3d1212dc25b1de2007c7a8435ba202447426f887e869f12e400990328353049425c84a103510686092802f067e0494017834f09be0ba41128797058e44040d084a686b304ac0ed4357824604747c4430d8bbe0c321a7c4df079d0d3626f886683a7074c36387b8869717946b2434780ea33821a2c03709d2063c1524343804e00ac77e4341804e0cfe3918224867b04b40ed433b8066056a199c081052635120c2c27d0309070609681c0865701f488242f984fa18da046c389011a028211ec0731eb504de01f828d026e08f211cc23902e20a2c04082ef05e61722046c4d7011903861c582f9007e0384627829b0b362cc2192c66105e90c7e295895485bb0b746934319955625444aa40cf89e2033a18bc0430c162b0c1468dab0c850c3e29c84c8861b42ec8618607005e43dc39982e304f61f3447286488617049c0908fc2861302040cc430780fa1dda182cd7d08010c0e16488088603049c26f881b0fbe349a004c43f00110bfe37a84ef008211541f083d318a20fea17ec65b17310956277825485f701048cd42f5808213bc474812d07350bc6015820a85d719b40e1820085bf05cc6a5817885bb10ec572423384c6173a054c44704fa02a20a7c2e9115a1c8c164877f03fe087c02f40cf8bce197c17c869c813f0f4c0a4838305f60b3c051823280c700cc0a4818913e20f4c1c18063060a0bec067814f075a027c60442d98b2a0522166c02b0e41095632d812d00820e6c12a41b584ce2dfa06dc4f3189e06d406d814883630f4c0a4838303621b6417d82cb859e34f215fc53909690ae620b8ca91a050ad640991ae8567122422c42ad89522baa153c4ef025a12c2152c26b02e903ee01783e9221e03ea150c383116d02662f1809881d703ac2b3915302f90a7e34a8cc50d390a0e277812d00820a0a14ec4631afd0a6e279817c852b0d5c2a7428f865e0b120e7c453039d0a16096911885070c5c0be42698ba609a435383a5063e35a2134c5d308ea09a43384281807a0f7213fc03707b909a61ae84ae81bb12dc258865b15b9035606a80dd00c909861d1804f11d906a60d481548133196c04c425f9b6215a41d141c18cc2103c27a84ed096d043e2f484b3021e12da0acc1c102b1096e010801d1e15095e2138423081d0946020830a84933d7c00e8f16845308a411583b8848f08a4115866505ae0ee211ac60519f1035e15a80d6844f1a8c6b7422585d2084a10ec4df0fe5) (ReplayFast.packedGroup 6 0x40dc7ca901b065e061481a85e5189e036c66f843b1f9a1e5c678893d027a2b320c2c32f024a061487990310f2e0db209bc00503ca00dc2f49037205a407c7ca85cb01c204dc81a8325206104de3d180fd035e04da192c4450ef107960f285e507760bd20f2c2eb203e0eec0f285e105eb40bc5ca903283cb40d47ca9031206640bc0558e4f0f8e079480d42eb800a40b20b2c07902c90a3e091828e800b0eec0968e4900090b360108fda847b01e411e42858102040c838427f81020994084842484e7006c0958c4a821f1be46684063857a32da002c12d008203d4002827280b7048c197827e800b016c002908d000a0eec32f85e51732421a02dc05b0bc2182c0ae828480b70014031805b013341b4844908f05d209f46e386f90ef61df4407881f0d0a18ca02dc0630cf6080c087800500b6421a031c063000a415c14280050132421a031c005021e13bc82b85e9109e010c2f480630db10a16002908a84ff00ac6fa4273800a3eca08ac797058d043e09680df000a40aa031cd73068a35ba002c00504fe018a048cf53003a3c32031c09100c6045415380050cc213bc096832511d2043c2f08521029a0a14109cf7700423f9a0d8cf7b00423faa0a6cfd900423daa08ac0051a02045401b849f077632848cd4063822a084c002866100c617a42dc406380c604560028091022a10246808956822b001408a812b0cc213bc087814c82bf025c82d411581220924095818e800b0bd4002409f9e46007c7ec400581220eec09680410036001404f815f042601f4153409f800a0eec0488041025a006c03e82a4800b0eec020812d003601f4048815f022a0eec020812d003613bc0028f6d004206c47ed400584e6247c1dd8041025a006c27780050002027c1758021059a3dea175c00500023fac166c2e91c0a2dfa109c91f09de084c1ca83d284e7247c1dd8041025a006c139802100fa3daa139c91f05d50456020812d09de04542f482730d0104561dd8091008204b400d82cd00fa0014001800102ee08dc14082e9022a0bfe789801d1eb50b361dd8091008204b400d807d056f3c8c00e8f6a82bf0eec0488041025a006c15b815f00c601f46254063825a13bc1dd806282bf0ff40af406384260f4c0508deb00c50ade1dd8091008204b400d807d04910a9e7a480211f150a967a4801d1df90456197853121e6439408a8795018e434c3db42819e4a00747b6425584ce427211bcf35003a3df20dbc65b09960e4a0bbcf33003a3dea0b2c32f02c905d604c902e82cb14c408a40d385d22dfa048c2f5012205d410180d300b606da069c0d3036e05dc7de865b09de04b425980a104aa034c0b2817501223ea47c582e9023e099c0da80271dfa3ad41008737196d06de0698fb682ef034c7dd416581a605940bb865b1f7505962f08255213905862f2816480b71984277812d008223a429f82a5056e053456a86010cc21b84026805a829b04b433088e90a7e010427782a5096608dc0a6404d809a06da02dc66100b505360a6818b022f07fc1c7820081a70bd40b08091022e0ff40699072822f045c1fe816101220a04069c2850a42034c2e988e8850b09f4015840702d21f1c0e690bb0f5a0a12140c1232011045e0ba816100ee0244015820b0efe045c01580770be21cf4166828105c607341424117822e42920f2d0bb1b8d05860f285e104aa058483a41e1854a14746d3806107f505860b0865b054d05862f0838d0236048c08f84ef00820a747e281e1054a058417f4395942e397a0e2c267012e07140a3438d812205d4015820b0efe01dc854802b022f045c06c805e86e30ba40da41e587760eba0bacf9502ea09fc0f2428180ee00ac2228cea83cb407c81a809105d20a0403b8fef02460792140c28102e90a9e1dd837082eb05d4150d033029640ba0bac1751f290a0e0398f4482eb40cc04881750bc2196c4748521206240dc0c2903483cb0b3481841758cb60eec1c440dd865e3efa069c4ef025a034c06e86f48123024408d838d008617a41fe82a109de095422886f503ca05d428e81e10506247c81141e189de07820f2cce50b3604d40f242a1871a02442f4845109de048c021811b1fde213c6b785b50a3a0a92139cd6f0a3a3144139817505420a9a1c6d0510122047c175c4ef20be02847ec409181220bac2f483bb1a4217a41dd86611bb6427218bc7b7065e1f2c3c98a8085d702441758fbb0bd205743028fb685d70bac01280910bd20c5c12a884f1e610d162da846e862f17a412a903282bf17a437a84ef01a604b409b80dd88de057c2cd81e101b90bae04885e904aa0d1417590af00ee00343e78317215a11143db9014868b17a41dd83450cb60e265cc902e868b413c03b800d0f9e0e24825844506890e263d1843b068b1edc7f742eb808617a473682670c0a0bac54b8d9685d7010c133828d05d62a92048c0911f410c1e10f8da68123024417ac5e50cbe0bd2048c3890cc20c1c0118025064a174482f84ef025a23a415f8f230a7e0d1420783ed20b60f743708090860f406c1c48077001a1f3c82f880520b61b8482e8307083635321c4d05120be0e242f0906120c6417422287791ff10e2632d83bb1732416a02dc8e9050a016c36543178bd20c5a0f0c0d303c1024e0378092868b16d41a2434780560d1a18dc3210635058e040816281b7)))) (q (q (q (ReplayFast.packedGroup 6 0xdbc7f7419582d240dc00c834d05f2013c80d811b1fde04a48178aef1ebe312c0388325038a3e540578f1682d340b408d8169205610fc29580091fde40d4197834b00f2066a0b4d02d205e181400c811b1fde14bc197812910163f3481a903306ea0c4480d80a51ebd02be30780af05160cdc1178162819b00747b040ab807646e2023c365019a40b4183902b087e06847ca802d00ee3fbc05583410a5a0d1426b87c7218642ec1e58195203605a487583b1039a0b8c0238db51e2d0656016838b062e09ec0e68194834340ac21f808100722bf480d802f03423fbc03c83410a5a380c1a287c70f96135c86190bb0f260f2c0f583271a9209ec2fa873283d71c7c0f582c6834340ac21f90370a563fbc19780791c06066e49e87cb19ea40ca07dc073003a2552066d02d010a0ef41b2812703363e54016844701f60cec4f88f5f189601bc19285f109ae1cf4135901b04fa065c06682e3034109ae1de826a81f73c5c07d8f95088e00b409383c1071609ec8178ac91ebe07ce03781f286e3164c530854880cf01bc033436586ca40b481a8371205610fc14e4371809e406c01f80f486db10fc1a04365a05a0c1c17c9035206e37147f74069805e049c308808500d10d36027860d1b46406a1a2c52d219909ae8198e13205d081e6e38469040d052626184e48067062401984f1015a052429e826a833f13c41c580ad07d6067a196c1231fdd0c96016844715550c5e26b819f05f1020e04190c8861f08cc81081211f950c1e412902c81f7406c78b80fb1f290be681684df206902b627880ac856b0b8c1f141f3803a07ca14eca251fdd0a6e00f8fd6850b00740e242578fc61eaa11ac123024e3fca0fbc32f03ed08ce08f81271fa1082e70787aa840f111c17c41e580e207920dfc071037d07de297847a83cb14bc1a641e1888e01d434f41dd87960fa478b41cf8c06020c0e78257082903ee223827d01f5075e7cf86f91f39071601483e90ff9068e2e986bc830b049c1978da882f701dc012815f856a25520a5c6f91bf9050e012820a827b183c67c404d809a01847fe40eba08e0376391877f0f2a04c2030c089009a3fbc0029005024e0eec803862b1b4e037417182e9201a01843f840dd81ba06d40158f9081b7173c1b24089811201347fc40d99a42418a044c04d123e3fba030c06107a10136044804d20d902660158a7b01b222b2026c089009a422c0a59086809b022406d813d211a40ac17483bb211603ac2f0804d01323ecc06e9086809b4234174902b01d617442e9804d0c56421a026c203006e0014026908681d73ad401b83bb1a42423c53f84d7210e46841f08d730c0a037431581e1038a0a7454b404d80261b8402680eb08f904f60449057123e40aa06dc089000a4212059c2891b190226059808907760a1480f80b3811205b405980db011200dc1dd891f01ee037482d813d0ba2179484d83bb0c4a037404081230176427c7ba89f102be1e548798143065e42820afc52d024601e43ae90d3220205ec2018e03216a129423b855b088613e47448fe50b621eec0d581d7065a07740d14143a1e62b1419382c906ca38ec69e8232827b14b403c8cdf07aa06143cb909b106a427409190a1065e0b1c08782e3213e195c09bc4f30d3902ce044816d01b6022409b8037027a179480d9033205e40c42968123206a0ba40599037065e0b1c57c810e827b048c1dd8cdf0f2e40cc817901b1a42052c81b832f21e640d209bc235205d036e04483bb01b60bac06ec62b01ed036e00290908113036c09b80dd01123ea448f9051027a41cc2f0802b024a01e401b804519be41d4006862b1c860b340fb413d81561f1c85d81e4826f022483840dd8112001483740a3864e42ec587866c8113028c09e813701b600dc1dd80dd0bca050c2e58fbb03a202220a1c03701b604dc09e80a301ba057c01b85e50b9600ac091862b1b4e06d403082e307a102260a181411b4e099c3028667011233020afc5e50776050c296812300f2418c1978cdf0ebe1e5c0d382c7039a0b8c315829a81bb057c1838fbd024600dc10385e119be3eec3cb880501ba43ca103c15f060e3ef4174852d006e3ee46d382671d6a199c10f82c9158a1e3c3ca87910f2e3eec85d90d31062337c1038e03196e18bc36a86e10d763efa183c15f006e00ac18385e119be33c40d780970362390c85441af8f2e44240d743078056048c18787cf01560c1a187c02b024644240f2830786e242920f2c3070761057e01b8fa120c2079482e85e10a5a337c3af905f100a057c8318e431ed60cbc3dd8fd883cb14b409183250156418c3e5905f21fe284c00940a3827a028c7db81e50776383484e41e58bca061484e86570246426c8508445061e0c5a051c13d026e036c7db803720b600ac05185e119be44243cb909f035f364402f40a3806e416c015812300f20eec0d781e50ba2427484f82e9029e2dfc31280a3183907960918cdf213e44243cb8dc721e60cbc85341afa0b600ac09180790776427484f82e9029e2dfc0518d011839028e16d80a313e106161dd8d21213904f609b80db000a41640028fb5077604f484b8185212642440e89094830b179409180050776111427990910286426418b8657212904f60028fb50056048c17481b5212104de48f80db800a07947568137203e0bac0928079006e) (ReplayFast.packedGroup 6 0x8145cf903482bf00dc0a1815f006607d401a8249188640ba0afd03700c2057c8154061805a01820afc033007e07d20a1c03700660ffc0a18037005a00cc7f782a9205a40ac220852d2226015426b84292069050e01b80330bc60ef417a413da0de04847ed413ba0de04947fe4139825a033208dc07500de3d6a08ac11b1ff90416091811f1f8903362208077005a0682030c07708820c7a028c1f11e65012e01680291e1100de814901f006e0134128813905f100de025805100fa18b40308f9b006e04147cc406180a201f43168fef05d6045402183bb0d36049c01b813d00c204ec78e405180a2033409cc129020104560259036819b050c06682eb024e09440218aa5022a0b8c7f78f971ec23c641978025124e0762066c005046a050c02580cd05d6066c09c88350f2a14ac02185e91fde0cbc66f86bf058e0b8c8a6827b02ce057c7cd80e103ad057e7f782eb0a56010c2f48245003a057c0c28f6482cf3be478e844502cd03360a18051025e010c0ca817105d63e5c78c80cd1fde009412287230e3a31540e54171808617a42b9857704f610ec0b38f950bd2010c2bb843b0ae609ec00281711eca3d8c7ab852f065e20440af4167800a3c6c78e8f110a5e0cbc40881a2828700140258f9f20923da47908143209a09448228025003a049c0218e51043e3fbc0a48ad10d55050e0029049024e0074002904902e20a6c822405180a2013412882f880a3001411980370096010c2f4825b039e0bac0f3811500a104e629590d322020b74202411585d6010c2f48aa505c604547f74051809617a40218005006e08cc12d81cf05d6079c0cd8f9f1ed23f5c790802501e2050c38a87950e6a0bac0218e51154a087c1718fef00a2059c09c818083cf41347cd81e71e39073e12d80050466012c0e7825105d641147cb8fcf1e3204ec7f741cf800a08cc01b903f1f363c740b88f6482b31d6c3c981ce820b01f4302810504da10d40ac883c835301d42f891650a5e07ac0d491ae83eb03f407a41eb80ea095a0b8c025008617a40b841cfa1fe02fa0e5c7e70f2a1d6c05fc127065e14bc05f81cb058d0526012814883970ad40d3414980de05220b8c57303d615da0a4c0f100a5012e80f804b01fa04a417c4061806e072c09e404ba0523e540fa82eb00c20eec02181f52336092402185e91fde3c5c1228cdf009503360668f18827b00dc7e941018202013208dc11d1fb5042e01d812d029200ee01d813d0505011e08580b0807700ec1758297008e00ee14185e902e20b8c01d8cd7039e046c7f7902b203e40dc08accdf065e045217cc03720610a0e81482970065011e0239038847317542ec8238839f073c11c85d90155073e2ea80aa829711140158340806f189c01b40ad825a02b201bc26b0296013401b804f20360a0c026414b839e09ac0a589571f2a3c5c175829b816e3fba0a5c26b006e0a6c0a5408f808617a404782bd152d0a6e0258283854640ca0e7c26b006e183c67c82eb039e255c7f7902f069e060480d80271e2d073e3078cf9029740ac035c04f2035012e81e8e4f208100de0198037000a40a201bd01f04d6012c026830f1fde01ac81b80371f2a0cbc80d903304fa00ac87282e9040e40d201bcfef206e09ac0258037009a17a42b9857704f610ec816832f0a5e20440a5415f81c23d9a0a5c0e1206901ae7f7826b00960134187845b0c220f640358cf90a4240dc80d9035065e052c879404ba03e057c135830f00963fbc17581cf12ae3e5478b80b702763f3a0e7cf21039e3e7c05b90448097012c816409b80ea007c0d580f10f761c9c04d404b82be09ac18790371fde255c141804b1e2e04ec7ca428392ae0cbc2978611010a15cc304827b087620447ca81a3027603847ea413b80ea0cbc2978025048a22d438e87e70f2a1d6c09d87aa80973e1c7e4804b068d068e0708f1e82bf407c81b826b007a0c3c1398ea51fde0cbc1758957050640ac03c8f172036009c38e818102be12e40d1903285070cbc01e85e919f205c417182c70f2e337c7114273807a184422d83a306be14a20d2c7bb229620b209dc1a502760a3a135c033205108be80d8f5f17ba3e52103c5e51c2107ce01281f283d709ec21d81f283cf14ac0bd41cf85363c820e2c5170d2905261df80aa815f04ec0d24033806640c2041c1df067100ce023812d008e02bc019833d010500ce0578047093e32840198083a056000c00083bf20660234625832b12ad00ce1df8085006600441398311205d00ce07a80831f2a05248178311189600cc1244149a06e407c81a8207007e406a067c123060902be02380cf203e3fbc091833d205610fc7f78079093e328418c80af005a3e52057cfef00f204b418c802f0052406c78b80af205d033e023849f0292071433d8e1d203e3fbc0918305019e406a0e2c149206e407c21f90350ef23fba0d0ca490cde25520cdc0770505052681581a1008e066c32f81491f2a3fbc01681e10d22179c80d85f5068d05260238149205d066e0cd81a1865a407a0cdd02f20560f040cd901f206e40d47ca86f9088e081c80d8ac91ebe01bc0f383c9102a17bc318419b808e0526819812d010a0efc32d82fd0d6614dc29e8149039d020e1df812d010506561ae88611ead05a62c183d9195235642384047a062407c0238169206e0654815902d0236)) (q (ReplayFast.packedGroup 6 0x99c3028e431b4e08040b38cc080bf03d41a18053040604a402080df046e0a9406381610efa395c033821f00be05da06fc1270e3a4284063c159200d026609480de812702647928f6d1f5241ac09d80928133014c08d8ea900a6080c094809904ce18147218da701d20802051c71501461ada04ccfb7024e03d41a180530406058404c8165046e0bfc0bb832f05d2071c063907c82cb059484f416180a63dd48508161003a3cc208dc12900a602146c786110376054408d819d85b642720b0c1612015064e09186b682cf0af45164165824e053a0b0c32f024e00ac5ee81a90f2a0c0a0adc081061217640dd825d02250556167831b03fd044e2e783b903be044a08dc2910c2202140c6811b0de2056c55d815482370214308811b0b060f641ed845d056605520adc0850c221bc40aa8ab31cc216dc2c98e9e81d3330415e80e881e703cc10c900282930464660411b87b2160c6548d5b0b6611c208cc653195616fc12c8d4c822f0bb484e4113810203b4323848f0225040e12a820081a308ec6d3909c814307f4157866d2139019e16d8e572246195c033409985b6395c8918657033a0e4c0c9855680cf045c1c983230aad01760e5814502b62e0c06888e080a7014c1ac805d00a608246808d8f0392019c0029082812b1484056405d80ba014c1048d011b1e072483a80678256132c04a405d9a02014c33083bf00ce028404c8967005e080c02e80e5a152427417481b50246402a050c3bf0611026611e802f01323ee40468fba813304ac0f6909d2146369c10f80a880cf014c680860f0cc2080c033805d2115019e1df83092006048c7d98067210e073c2eb826705ee074a02ec12b0996028416d867507261db4578405380a641c4721907480a70264029805d01ca01ac84b8f2b05d2009c0d0909081cb014c8428151212102660b0805c80a701740298d0102c201ac09380990c56099c6d38363043e0d0c0698f3302ee3dec8068fbd02921aac1a383e509ae0394852409982c2049c08183bb0612086484f8fb701323dd2081c06b02033cb400e8f7481eb046c0b38f4880a701741dd81290082006c03e805281b709bc0fe405380ba0eec0948041003601b40938101061203d40b28fb31ee23ca40788223003a014c53d83e505d21fc4846409985d2026202ec05d2106390c840405d81b6390c02e909081b7425402ec05d0cb20b6c08c8e572246390c6878203035e12e40818127213e09746c781a31f6e075c05ec0bd01b5075e094831a834700bc2208b0309ae3dd40498f2d0346073a081c2031cae448c12e8e431a1e040c84341af82520b6c5578392820704a41de808513e203a618d823a80cf3dc40498f2880bb049c017860f0406019c84e85d704ce369c04b81b51a7e08040b782e305d20b24184810303a601b411d805d055e1e54074866c80cf049c017860f040642740a885d704ce369c04b81b51a7e080410f816f05c606bc1648309020601b40e98a2d057a0abc0a3866d07220c9c56582c50d321e3c3ca84d721861c8c15287f300cd074e094818905be14920e7cd8f1d6a0b2c1dc41cb86fa2e0c4708d8b041d06be32e81ae837f196472b82db0dc2004c33984cd1b86064a0d7c5df0d2d068e17b83d2823300bc08c405d82ee017439141a1836a048c802411985d2046426f81af09722084343419f8056009c781419b857a08ea0cac2e921e6389c16140678f1e1e5485d83b100cd06160f1838682eb1fdc147405980b209320b2c02b004e3bfa033cf392156019c7bf415f800a09ca02dc07500b504560828114829300740a4414b823a06fa044c3fd011104c62e080368217042c01b406b87fa013201dc03b006d002e7ca806b205a05d4005902902620be40af804f026240c47f7902b009e01340b2814a82bf04c417c83bb030a057c815808513e205920afc03700d60614815830700560a840af901f206a08bc112418580d604c41fe804d02ca01dc015903104fa11140c28307063d06161fe804d204e3c8409381f302be3da2098c25120560944819806b009a04c44ab816582be0922098c0770c1617841dd802b060e0bc4006877f0f2a40bc0e88fef19be407c81a800f0261057e1dd80410d35015609281ea801701ac816817502be002c02a902508820a7202ac127088200b41b080552069002e035903302be059401990330016148423e902e8017177c303807708820ff41e0840510761f1c26b90bb0015059680f8165206a049c22083fd005a3a9402a41658066182c2ef8657024e01dc220802d206e1b6c2958061127a40bc1c484d7080a12e400b87c70f96434c35e90c316120c9c0ee82e3086a0f4c625415f82be013c815415f82ca407c0af806920690596815803302d640ca0afd0452086137c1748a7f1fdd031e015832f06f2059406390e48197183c0e9406b800a40a401b80cb00d6032c01983bf12ce00dc065802d093e3fbc03a901f0246406c81a902b05d211048178ca1171e0c6481981ed1895032e065865f00660efc89e40cb82ea407c81a9037205e0efc0af902b06223fbc7af806f010a016c0658c2e82bf11040af82e91f9a047c1bc8fee82eb00dc80d41718b6e10e20b3c0711f2100260048efe806f407c01b8f94828704b40cf4037828600dc01981752065057e0f690328287050c01b8033206e0c1c816815f2056) (ReplayFast.packedGroup 6 0x81c035404da10200bc023804d014641c408f805d0cf601a4112805b0129017684f802f008e013403583bd014618440429071023e014c0b58c1d00ba42447ba8e851d12401c03881331afa2c246f682e305ce0b9426b84dd09b201ec02c81691f6e14840f0834714ee02941f3822109760ca41db407b8d4a1a62026c04d2101016e0999004809b0134023907100f6427c0349090809b011c308806b02ba016c010907100f600bc08f82030bd60134050c0f5067e427a02dc04720e201ec02d80959ee601a47bd405b808e1844035815d00f641c402982030bd6013460e8f831f023d7402d8f4c80f7420403d802f1eea41c40ad909080f700bc7ba90712142401c0a5832f0eb602543dd404d80ca11841498eb50141011e02980471fc202b404b80a9040601ac026807b015902a602980471fbe014c023806b015a02642eb862b01620bb40368081020a02a409d80c9054e306c2958441080a3f140ac87ca815302c401780ad04ce014c08280d300d6196c176808100da099c6d3816f043e18ac029813b054e02a40d88349042502c602980471fb502b6023807580a63f92023c20300d6011c026807b210e01d4023804d00d6080c03dc2671b4e080451682bd05ae0e7c1578383067219b203ac075008e013403d407580ea01cc03c8f5c80eb41c403a801f023e009c391877f008e01ac1eb82ab05c6427c32b85e5026d01d6023804d20e2047c029806b00ea02b477b8f3f00420ba40a7819f02da020479e80b10c1e01640748a11062a3c54610864f064606ac53785ed14e102c677b8f410a563c5419781a4815b001479d40758082195c2f284f3044e1a52023c075012e011a03bc0ad00ed011e0239086815b181c370801304ee02b4311856f09a216d42a3847c80ef18043708bf9035a09dc03b861f05a2066a056c013085a130c27a847c80ef180437081ad04ee10b430f82310ca5018e30086e10e1e06b413b80630c3d011e03a8047012e4202023c075008e01ac3b1821f1aae0b5c67f807d04ca025c02980b101de02b403b8187213502b604b8fb6808f01d403580531aae0b5c13f8d3b0ec6080c0238a2c80f701ac02982030ec6355c16b80c0808f0e7c023407580ea41f403d811f00ea014c0688f6f00e6420408d812e80f741ac03ac07b00ea02b403682ed210d02b6095811f0276421a03dd06d00eb01ac02980cf015a0264066807b023e008403a407b9efa099c1008f5b059205d403d40cd823e039409d80210199039603682ec819b00bc0da82e900d63dec0e880c7802e0bb204cc2670026043404c40ad80a60394067802f018e41bc056907306da3ff2056c05301ca3db4039813d1afa1f04837806b04ce0ccc7d48061043a41e483b86590159031e7b6807300a60394067802f00d6033408680c720f10336035865b00a6039406782670c560ccc7d4811501990436315826703060afc0868e32819f033c838802f0242051484d836d200d048608f802f00a6182c60e8f7500e61c8c3bf87950242065400b909f16120b8c7ba8073023e00bc38a8161061a1f342fa823e82c33dd40add0a103ee401a0a2c0211ee9033e838909100a630747ba83bf023e00bc03987230f2a1dfc74281212136401c0a780ce824301ac7068195213d0166040805901d3097419881fc817b3ad46ee80598102183c02c82630179016602c82008147184404280a280d701ac07440af9a7e38da03ac07302750156197852f0242015403a871d0d6e1d6c05740df864207ea035c06b02a24272051c6610a860ae4364409d804201c404e406b80d6014c1018d571a761d8c3c382e11a4a0d440f48109145901ae84581450146009c03540a3828a41d408f8f7900e6014c06f9083213a099c31581b501460b8c17482c9215210440fd414580a6037c83a811f1ef201cc84e813b805e04be133812e80d7420c0358f30825f2004051411b8056046c7d8412b80423dc2051cda7043e028a063d0731ffa045421f837280bb031c84f405780ae017208dc08105d903ee0d28f328183099403e8a2d057602c202ec14500ba23840d682770c06394c0608e0081d3014c7f4407b9efa0e847bb404780f60ee4137804681cb0b347b640df9ef200847f440d19ede00847ef40c99fc600847b940ad8dc202b40094099813238ca063c9672135017e185805e815b177c2638567055a0714268409987220d6a049c3571f1d017e02f811f023a3ffa02fcfdd02463f1a029c09300a6017c00280b72105024e029809300be02dc83a4093813200bc049805300be02dc05680e48127026402f83bf012502de6c7812b1c860d5405b40ad815a316427882d9166502de26582db0191028669480a11d25026602f812b013234ec0aa40a18926191204cc20300be06dc068820300be06dc6c78053073e097419c80a08117193c0dc849c80bf019c029805f05963ad40e78d8f0132099c3028e430402330408c808b0cda0dec292409980be363c0948189033a0a42049c08513e1017e02f8067812e343c84e405f80be014c6c7812902aa056a02fcd8f00a604bc1a180f500be41bc7da90991e563dcc802812301e2007419787150d6e31c439a82c9052207fc0bf83b280bf024c07a834300a60264754805f1e4a3db41408fa91ffa04ec83691af01f602dc26b9071087641cc2eb8d7e80bf014c049820300be))) (q (q (ReplayFast.packedGroup 6 0x418402e906320be0ff40df807701310176828806b00ba025c7b5406b89be1b6c02fc0571f41017604390510a5a049424f90550112010479182b700ba4174029817b019901760878091106a20dc7ec875d22021e5c094805c80af020402ac2ed20b5002613380c900110146424809c8087212484e4025810a1844028400d817618443128085077a0034002807d014e028c0b4853700d6171431280a5000a009405d80f5213a41c4803884906ea02dc0ae865b04d217cc3538409052a0c9c33982c90325009601680251e4d00363088625010a029400685e9008609443048573087609ec144810700aa0274151825500ad015620480551e6a3c947898f2b1dea3cbc787832f01c214bc07d405580be00940f98f6d1ee63df47ad80551ea9003605d86110c4a021400680a7014601460b483711a5214a42b48170801b184431280bb01ea021405283bd1b4602748a8805f0812024c016800d01363c940288f2a813702748a8805f0c22189405d80f5010a0294204802d001a0ef46d1809b212a07bc854409b813a454402f86110c4a02ec07a83bd1a420544029909b1eea111c06a40938c22189404280a5013a45442048c2100be02ec07a8e6d02224004793906b20fe3dbc7ef802501e207640d585f10eb6420c39c82ef05a2026c46f82c111b9024629881a4804300847ec401f8122007c0108ef2811f01e46b8407d83b618ac03e404b8096419422290668097111c2209068807b00cc80e401d8baa00f2004c01d00123eec0318036803b039c7dd80cf1c9e0072004c0091f61007604780370c0a028c06f8146801300dc7dd80090bce004e0638140801300dc7dd88490782039c0678013012e390c133860501460bb405f8201001201b404983270592007415286b6801300a40258f051e020024783401d8782033c00980e71f5e3bec7d58f471f5a00a400e81e51f1d039e01b822d1b4d037e02185e901be10dc2cb85b51add039613386051b2d033e7dd8037019e0b5c05840cf806e04d40674047a2a209c402381fc81bf348c65f4057845637340fd40139f62037c7da8fbd1f723eec26f80370cb21b8400984b901ca3ecc02b8f491f2203d409284a3050a1f7477e874b1b860b2416d813f1f15039621f8a251f21037e30080371b46179c6b2884f1f720fd40dc8efd1f660fa421f889e81b710fc1bb40639f523e440028fb101b6009c7d081431f7a3edc0138fa10cb60efc33c8fb900c62b647d9406380c6009c7d080dd8c06028a06dc0631f7d024e0498357023e3e12069c2110495018e7dd80db067a034c01b8fb700c6043206dc3ff01a73e84013800a81a339b403480be819f07fc1008275045102fe73680bf0cda32d40de40cda0aa05b47d040c985162afa061c62502150306736810700d20a2433640bf851a19b205cc17302fa2bcc18e80de816300fc143813507720bbc2f181350452086a056c31d064207fa00fc045003e0242035c43900d5029e04280a68153212412380da814f042c14685e31ac61e8a052c22d128607fc098831305163a2a051ce6d010a345c13388330f72028407f822b03f60b440a440a184ce32cc6a6409d9cda01a4350407d9a02028a027c027009d01ee2f98069866a02e201ac06900fa04c411680351cda0754699824107720bcc10b4069928634040984047845209c4415403d909e00ea017c09d007a009c019806907fa002c7f78123005e011c816852d00f5011e013803300d200bc0238053004e002c36f833702c60ccc13682931fde02043038d1f0026379c25c80a1189609241698191052102860918079004e002c040818101d501a6013803300160ccc1368607093e01a204ec06f013a009c002836a813b009c1b1800a80d3009c019800b1fde048c03c8081005e019404e8069189603741309034813b009c019800b1fde048c03c8081005e080c12480dd0e2a030c81a407b85260ccc24f80530cba06cc39486170876119c26391130a8e135c2de856700260a7a03ac0271fdd01be013902880cb009c81640538bc2014c0139029205e177c81a8065205a137c0378075002612e4053804c80eb009c81585e12052177c81a903706020132037c053004e00c400540538bc2178c82a807b00ea01942ef85e30ba2014c042906100622c1c7d081ef00de01fe80d8e4320b501be03f800d00de025203fcfd92036008403f8f6a80a7014c2f18ff8812b3dac312901a80a7177c2f1807b00ea1754830905709be14b403c87f50fbe1f848619165043a055c7d08f2305261b7c0408327034e073402986471fb204243dd8f6a80f701d409385e320a101d62f1905880cb178c819802720bd00c60428065042a11841498333006219140738619155901c60388123024e3fea038cff7024a414a035c4171b0e1052034c3bf06cd017603880be80b7042c80d405393e23c8a026c027203d011e0139032807b40bc013c04700fe011c0a8802700e900ae197852f024e43fc105402780d600f4015805d004e02f47db4027807a009c796403d808e016c0269071023e01ac0298f750042017405086590c22001422d803d074636c405e841b0ac235ac1ee8cf70d8e1ee4129809d200d01767ba8021008e016c0269071023e01ac029805d00d2427c17481971f6d01a6308800519ae36c412f856108721714134405d84a2426a02dc047009a) (ReplayFast.packedGroup 6 0x2124003801b0022183c00a8d2100d2000c06981fc80070024001800f0002003402d80070036004400a8d210bd221240128e6d1a02196400c800504c60904009821703f2005c33a86731bde018c0288599003e09e200dc05b000239b400e822d1a6607f403f82410026085a003c00d00b6001c00040118032016c000800d10920014736801104c60ee414480131b1a085c2e981f91a82005e6298af100c50046000805b1cda0034424820105ae0ee414480050026004400b401980b600040068849001e0014736826700ba369c33380bf01a207543768229038600461bf8010801b003c006909c8007000c000401799b6092a00ac05b0002175400b8025045637340ff401385de0bcc1dc400f8002016c736860b051a2a94007820106d2092a007c0010bc60a34582805b1cda098c133802907710036002800100b639b4133805d015e199a003c019002a33f2002c05b00ce0004001805b1b1e016c0028007000200fc0108e6d00120ee403e804300320a241798d8d0312063472d914d0baa08040068267001e19cc6a086e3003e0614207400f80b600140814007874a062c03e4005801e016c16d800520ea0aa402d8001014a0bb473682cf05aa0ee414482c9000e004c02a85d11b19004e1938049058a006c3ca802302021c8a007c05b05b6003c015400580020014083805a800b016c002800f00020e7401280b70bae4272002c00100b639b41df80890026041c0148009000a00b43308209006a007c0a981c0805b016c05b802b80264272014c0010c1610f2009c05b000239b41338e43008e199c0098d3f01a202fc08c837b1549008602d80010ba602cc083401f886604441fa808a8027016c00082671c86039469f80c0800f0004085800100da001c132876302de00fc00d400780020024079800384720222000cff9005600840049057000206647d0905f2036000c8318d010cb2007c02c839d074a02640568d3f05a2284406b83150ce619d43718aeb012d000600380010012415c015852d20be406c00190631a02023c32c860f00420f0400f82b71d6a377405e80690096289483090cb09ae004c125826307720bdc6fd86cb070e165422b401385320e1417b807a800f417c80d800320c63404307801f00a6348415b80171d6a377403480cb04c6093a001c01f00e200ac01083c10012415c358800300c200b47d080070046020400980370c16014c36f82931a3e0ce41bd837f0c9210ec12184d70079004e001802b003e01c400490570042018402f40038012415c010802b0006406c82f80130076015c82b852b0782012c20280290f95004e82f901b003e014c00490570056008401d90610026416a01dc06b20a100b600f807100560084004905700c23e840168079011e3fbc31285d9013500b6015801f00e2002482b80210a56417c38e91af09be00a68288ff900524182015c01f20b10086004802b20a9007e002905500420114016860b0012415c80d807707d218947ec801f20b6099c1998fa100760f32010c3bf004201cc7914021805a182c04a80210cb6417a010cfa10012415c82f81ed0082008409c404183da3f6401dc11f20a100b682f905d1ff2002482b83bf00f200b40468fd9023a00ec04f809d029900ee03c80db010e418a016c023005a3e84040801a801300ec00480408023004405c409d80220caa04dc01101f102660088154812f0044106409380220d8a048c01102b1022600880aa810f004417d408580220e0203fc011018901f6008829080f700446da4073802203da031c01102f101460088172807b00440be401b8022006a006c0111d790026085803d001a002201ec10b00a201fc01e806321390146085800d007a3f0201dc0410022127c01d805101ba01cc1de80ab1f6d01ce24f800d0075014624f803b001a002484e849f00a200ea01ec0111c7100de01d803c806b00d401b405d8c0a0282025c04b0561005612e801480ab17cc08540098c0a0022021c0b1021500761df801c8083406c0a8905a8057001482c905700561794021402ba0ae00ac8288011000a41647b5807300820eec02a8c4f08763fe470187cb20be056406c4055800a4164021d06100ba3fe2015c011031d006673685e7016900562f380848023005400880271941005600881290032009c005816d05f10046008901b002a015200cc0190022005402a80430033009c80f8027001600ac01986df064e00c403d8019205614b40e390351c1a40ca03dc07500223fe2021c011203500ae008806f20a900a632b802a804b39b4307807a80230044096803b0c5641c2008c029025a00ec00a82ed002200343088025198e3eda012c611018604b401d807d002a0bb407e80251092420a008c12d007600541768029213a04b401d801505da4204096803b012200541768011025200642f48d211d52401c7ba90872122337c3af8fe51c0e4282014c12d007604a400a83c101fa0bb403e80870052010c04480910812401c84d908706da4242048c625015217440594089825a00ec00a8116808704b401d807d002a0bb407e86110186010c012c611007639b404e80250516347c0894087825a00ec03e801505da3cb203ec01500fa0292042c263016901fe05d800d006d01f6116876280bb406c82d867b00b901de03f905e80bb414402e8327065e418c071905e80bb)) (q (ReplayFast.packedGroup 2 0x9c0058009000600340008027001e40ac0179037000e01e400580810dbe0ccc149835300720014048843b0f96380a007c001004e002c02780850062057c1354007800e0194000400d80ea0002004c033012601bc00040078002009c1df809b0015001604180ec80070134000c001007e000402d8e6d001a) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28837 : (runProg 6 (evenMask 217) (s28837,get4 s28837 0) p28837).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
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
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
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
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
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
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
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
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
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
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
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
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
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
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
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
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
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
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 53] [63] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 54] [63] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [15] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 60] [15] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 60] [15] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h34 h50 h52 h66 h75 h77 h85 h89 h98 h116 h127
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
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
  have u54 := (R u52 (R u50 (R u49 Z2523 49) 50) 52)
  have u58 := (R u52 (R u50 (R u49 Z2524 49) 50) 52)
  have u18 := (R u52 (R u50 (R u49 Z2526 49) 50) 52)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s28837 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3759,(R (R (R Z7444 u34 34) u77 77) u98 98),(R u1 Z3 1)⟩,⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5022,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R (R Z1894 u33 33) u53 53),Z5494,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u113 Z2712 113),(R Z6318 u77 77),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u85 (R u65 Z232 65) 85),Z4264,(R (R (R Z7736 u34 34) u54 54) u98 98),(R u85 (R u65 Z232 65) 85)⟩,⟨(R u85 Z1175 85),Z5146,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u48 Z2045 48),Z5618,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3009,(R (R Z6543 u34 34) u98 98),Z3009,Z3009⟩⟩,⟨⟨Z375,Z4792,Z375,Z375⟩,⟨(R u32 Z1418 32),Z5301,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2253 48),(R Z5751 u127 127),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3235,Z6741,Z3235,Z3235⟩⟩,⟨⟨(R Z587 u11 11),Z4926,(R Z587 u11 11),(R Z587 u11 11)⟩,⟨(R u96 Z1603 96),Z5394,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2404 48),(R Z5973 u18 18),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3506,(R Z7029 u54 54),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3857,(R (R Z7515 u18 18) u89 89),(R u1 Z40 1)⟩,⟨(R u52 Z996 52),Z5066,(R u52 Z996 52),(R u52 Z996 52)⟩,⟨(R (R Z1950 u34 34) u54 54),Z5537,(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨(R Z2783 u114 114),(R (R (R Z6363 u18 18) u34 34) u98 98),(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨Z277,Z4564,(R (R (R Z7762 u34 34) u54 54) u98 98),Z277⟩,⟨(R u32 Z1209 32),(R Z5182 u127 127),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2084,Z5661,Z2084,Z2084⟩,⟨(R Z3075 u58 58),(R (R Z6566 u34 34) u98 98),(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨(R u1 Z415 1),Z4819,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u96 Z1456 96),(R Z5326 u127 127),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2295,Z5784,Z2295,Z2295⟩,⟨Z3325,(R Z6805 u18 18),Z3325,Z3325⟩⟩,⟨⟨Z638,Z4944,Z638,Z638⟩,⟨(R u96 Z1646 96),(R Z5417 u127 127),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2458 48),Z6070,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3578,(R (R Z7097 u34 34) u98 98),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3877,(R (R Z7543 u18 18) u58 58),(R u75 (R u65 Z129 65) 75)⟩,⟨(R u85 Z1071 85),Z5092,(R u85 Z1071 85),(R u85 Z1071 85)⟩,⟨Z1990,Z5563,Z1990,Z1990⟩,⟨(R Z2834 u127 127),(R (R Z6411 u34 34) u98 98),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨Z309,Z4738,Z309,Z309⟩,⟨Z1255,Z5229,Z1255,Z1255⟩,⟨(R (R Z2162 u34 34) u58 58),Z5696,(R (R Z2162 u34 34) u58 58),(R (R Z2162 u34 34) u58 58)⟩,⟨Z3137,Z6616,Z3137,Z3137⟩⟩,⟨⟨Z486,Z4851,Z486,Z486⟩,⟨(R u32 Z1522 32),Z5346,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2335,Z5828,Z2335,Z2335⟩,⟨Z3393,(R Z6877 u54 54),Z3393,Z3393⟩⟩,⟨⟨Z714,Z4968,Z714,Z714⟩,⟨Z1765,Z5439,Z1765,Z1765⟩,⟨(R u112 Z2479 112),(R (R Z6131 u34 34) u98 98),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3651,(R Z7153 u54 54),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z187,Z4052,(R (R Z7595 u34 34) u98 98),Z187⟩,⟨(R u85 Z1125 85),Z5122,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z2019,Z5591,Z2019,Z2019⟩,⟨(R u113 Z2936 113),(R Z6500 u89 89),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z346,Z4757,Z346,Z346⟩,⟨(R Z1356 u89 89),Z5265,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R Z2212 u11 11),Z5727,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3189,Z6696,Z3189,Z3189⟩⟩,⟨⟨(R u75 Z544 75),Z4905,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u96 Z1560 96),Z5373,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2362 48),Z5863,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3451,(R Z6951 u18 18),Z3451,Z3451⟩⟩,⟨⟨(R u75 Z768 75),Z4993,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨Z1815,Z5464,Z1815,Z1815⟩,⟨(R u113 Z2613 113),Z6202,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3701,(R (R Z7249 u34 34) u98 98),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3763,(R (R (R Z7449 u34 34) u77 77) u98 98),(R u1 Z9 1)⟩,⟨(R (R Z959 u17 17) u51 51),Z5036,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨Z1901,(R Z5505 u127 127),Z1901,Z1901⟩,⟨(R u113 Z2719 113),(R (R Z6330 u54 54) u77 77),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z249,(R Z4312 u127 127),(R (R Z7744 u34 34) u98 98),Z249⟩,⟨(R u85 Z1185 85),Z5151,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u112 Z2058 112),Z5632,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3028,(R (R (R Z6551 u34 34) u54 54) u98 98),Z3028,Z3028⟩⟩,⟨⟨Z380,Z4800,Z380,Z380⟩,⟨(R u32 Z1425 32),(R Z5306 u127 127),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2260 48),Z5762,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6747,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u75 Z593 75),Z4931,(R u75 Z593 75),(R u75 Z593 75)⟩,⟨(R u32 Z1627 32),Z5398,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2408 48),(R Z6018 u58 58),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3531,(R Z7042 u89 89),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3863,(R (R (R Z7522 u18 18) u34 34) u98 98),(R u1 Z92 1)⟩,⟨Z1016,Z5070,Z1016,Z1016⟩,⟨Z1959,Z5543,Z1959,Z1959⟩,⟨Z2795,(R Z6370 u18 18),Z2795,Z2795⟩⟩,⟨⟨Z287,Z4596,(R (R (R Z7766 u34 34) u58 58) u98 98),Z287⟩,⟨(R u32 Z1218 32),(R Z5186 u127 127),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2110,Z5668,Z2110,Z2110⟩,⟨(R Z3100 u116 116),Z6576,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u75 (R u65 Z434 65) 75),(R Z4825 u127 127),(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,⟨Z1472,Z5331,Z1472,Z1472⟩,⟨Z2311,Z5791,Z2311,Z2311⟩,⟨Z3331,(R (R Z6840 u34 34) u98 98),Z3331,Z3331⟩⟩,⟨⟨Z671,Z4952,Z671,Z671⟩,⟨(R u96 Z1650 96),Z5422,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2465 48),Z6088,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3614,(R (R (R Z7118 u34 34) u89 89) u98 98),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z158,Z3881,(R Z7551 u18 18),Z158⟩,⟨(R u85 (R Z1089 u81 81) 85),Z5097,(R u85 (R Z1089 u81 81) 85),(R u85 (R Z1089 u81 81) 85)⟩,⟨Z1998,(R Z5571 u127 127),Z1998,Z1998⟩,⟨(R Z2839 u127 127),Z6420,(R Z2839 u127 127),(R Z2839 u127 127)⟩⟩,⟨⟨Z321,Z4742,Z321,Z321⟩,⟨Z1307,Z5236,Z1307,Z1307⟩,⟨Z2169,Z5700,Z2169,Z2169⟩,⟨(R Z3152 u127 127),(R Z6636 u54 54),(R Z3152 u127 127),(R Z3152 u127 127)⟩⟩,⟨⟨Z497,Z4861,Z497,Z497⟩,⟨(R u32 Z1532 32),Z5353,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R Z2344 u77 77),Z5832,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3399,(R (R Z6891 u34 34) u98 98),Z3399,Z3399⟩⟩,⟨⟨(R Z721 u77 77),Z4972,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R Z1787 u33 33),Z5445,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u112 Z2483 112),Z6144,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3665,(R Z7202 u18 18),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4092,Z7608,(R Z191 u66 66)⟩,⟨(R u85 Z1129 85),Z5129,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z2024,Z5599,Z2024,Z2024⟩,⟨Z2984,(R (R Z6516 u54 54) u89 89),Z2984,Z2984⟩⟩,⟨⟨Z350,Z4763,Z350,Z350⟩,⟨Z1375,Z5271,Z1375,Z1375⟩,⟨(R u75 Z2224 75),Z5732,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3193,(R Z6704 u58 58),Z3193,Z3193⟩⟩,⟨⟨(R u75 Z548 75),Z4911,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u32 Z1574 32),Z5377,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2376 112),(R Z5868 u127 127),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3456,(R Z6958 u18 18),Z3456,Z3456⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4997,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u52 Z1828 52),Z5468,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u113 Z2617 113),(R Z6224 u58 58),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3707,(R (R (R Z7254 u34 34) u58 58) u98 98),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3822,(R Z7460 u77 77),(R u65 Z25 65)⟩,⟨Z969,(R Z5053 u127 127),Z969,Z969⟩,⟨Z1917,Z5514,Z1917,Z1917⟩,⟨(R u113 (R u85 Z2726 85) 113),(R Z6344 u77 77),(R u113 (R u85 Z2726 85) 113),(R u113 (R u85 Z2726 85) 113)⟩⟩,⟨⟨Z261,Z4432,(R (R (R Z7749 u34 34) u54 54) u98 98),Z261⟩,⟨(R u85 Z1189 85),Z5160,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u112 Z2067 112),(R Z5646 u127 127),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3035,(R (R Z6555 u34 34) u98 98),Z3035,Z3035⟩⟩,⟨⟨Z400,Z4806,Z400,Z400⟩,⟨(R u32 Z1432 32),Z5313,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2274 112),(R Z5767 u127 127),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z6779 u18 18) u77 77),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z605,Z4935,Z605,Z605⟩,⟨(R u32 Z1636 32),Z5406,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2428 112),Z6034,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3557,(R (R (R Z7072 u34 34) u77 77) u98 98),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3869,(R (R (R Z7527 u18 18) u34 34) u98 98),(R u65 Z115 65)⟩,⟨Z1027,Z5078,Z1027,Z1027⟩,⟨(R Z1972 u98 98),Z5548,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R (R Z2808 u51 51) u53 53),(R (R Z6389 u18 18) u58 58),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨(R Z294 u66 66),(R Z4708 u127 127),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u96 Z1235 96),Z5198,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2131,(R Z5679 u127 127),Z2131,Z2131⟩,⟨Z3105,Z6588,Z3105,Z3105⟩⟩,⟨⟨Z469,Z4831,Z469,Z469⟩,⟨Z1489,Z5336,Z1489,Z1489⟩,⟨Z2315,(R Z5815 u127 127),Z2315,Z2315⟩,⟨Z3339,(R (R (R Z6845 u34 34) u58 58) u98 98),Z3339,Z3339⟩⟩,⟨⟨Z679,Z4956,Z679,Z679⟩,⟨(R u96 Z1654 96),Z5431,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2471 48),(R Z6112 u77 77),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3618,(R (R Z7128 u34 34) u98 98),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z162,Z3885,(R (R (R Z7578 u34 34) u89 89) u98 98),Z162⟩,⟨(R u85 (R Z1094 u81 81) 85),Z5108,(R u85 (R Z1094 u81 81) 85),(R u85 (R Z1094 u81 81) 85)⟩,⟨Z2004,(R Z5580 u127 127),Z2004,Z2004⟩,⟨Z2890,(R Z6432 u54 54),Z2890,Z2890⟩⟩,⟨⟨Z333,Z4746,Z333,Z333⟩,⟨Z1348,Z5253,Z1348,Z1348⟩,⟨(R Z2184 u98 98),Z5705,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z3156,(R Z6673 u54 54),Z3156,Z3156⟩⟩,⟨⟨(R Z507 u66 66),(R Z4875 u127 127),(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u96 Z1546 96),Z5359,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2348,Z5841,Z2348,Z2348⟩,⟨Z3434,(R Z6903 u18 18),Z3434,Z3434⟩⟩,⟨⟨Z739,Z4981,Z739,Z739⟩,⟨Z1796,(R Z5453 u127 127),Z1796,Z1796⟩,⟨(R u113 Z2511 113),Z6156,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3672,(R Z7208 u18 18),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4128,(R (R (R (R Z7692 u34 34) u54 54) u89 89) u98 98),(R u1 Z199 1)⟩,⟨Z1134,Z5135,Z1134,Z1134⟩,⟨Z2028,Z5603,Z2028,Z2028⟩,⟨(R Z2993 u114 114),(R Z6532 u89 89),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z354,Z4778,Z354,Z354⟩,⟨Z1395,(R Z5284 u127 127),Z1395,Z1395⟩,⟨(R u75 Z2231 75),Z5741,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3206,(R Z6717 u18 18),Z3206,Z3206⟩⟩,⟨⟨(R u75 Z558 75),Z4916,(R u75 Z558 75),(R u75 Z558 75)⟩,⟨(R u32 Z1578 32),Z5382,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2386 112),(R Z5872 u127 127),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3463,(R (R Z6993 u34 34) u98 98),Z3463,Z3463⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5007,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1865 u98 98) u116 116),Z5475,(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨(R u52 (R u50 Z2641 50) 52),(R Z6298 u77 77),(R u52 (R u50 Z2641 50) 52),(R u52 (R u50 Z2641 50) 52)⟩,⟨Z3715,(R (R Z7403 u18 18) u77 77),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3830,(R Z7488 u77 77),(R u65 Z32 65)⟩,⟨(R Z985 u81 81),Z5059,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1923,Z5525,Z1923,Z1923⟩,⟨Z2776,(R (R Z6357 u18 18) u89 89),Z2776,Z2776⟩⟩,⟨⟨Z268,(R Z4468 u127 127),(R (R Z7753 u34 34) u98 98),Z268⟩,⟨Z1199,Z5172,Z1199,Z1199⟩,⟨(R u112 Z2074 112),Z5656,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z3048 u127 127),(R (R (R Z6560 u34 34) u58 58) u98 98),(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨Z405,Z4814,Z405,Z405⟩,⟨(R u96 Z1446 96),Z5318,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2281 112),Z5777,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3321,(R Z6798 u18 18),Z3321,Z3321⟩⟩,⟨⟨Z621,Z4939,Z621,Z621⟩,⟨(R u32 Z1642 32),Z5413,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2434 112),Z6052,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3564,(R (R Z7090 u18 18) u54 54),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3873,(R Z7532 u18 18),(R u75 (R u65 Z125 65) 75)⟩,⟨(R Z1039 u116 116),(R Z5087 u127 127),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R Z1976 u98 98),Z5559,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2819,(R Z6400 u18 18),Z2819,Z2819⟩⟩,⟨⟨(R Z299 u66 66),Z4734,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1242 96),Z5217,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2136,Z5687,Z2136,Z2136⟩,⟨Z3121,Z6604,Z3121,Z3121⟩⟩,⟨⟨Z475,Z4840,Z475,Z475⟩,⟨(R (R Z1515 u77 77) u89 89),Z5342,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨Z2327,Z5824,Z2327,Z2327⟩,⟨Z3375,Z6859,Z3375,Z3375⟩⟩,⟨⟨Z693,Z4960,Z693,Z693⟩,⟨(R u96 Z1658 96),Z5435,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2475 112),Z6120,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3644,(R (R Z7133 u34 34) u98 98),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z177,Z3988,(R (R Z7590 u34 34) u98 98),Z177⟩,⟨(R (R Z1119 u21 21) u54 54),Z5118,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨Z2015,(R Z5586 u127 127),Z2015,Z2015⟩,⟨(R u113 Z2924 113),Z6444,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z340,(R Z4750 u127 127),Z340,Z340⟩,⟨Z1352,Z5261,Z1352,Z1352⟩,⟨Z2191,Z5713,Z2191,Z2191⟩,⟨(R (R Z3180 u54 54) u58 58),(R Z6685 u54 54),(R (R Z3180 u54 54) u58 58),(R (R Z3180 u54 54) u58 58)⟩⟩,⟨⟨(R u75 Z539 75),Z4892,(R u75 Z539 75),(R u75 Z539 75)⟩,⟨(R u96 Z1556 96),Z5365,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2352 48),Z5857,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3445,(R Z6933 u77 77),Z3445,Z3445⟩⟩,⟨⟨(R Z747 u11 11),Z4985,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨Z1801,Z5457,Z1801,Z1801⟩,⟨(R u113 Z2516 113),Z6182,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3684,(R (R Z7217 u34 34) u98 98),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4172,(R (R (R Z7696 u34 34) u89 89) u98 98),(R u1 Z212 1)⟩,⟨Z1147,Z5141,Z1147,Z1147⟩,⟨(R u48 Z2035 48),Z5610,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2998 u114 114),(R (R Z6536 u34 34) u98 98),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z360,Z4786,Z360,Z360⟩,⟨(R u75 Z1406 75),(R Z5291 u127 127),(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u48 Z2243 48),Z5745,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3222,(R Z6734 u18 18),Z3222,Z3222⟩⟩,⟨⟨(R u75 Z562 75),Z4921,(R u75 Z562 75),(R u75 Z562 75)⟩,⟨(R u32 Z1582 32),(R Z5389 u127 127),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2390 112),Z5962,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3500,(R (R (R Z6998 u34 34) u58 58) u98 98),Z3500,Z3500⟩⟩,⟨⟨Z920,Z5014,Z920,Z920⟩,⟨(R Z1869 u116 116),Z5483,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u52 Z2646 52),(R (R (R Z6311 u34 34) u77 77) u98 98),(R u52 Z2646 52),(R u52 Z2646 52)⟩,⟨Z3739,(R (R (R Z7413 u34 34) u77 77) u98 98),Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3760,(R (R (R Z7445 u34 34) u77 77) u98 98),(R u1 Z4 1)⟩,⟨Z936,(R Z5028 u127 127),Z936,Z936⟩,⟨(R (R Z1896 u33 33) u53 53),Z5497,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u113 Z2713 113),(R Z6320 u77 77),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4268,(R (R (R Z7738 u34 34) u58 58) u98 98),(R u65 Z233 65)⟩,⟨(R u85 Z1177 85),(R Z5147 u127 127),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u48 Z2047 48),Z5619,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3018,(R (R Z6544 u34 34) u98 98),Z3018,Z3018⟩⟩,⟨⟨Z377,Z4793,Z377,Z377⟩,⟨(R u32 Z1419 32),Z5303,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2254 48),(R Z5752 u127 127),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3236,(R Z6743 u54 54),Z3236,Z3236⟩⟩,⟨⟨(R Z588 u11 11),Z4928,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u96 Z1604 96),Z5395,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2405 48),(R (R Z5990 u34 34) u98 98),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3510,(R Z7030 u54 54),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z88,Z3858,(R (R (R Z7519 u18 18) u58 58) u89 89),Z88⟩,⟨(R u52 Z999 52),Z5067,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z1953,Z5540,Z1953,Z1953⟩,⟨(R Z2785 u114 114),(R (R (R Z6364 u18 18) u34 34) u98 98),(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨Z281,Z4568,(R (R (R Z7763 u34 34) u58 58) u98 98),Z281⟩,⟨(R u32 Z1210 32),Z5183,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R Z2107 u33 33) u57 57),Z5665,(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,⟨Z3081,(R (R Z6568 u34 34) u98 98),Z3081,Z3081⟩⟩,⟨⟨(R u1 Z423 1),Z4820,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u96 Z1457 96),Z5327,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2304,(R Z5785 u127 127),Z2304,Z2304⟩,⟨Z3326,(R (R Z6808 u34 34) u98 98),Z3326,Z3326⟩⟩,⟨⟨Z640,Z4945,Z640,Z640⟩,⟨(R u96 Z1647 96),Z5418,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2461 48),Z6076,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3579,Z7098,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3878,(R Z7544 u18 18),(R u65 Z130 65)⟩,⟨(R u85 Z1076 85),Z5093,(R u85 Z1076 85),(R u85 Z1076 85)⟩,⟨Z1991,Z5564,Z1991,Z1991⟩,⟨(R Z2835 u127 127),(R (R Z6412 u34 34) u98 98),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z310,Z4739,Z310,Z310⟩,⟨(R (R Z1278 u17 17) u57 57),Z5230,(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,⟨Z2165,(R Z5697 u127 127),Z2165,Z2165⟩,⟨Z3138,Z6624,Z3138,Z3138⟩⟩,⟨⟨Z488,Z4854,Z488,Z488⟩,⟨(R u32 Z1523 32),Z5347,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2338,Z5829,Z2338,Z2338⟩,⟨Z3394,(R Z6886 u77 77),Z3394,Z3394⟩⟩,⟨⟨(R Z718 u77 77),Z4969,(R Z718 u77 77),(R Z718 u77 77)⟩,⟨Z1770,Z5440,Z1770,Z1770⟩,⟨(R u112 Z2480 112),(R (R Z6132 u34 34) u98 98),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3654,(R (R Z7191 u77 77) u89 89),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4060,(R (R Z7596 u34 34) u98 98),(R Z188 u66 66)⟩,⟨(R u85 Z1126 85),(R Z5126 u127 127),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z2020,Z5592,Z2020,Z2020⟩,⟨Z2973,(R Z6504 u89 89),Z2973,Z2973⟩⟩,⟨⟨Z347,Z4758,Z347,Z347⟩,⟨Z1360,Z5266,Z1360,Z1360⟩,⟨(R Z2214 u11 11),Z5729,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3190,Z6697,Z3190,Z3190⟩⟩,⟨⟨(R u75 Z545 75),Z4906,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u96 Z1561 96),Z5374,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2363 48),Z5864,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3452,(R Z6952 u18 18),Z3452,Z3452⟩⟩,⟨⟨(R u75 Z769 75),Z4994,(R u75 Z769 75),(R u75 Z769 75)⟩,⟨Z1817,Z5465,Z1817,Z1817⟩,⟨(R u113 Z2614 113),Z6208,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3703,(R (R Z7250 u34 34) u98 98),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3764,(R (R (R (R Z7450 u34 34) u58 58) u77 77) u98 98),(R u1 Z12 1)⟩,⟨(R (R Z960 u17 17) u51 51),(R Z5041 u127 127),(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨Z1906,Z5511,Z1906,Z1906⟩,⟨(R u113 (R u85 Z2720 85) 113),(R (R Z6332 u54 54) u77 77),(R u113 (R u85 Z2720 85) 113),(R u113 (R u85 Z2720 85) 113)⟩⟩,⟨⟨Z251,Z4320,(R (R (R Z7745 u34 34) u58 58) u98 98),Z251⟩,⟨(R u85 Z1186 85),Z5152,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u112 Z2061 112),(R Z5637 u127 127),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3029,(R (R (R Z6552 u34 34) u54 54) u98 98),Z3029,Z3029⟩⟩,⟨⟨Z382,Z4801,Z382,Z382⟩,⟨(R u32 Z1426 32),(R Z5309 u127 127),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2261 48),Z5764,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z6750 u18 18),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u75 Z594 75),Z4932,(R u75 Z594 75),(R u75 Z594 75)⟩,⟨(R u32 Z1628 32),(R Z5402 u127 127),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2409 48),Z6024,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3533,(R (R Z7043 u34 34) u98 98),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3864,(R (R (R Z7523 u18 18) u34 34) u98 98),(R u1 Z100 1)⟩,⟨Z1017,Z5071,Z1017,Z1017⟩,⟨Z1960,Z5544,Z1960,Z1960⟩,⟨Z2796,(R Z6372 u18 18),Z2796,Z2796⟩⟩,⟨⟨Z288,Z4604,Z7772,Z288⟩,⟨(R u32 Z1221 32),(R Z5189 u127 127),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2116,Z5669,Z2116,Z2116⟩,⟨Z3101,(R Z6581 u54 54),Z3101,Z3101⟩⟩,⟨⟨(R u65 Z441 65),Z4826,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1476,Z5332,Z1476,Z1476⟩,⟨Z2312,Z5797,Z2312,Z2312⟩,⟨Z3333,(R (R Z6841 u34 34) u98 98),Z3333,Z3333⟩⟩,⟨⟨Z676,Z4953,Z676,Z676⟩,⟨(R u96 Z1651 96),Z5423,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2466 48),Z6100,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3615,(R Z7121 u89 89),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z159,Z3882,(R (R Z7561 u18 18) u58 58),Z159⟩,⟨(R u85 (R Z1090 u81 81) 85),(R Z5101 u127 127),(R u85 (R Z1090 u81 81) 85),(R u85 (R Z1090 u81 81) 85)⟩,⟨Z1999,Z5573,Z1999,Z1999⟩,⟨Z2870,Z6422,Z2870,Z2870⟩⟩,⟨⟨Z323,Z4743,Z323,Z323⟩,⟨(R Z1328 u18 18),Z5242,(R Z1328 u18 18),(R Z1328 u18 18)⟩,⟨Z2172,(R Z5701 u127 127),Z2172,Z2172⟩,⟨(R Z3153 u127 127),Z6640,(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩,⟨⟨Z498,Z4862,Z498,Z498⟩,⟨(R u32 Z1533 32),Z5354,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R Z2345 u77 77),(R Z5834 u127 127),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3412,Z6893,Z3412,Z3412⟩⟩,⟨⟨Z723,(R Z4978 u127 127),Z723,Z723⟩,⟨(R (R Z1788 u33 33) u51 51),Z5447,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u112 Z2484 112),(R Z6149 u54 54),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3666,(R (R Z7204 u18 18) u89 89),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4096,(R (R (R Z7688 u34 34) u89 89) u98 98),(R Z193 u66 66)⟩,⟨(R u85 Z1130 85),Z5131,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z2025,Z5600,Z2025,Z2025⟩,⟨Z2985,(R Z6520 u89 89),Z2985,Z2985⟩⟩,⟨⟨Z351,Z4768,Z351,Z351⟩,⟨(R Z1383 u11 11),Z5272,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨(R u75 Z2225 75),Z5733,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3201,(R Z6708 u58 58),Z3201,Z3201⟩⟩,⟨⟨(R u75 Z550 75),Z4912,(R u75 Z550 75),(R u75 Z550 75)⟩,⟨(R u32 Z1575 32),Z5378,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2377 112),Z5869,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3458,(R (R Z6961 u34 34) u98 98),Z3458,Z3458⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z5001 u127 127),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1840 u34 34),(R Z5472 u127 127),(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R Z2626 u116 116),Z6230,(R Z2626 u116 116),(R Z2626 u116 116)⟩,⟨Z3708,(R (R Z7255 u34 34) u98 98),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3823,(R Z7472 u77 77),(R u65 Z27 65)⟩,⟨Z971,(R Z5056 u127 127),Z971,Z971⟩,⟨Z1919,(R Z5520 u127 127),Z1919,Z1919⟩,⟨Z2762,(R Z6348 u77 77),Z2762,Z2762⟩⟩,⟨⟨Z262,Z4436,(R (R Z7750 u34 34) u98 98),Z262⟩,⟨(R u85 Z1190 85),(R Z5164 u127 127),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u112 Z2070 112),(R Z5649 u127 127),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3045,(R (R Z6556 u34 34) u98 98),Z3045,Z3045⟩⟩,⟨⟨Z401,Z4807,Z401,Z401⟩,⟨(R u96 Z1440 96),Z5314,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2275 112),Z5768,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R (R Z6783 u34 34) u77 77) u98 98),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z617,(R Z4936 u127 127),Z617,Z617⟩,⟨(R u32 Z1637 32),(R Z5407 u127 127),(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2429 112),(R Z6042 u77 77),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3559,(R Z7081 u77 77),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3870,(R (R (R (R Z7528 u18 18) u34 34) u58 58) u98 98),(R u75 (R u65 Z116 65) 75)⟩,⟨Z1029,Z5079,Z1029,Z1029⟩,⟨(R Z1973 u98 98),(R Z5550 u127 127),(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R (R Z2809 u51 51) u53 53),(R (R Z6392 u18 18) u58 58),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨(R Z295 u66 66),(R Z4720 u127 127),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u96 Z1236 96),Z5203,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2133,Z5681,Z2133,Z2133⟩,⟨Z3108,(R Z6592 u58 58),Z3108,Z3108⟩⟩,⟨⟨Z470,Z4832,Z470,Z470⟩,⟨(R Z1490 u21 21),Z5337,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2318,(R Z5816 u127 127),Z2318,Z2318⟩,⟨Z3341,(R (R Z6846 u34 34) u98 98),Z3341,Z3341⟩⟩,⟨⟨Z681,Z4957,Z681,Z681⟩,⟨(R u96 Z1655 96),Z5432,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2472 112),(R Z6113 u18 18),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3619,(R (R Z7129 u34 34) u98 98),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z164,Z3886,(R Z7581 u89 89),Z164⟩,⟨Z1095,Z5109,Z1095,Z1095⟩,⟨Z2007,Z5581,Z2007,Z2007⟩,⟨(R Z2891 u116 116),Z6436,(R Z2891 u116 116),(R Z2891 u116 116)⟩⟩,⟨⟨Z334,Z4747,Z334,Z334⟩,⟨Z1349,Z5255,Z1349,Z1349⟩,⟨Z2185,(R Z5706 u127 127),Z2185,Z2185⟩,⟨(R Z3157 u127 127),(R Z6676 u54 54),(R Z3157 u127 127),(R Z3157 u127 127)⟩⟩,⟨⟨(R Z509 u66 66),Z4877,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u96 Z1547 96),Z5360,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2349 48),(R Z5842 u127 127),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3436,Z6904,Z3436,Z3436⟩⟩,⟨⟨Z740,Z4982,Z740,Z740⟩,⟨Z1797,Z5454,Z1797,Z1797⟩,⟨(R u113 Z2512 113),(R Z6160 u58 58),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3675,(R Z7211 u18 18),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4140,(R (R (R Z7693 u34 34) u89 89) u98 98),(R u1 Z201 1)⟩,⟨Z1138,(R Z5137 u127 127),Z1138,Z1138⟩,⟨Z2029,(R Z5607 u127 127),Z2029,Z2029⟩,⟨(R Z2994 u114 114),(R (R Z6533 u34 34) u98 98),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z356,Z4779,Z356,Z356⟩,⟨(R u75 Z1403 75),Z5286,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u75 Z2235 75),(R Z5742 u127 127),(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3207,Z6718,Z3207,Z3207⟩⟩,⟨⟨(R u75 Z559 75),Z4917,(R u75 Z559 75),(R u75 Z559 75)⟩,⟨(R u32 Z1579 32),Z5383,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2387 112),Z5954,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3464,(R (R Z6994 u34 34) u98 98),Z3464,Z3464⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z5011 u127 127),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1866 u98 98),Z5476,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u52 (R u50 Z2642 50) 52),(R Z6300 u77 77),(R u52 (R u50 Z2642 50) 52),(R u52 (R u50 Z2642 50) 52)⟩,⟨Z3719,(R (R Z7404 u18 18) u77 77),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z3852,(R (R (R Z7491 u18 18) u34 34) u98 98),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R Z986 u81 81),Z5060,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1924,Z5526,Z1924,Z1924⟩,⟨Z2780,(R (R Z6360 u18 18) u89 89),Z2780,Z2780⟩⟩,⟨⟨Z269,Z4536,(R (R (R Z7759 u34 34) u54 54) u98 98),Z269⟩,⟨Z1201,Z5173,Z1201,Z1201⟩,⟨(R u112 Z2076 112),Z5657,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z3050 u127 127),(R (R Z6561 u34 34) u98 98),(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨Z406,Z4816,Z406,Z406⟩,⟨(R u96 Z1450 96),Z5319,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2285 112),(R Z5778 u127 127),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3322,(R Z6799 u18 18),Z3322,Z3322⟩⟩,⟨⟨Z622,Z4940,Z622,Z622⟩,⟨(R u96 Z1643 96),(R Z5414 u127 127),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2436 112),(R (R Z6062 u34 34) u98 98),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3566,(R Z7091 u18 18),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3874,(R Z7539 u18 18),(R u65 Z126 65)⟩,⟨(R Z1040 u116 116),Z5088,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1977,Z5560,Z1977,Z1977⟩,⟨Z2820,(R Z6408 u89 89),Z2820,Z2820⟩⟩,⟨⟨Z300,Z4735,Z300,Z300⟩,⟨(R u96 Z1244 96),Z5224,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2143,(R Z5692 u127 127),Z2143,Z2143⟩,⟨(R (R Z3126 u53 53) u57 57),(R Z6609 u54 54),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z478,Z4842,Z478,Z478⟩,⟨Z1519,Z5343,Z1519,Z1519⟩,⟨Z2329,Z5825,Z2329,Z2329⟩,⟨Z3384,(R Z6864 u54 54),Z3384,Z3384⟩⟩,⟨⟨Z694,(R Z4965 u127 127),Z694,Z694⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5436,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2476 112),(R Z6128 u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3645,(R (R (R Z7134 u34 34) u58 58) u98 98),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z184,Z4012,(R (R (R Z7592 u34 34) u54 54) u98 98),Z184⟩,⟨(R (R Z1121 u18 18) u54 54),Z5119,(R (R Z1121 u18 18) u54 54),(R (R Z1121 u18 18) u54 54)⟩,⟨Z2016,Z5587,Z2016,Z2016⟩,⟨(R u113 Z2927 113),Z6448,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z341,Z4751,Z341,Z341⟩,⟨Z1353,Z5262,Z1353,Z1353⟩,⟨Z2192,Z5714,Z2192,Z2192⟩,⟨(R Z3181 u58 58),(R Z6686 u54 54),(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨(R u75 Z541 75),(R Z4900 u127 127),(R u75 Z541 75),(R u75 Z541 75)⟩,⟨(R u96 Z1557 96),Z5368,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2359 48),(R Z5859 u127 127),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3446,(R (R (R Z6936 u34 34) u77 77) u98 98),Z3446,Z3446⟩⟩,⟨⟨Z748,(R Z4990 u127 127),Z748,Z748⟩,⟨Z1808,Z5458,Z1808,Z1808⟩,⟨(R u113 Z2518 113),Z6184,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3688,(R (R (R Z7238 u34 34) u89 89) u98 98),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4204,(R Z7716 u89 89),(R u65 Z221 65)⟩,⟨Z1148,Z5143,Z1148,Z1148⟩,⟨(R u48 Z2038 48),Z5611,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2999,(R (R Z6538 u34 34) u98 98),Z2999,Z2999⟩⟩,⟨⟨Z366,Z4789,Z366,Z366⟩,⟨(R Z1408 u89 89),Z5292,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u48 Z2247 48),(R Z5746 u127 127),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3226,(R Z6737 u89 89),Z3226,Z3226⟩⟩,⟨⟨(R u75 Z563 75),Z4922,(R u75 Z563 75),(R u75 Z563 75)⟩,⟨(R u96 Z1599 96),Z5390,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2401,Z5963,Z2401,Z2401⟩,⟨Z3501,(R (R Z6999 u34 34) u98 98),Z3501,Z3501⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5015,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R (R Z1870 u98 98) u116 116),Z5488,(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,⟨(R u52 Z2647 52),(R (R (R Z6312 u34 34) u77 77) u98 98),(R u52 Z2647 52),(R u52 Z2647 52)⟩,⟨Z3741,(R Z7416 u77 77),Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3761,(R (R (R Z7446 u34 34) u77 77) u98 98),(R u1 Z5 1)⟩,⟨Z941,Z5030,Z941,Z941⟩,⟨(R (R Z1897 u33 33) u53 53),(R Z5498 u127 127),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u113 (R u85 Z2714 85) 113),(R Z6322 u77 77),(R u113 (R u85 Z2714 85) 113),(R u113 (R u85 Z2714 85) 113)⟩⟩,⟨⟨(R u85 (R u65 Z239 65) 85),Z4276,(R (R Z7741 u34 34) u98 98),(R u85 (R u65 Z239 65) 85)⟩,⟨(R u85 Z1178 85),Z5148,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u48 Z2048 48),(R Z5624 u127 127),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R (R Z6549 u34 34) u54 54) u98 98),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z378,(R Z4798 u127 127),Z378,Z378⟩,⟨(R u32 Z1420 32),Z5304,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2255 48),Z5754,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3264,Z6744,Z3264,Z3264⟩⟩,⟨⟨(R Z590 u11 11),Z4929,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u96 Z1606 96),(R Z5396 u127 127),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2406 48),(R (R Z5991 u34 34) u98 98),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3528,(R Z7038 u77 77),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3859,(R (R Z7520 u18 18) u89 89),(R u1 Z89 1)⟩,⟨(R u52 Z1008 52),Z5068,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨Z1954,(R Z5541 u127 127),Z1954,Z1954⟩,⟨(R Z2786 u114 114),(R Z6365 u18 18),(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z282,Z4572,(R (R Z7764 u34 34) u98 98),Z282⟩,⟨(R u32 Z1212 32),Z5184,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R Z2108 u33 33) u57 57),Z5666,(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,⟨Z3082,Z6572,Z3082,Z3082⟩⟩,⟨⟨(R u1 Z424 1),Z4821,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u96 Z1458 96),Z5328,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2305,(R Z5787 u127 127),Z2305,Z2305⟩,⟨Z3327,(R (R (R Z6829 u34 34) u89 89) u98 98),Z3327,Z3327⟩⟩,⟨⟨Z643,Z4946,Z643,Z643⟩,⟨(R u96 Z1648 96),Z5419,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2463 48),(R Z6084 u54 54),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3596,Z7099,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z141,Z3879,(R Z7545 u18 18),Z141⟩,⟨(R u85 Z1077 85),Z5095,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1993,(R Z5565 u127 127),Z1993,Z1993⟩,⟨(R Z2837 u127 127),Z6416,(R Z2837 u127 127),(R Z2837 u127 127)⟩⟩,⟨⟨Z318,Z4740,Z318,Z318⟩,⟨(R (R Z1279 u17 17) u57 57),Z5231,(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,⟨Z2166,Z5698,Z2166,Z2166⟩,⟨Z3139,Z6625,Z3139,Z3139⟩⟩,⟨⟨Z491,Z4859,Z491,Z491⟩,⟨(R u32 Z1530 32),(R Z5351 u127 127),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2342,Z5830,Z2342,Z2342⟩,⟨Z3395,(R Z6887 u18 18),Z3395,Z3395⟩⟩,⟨⟨(R Z719 u77 77),Z4970,(R Z719 u77 77),(R Z719 u77 77)⟩,⟨Z1774,(R Z5442 u127 127),Z1774,Z1774⟩,⟨(R u112 Z2481 112),Z6136,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3656,(R (R (R Z7192 u34 34) u77 77) u98 98),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4084,Z7597,(R Z189 u66 66)⟩,⟨(R u85 Z1127 85),Z5127,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2022,(R Z5597 u127 127),Z2022,Z2022⟩,⟨Z2978,(R Z6508 u89 89),Z2978,Z2978⟩⟩,⟨⟨Z348,Z4760,Z348,Z348⟩,⟨Z1362,(R Z5267 u127 127),Z1362,Z1362⟩,⟨(R u75 Z2219 75),Z5730,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3191,Z6700,Z3191,Z3191⟩⟩,⟨⟨(R u75 Z546 75),Z4907,(R u75 Z546 75),(R u75 Z546 75)⟩,⟨Z1572,Z5375,Z1572,Z1572⟩,⟨(R u48 Z2364 48),(R Z5865 u127 127),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3454,(R Z6955 u18 18),Z3454,Z3454⟩⟩,⟨⟨(R Z774 u77 77),Z4995,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1818,Z5466,Z1818,Z1818⟩,⟨(R u113 Z2615 113),(R Z6216 u54 54),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3704,(R (R (R Z7252 u34 34) u54 54) u98 98),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3820,(R (R (R Z7451 u34 34) u77 77) u98 98),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R Z962 u17 17) u51 51),Z5045,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨Z1911,Z5512,Z1911,Z1911⟩,⟨(R u113 Z2724 113),(R Z6336 u77 77),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z256,Z4332,(R (R Z7746 u34 34) u98 98),Z256⟩,⟨(R u85 Z1187 85),(R Z5156 u127 127),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u112 Z2064 112),Z5638,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3033,(R (R Z6553 u34 34) u98 98),Z3033,Z3033⟩⟩,⟨⟨Z385,Z4803,Z385,Z385⟩,⟨(R u32 Z1430 32),(R Z5311 u127 127),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2269 112),Z5765,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z6751,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u75 Z595 75),Z4933,(R u75 Z595 75),(R u75 Z595 75)⟩,⟨(R u32 Z1629 32),Z5403,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2410 48),Z6028,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3543,(R (R Z7068 u18 18) u77 77),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3866,(R (R (R Z7524 u18 18) u34 34) u98 98),(R u1 Z101 1)⟩,⟨Z1018,(R Z5072 u127 127),Z1018,Z1018⟩,⟨Z1966,Z5545,Z1966,Z1966⟩,⟨Z2797,(R Z6373 u18 18),Z2797,Z2797⟩⟩,⟨⟨Z289,Z4632,(R (R Z7843 u54 54) u58 58),Z289⟩,⟨(R u96 Z1229 96),(R Z5191 u127 127),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2121,(R Z5671 u127 127),Z2121,Z2121⟩,⟨(R Z3103 u116 116),(R Z6582 u54 54),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z4828,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,⟨Z1478,Z5333,Z1478,Z1478⟩,⟨Z2313,(R Z5801 u127 127),Z2313,Z2313⟩,⟨Z3335,(R (R (R Z6843 u34 34) u54 54) u98 98),Z3335,Z3335⟩⟩,⟨⟨Z677,Z4954,Z677,Z677⟩,⟨(R u96 Z1652 96),Z5424,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2467 48),Z6102,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3616,(R Z7126 u89 89),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z160,Z3883,(R Z7563 u18 18),Z160⟩,⟨(R u85 (R Z1091 u81 81) 85),Z5102,(R u85 (R Z1091 u81 81) 85),(R u85 (R Z1091 u81 81) 85)⟩,⟨Z2001,Z5574,Z2001,Z2001⟩,⟨(R Z2887 u116 116),Z6424,(R Z2887 u116 116),(R Z2887 u116 116)⟩⟩,⟨⟨Z326,Z4744,Z326,Z326⟩,⟨(R (R Z1333 u18 18) u58 58),Z5247,(R (R Z1333 u18 18) u58 58),(R (R Z1333 u18 18) u58 58)⟩,⟨Z2178,Z5702,Z2178,Z2178⟩,⟨(R Z3154 u127 127),Z6648,(R Z3154 u127 127),(R Z3154 u127 127)⟩⟩,⟨⟨Z501,Z4865,Z501,Z501⟩,⟨(R u32 Z1534 32),Z5356,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R Z2346 u77 77),(R Z5836 u127 127),(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3432,(R Z6896 u54 54),Z3432,Z3432⟩⟩,⟨⟨Z724,Z4979,Z724,Z724⟩,⟨(R (R Z1789 u33 33) u51 51),Z5448,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u112 Z2485 112),(R Z6152 u54 54),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3668,(R (R (R Z7205 u18 18) u34 34) u98 98),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z194,Z4104,(R (R (R Z7689 u34 34) u89 89) u98 98),Z194⟩,⟨(R u85 Z1131 85),Z5132,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z2026,Z5601,Z2026,Z2026⟩,⟨Z2988,(R (R Z6524 u58 58) u89 89),Z2988,Z2988⟩⟩,⟨⟨Z352,Z4773,Z352,Z352⟩,⟨(R Z1385 u11 11),Z5274,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R u75 Z2228 75),(R Z5737 u127 127),(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3202,Z6712,Z3202,Z3202⟩⟩,⟨⟨(R u75 Z551 75),Z4913,(R u75 Z551 75),(R u75 Z551 75)⟩,⟨(R u32 Z1576 32),Z5379,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2378 112),(R Z5870 u127 127),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3460,(R (R (R Z6982 u34 34) u89 89) u98 98),Z3460,Z3460⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5005,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1851,Z5473,Z1851,Z1851⟩,⟨(R u52 (R u50 Z2639 50) 52),Z6232,(R u52 (R u50 Z2639 50) 52),(R u52 (R u50 Z2639 50) 52)⟩,⟨Z3710,(R (R Z7256 u34 34) u98 98),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3824,(R (R (R Z7480 u54 54) u58 58) u77 77),(R u65 Z28 65)⟩,⟨Z980,Z5057,Z980,Z980⟩,⟨Z1920,Z5522,Z1920,Z1920⟩,⟨Z2774,(R Z6349 u18 18),Z2774,Z2774⟩⟩,⟨⟨Z263,Z4444,(R (R (R Z7751 u34 34) u58 58) u98 98),Z263⟩,⟨Z1192,Z5166,Z1192,Z1192⟩,⟨(R u112 Z2071 112),Z5653,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z3046 u127 127),(R (R (R Z6557 u34 34) u58 58) u98 98),(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨Z403,(R Z4812 u127 127),Z403,Z403⟩,⟨(R u96 Z1444 96),Z5315,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2279 112),(R Z5773 u127 127),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3319,(R (R Z6788 u54 54) u77 77),Z3319,Z3319⟩⟩,⟨⟨Z619,Z4937,Z619,Z619⟩,⟨(R u32 Z1639 32),Z5408,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2431 112),(R Z6044 u77 77),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3560,(R (R (R Z7085 u18 18) u34 34) u98 98),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3871,(R (R (R Z7529 u18 18) u34 34) u98 98),(R u65 Z117 65)⟩,⟨(R Z1037 u116 116),Z5081,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1974,Z5552,Z1974,Z1974⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z6397 u18 18),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨(R Z296 u66 66),(R Z4732 u127 127),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u96 Z1238 96),Z5209,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2134,Z5682,Z2134,Z2134⟩,⟨Z3109,Z6596,Z3109,Z3109⟩⟩,⟨⟨Z471,(R Z4837 u127 127),Z471,Z471⟩,⟨(R u85 Z1501 85),(R Z5339 u127 127),(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2319,Z5817,Z2319,Z2319⟩,⟨Z3352,(R (R Z6847 u34 34) u98 98),Z3352,Z3352⟩⟩,⟨⟨Z688,Z4958,Z688,Z688⟩,⟨(R u96 Z1656 96),Z5433,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2473 112),(R Z6116 u18 18),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3620,(R (R Z7130 u34 34) u98 98),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z172,Z3976,(R (R Z7588 u34 34) u98 98),Z172⟩,⟨(R (R Z1116 u18 18) u21 21),Z5116,(R (R Z1116 u18 18) u21 21),(R (R Z1116 u18 18) u21 21)⟩,⟨Z2009,(R Z5583 u127 127),Z2009,Z2009⟩,⟨(R Z2892 u116 116),(R Z6438 u58 58),(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨Z335,Z4748,Z335,Z335⟩,⟨Z1350,Z5259,Z1350,Z1350⟩,⟨(R Z2188 u98 98),Z5711,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z3158,(R (R Z6680 u54 54) u58 58),Z3158,Z3158⟩⟩,⟨⟨(R Z510 u66 66),Z4878,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u96 Z1548 96),(R Z5362 u127 127),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2350 48),Z5855,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3437,(R (R Z6907 u34 34) u98 98),Z3437,Z3437⟩⟩,⟨⟨(R Z745 u11 11),Z4983,(R Z745 u11 11),(R Z745 u11 11)⟩,⟨Z1798,Z5455,Z1798,Z1798⟩,⟨(R u113 Z2513 113),Z6164,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3677,(R Z7213 u18 18),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4152,(R (R (R (R Z7694 u34 34) u58 58) u89 89) u98 98),(R u1 Z205 1)⟩,⟨Z1139,Z5138,Z1139,Z1139⟩,⟨Z2030,Z5608,Z2030,Z2030⟩,⟨(R Z2996 u114 114),(R (R Z6534 u34 34) u98 98),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z357,Z4784,Z357,Z357⟩,⟨Z1404,Z5287,Z1404,Z1404⟩,⟨Z2236,Z5743,Z2236,Z2236⟩,⟨Z3208,(R (R Z6721 u34 34) u98 98),Z3208,Z3208⟩⟩,⟨⟨(R u75 Z560 75),Z4918,(R u75 Z560 75),(R u75 Z560 75)⟩,⟨(R u32 Z1580 32),Z5384,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2388 112),Z5956,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3465,(R (R (R Z6996 u34 34) u54 54) u98 98),Z3465,Z3465⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5012,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1867 u98 98) u116 116),(R Z5480 u127 127),(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨(R u52 (R u50 Z2644 50) 52),(R (R Z6308 u77 77) u89 89),(R u52 (R u50 Z2644 50) 52),(R u52 (R u50 Z2644 50) 52)⟩,⟨Z3733,(R (R Z7410 u18 18) u77 77),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3854,(R Z7492 u18 18),(R u1 Z36 1)⟩,⟨(R Z988 u81 81),Z5062,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R Z1945 u34 34) u54 54),Z5529,(R (R Z1945 u34 34) u54 54),(R (R Z1945 u34 34) u54 54)⟩,⟨(R Z2781 u114 114),(R (R (R Z6361 u18 18) u34 34) u98 98),(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨Z272,Z4556,(R (R (R (R Z7760 u34 34) u54 54) u58 58) u98 98),Z272⟩,⟨(R u32 Z1203 32),(R Z5177 u127 127),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2079,Z5658,Z2079,Z2079⟩,⟨(R Z3051 u127 127),(R (R Z6562 u34 34) u98 98),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u1 Z411 1),Z4817,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u96 Z1451 96),Z5320,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2286 112),Z5779,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3323,(R Z6802 u18 18),Z3323,Z3323⟩⟩,⟨⟨Z628,Z4942,Z628,Z628⟩,⟨(R u96 Z1644 96),Z5415,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2456 48),(R (R Z6063 u34 34) u98 98),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3572,(R Z7093 u18 18),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3875,(R (R Z7541 u18 18) u54 54),(R u65 Z127 65)⟩,⟨(R Z1041 u116 116),Z5089,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1984,Z5561,Z1984,Z1984⟩,⟨Z2823,(R (R Z6409 u34 34) u98 98),Z2823,Z2823⟩⟩,⟨⟨Z307,Z4736,Z307,Z307⟩,⟨(R u96 Z1245 96),Z5225,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2158 u34 34),Z5693,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z6612 u54 54),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z479,Z4843,Z479,Z479⟩,⟨(R u32 Z1520 32),Z5344,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2332,Z5826,Z2332,Z2332⟩,⟨Z3385,(R Z6874 u54 54),Z3385,Z3385⟩⟩,⟨⟨Z695,Z4966,Z695,Z695⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5437,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2477 112),(R (R Z6129 u34 34) u98 98),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3647,(R (R Z7135 u34 34) u98 98),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z185,Z4016,(R (R Z7593 u34 34) u98 98),Z185⟩,⟨(R u85 Z1122 85),Z5120,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z2017,Z5588,Z2017,Z2017⟩,⟨(R u113 Z2930 113),(R (R (R Z6494 u34 34) u89 89) u98 98),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z344,Z4755,Z344,Z344⟩,⟨(R Z1354 u89 89),Z5263,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2200,Z5719,Z2200,Z2200⟩,⟨(R Z3182 u54 54),(R Z6688 u54 54),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R u75 Z542 75),(R Z4903 u127 127),(R u75 Z542 75),(R u75 Z542 75)⟩,⟨(R u96 Z1558 96),Z5369,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2360 48),(R Z5861 u127 127),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3447,(R (R Z6941 u54 54) u77 77),Z3447,Z3447⟩⟩,⟨⟨(R Z749 u11 11),Z4991,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1813,Z5459,Z1813,Z1813⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u114 114),(R Z6190 u89 89),(R (R u113 (R Z2521 u81 81) 113) u114 114),(R (R u113 (R Z2521 u81 81) 113) u114 114)⟩,⟨Z3697,(R Z7241 u89 89),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u85 (R u65 Z226 65) 85),Z4216,(R (R Z7733 u34 34) u98 98),(R u85 (R u65 Z226 65) 85)⟩,⟨Z1167,Z5144,Z1167,Z1167⟩,⟨(R u48 Z2039 48),(R Z5616 u127 127),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3005,(R (R Z6540 u34 34) u98 98),Z3005,Z3005⟩⟩,⟨⟨Z372,Z4790,Z372,Z372⟩,⟨Z1413,Z5293,Z1413,Z1413⟩,⟨(R u48 Z2248 48),Z5747,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3232,(R (R Z6738 u34 34) u98 98),Z3232,Z3232⟩⟩,⟨⟨(R u75 Z564 75),Z4923,(R u75 Z564 75),(R u75 Z564 75)⟩,⟨(R u96 Z1600 96),Z5391,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2402 48),(R Z5970 u77 77),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3503,(R (R Z7000 u34 34) u98 98),Z3503,Z3503⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5016,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z1871,Z5489,Z1871,Z1871⟩,⟨(R u52 Z2648 52),(R Z6314 u77 77),(R u52 Z2648 52),(R u52 Z2648 52)⟩,⟨Z3756,(R (R (R (R Z7434 u34 34) u77 77) u89 89) u98 98),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3762,(R (R (R (R Z7448 u34 34) u54 54) u77 77) u98 98),(R u1 Z8 1)⟩,⟨(R (R Z958 u17 17) u51 51),(R Z5035 u127 127),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1899,(R Z5502 u127 127),Z1899,Z1899⟩,⟨(R u113 Z2718 113),(R Z6324 u77 77),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z247,Z4288,(R (R (R Z7743 u34 34) u54 54) u98 98),Z247⟩,⟨Z1181,Z5150,Z1181,Z1181⟩,⟨(R u48 Z2050 48),Z5625,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R (R Z6550 u34 34) u54 54) u98 98),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z379,Z4799,Z379,Z379⟩,⟨(R u32 Z1424 32),Z5305,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2259 48),(R Z5760 u127 127),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6746,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z591,Z4930,Z591,Z591⟩,⟨(R Z1624 u127 127),Z5397,(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨(R u48 Z2407 48),(R (R Z5992 u34 34) u98 98),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3530,(R Z7039 u18 18),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3861,(R (R Z7521 u18 18) u89 89),(R u1 Z91 1)⟩,⟨(R Z1010 u18 18),Z5069,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨Z1958,Z5542,Z1958,Z1958⟩,⟨Z2787,(R Z6368 u18 18),Z2787,Z2787⟩⟩,⟨⟨Z283,(R Z4588 u127 127),(R (R Z7765 u34 34) u98 98),Z283⟩,⟨(R u32 Z1215 32),Z5185,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z2109 u33 33) u57 57),Z5667,(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,⟨(R Z3099 u116 116),Z6574,(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨(R u1 Z426 1),Z4822,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1466,Z5330,Z1466,Z1466⟩,⟨Z2306,(R Z5788 u127 127),Z2306,Z2306⟩,⟨Z3328,(R (R Z6839 u34 34) u98 98),Z3328,Z3328⟩⟩,⟨⟨Z644,(R Z4951 u127 127),Z644,Z644⟩,⟨(R u96 Z1649 96),Z5421,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2464 48),Z6086,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3613,Z7103,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z157,Z3880,(R Z7550 u18 18),Z157⟩,⟨(R u85 Z1082 85),Z5096,(R u85 Z1082 85),(R u85 Z1082 85)⟩,⟨Z1996,Z5566,Z1996,Z1996⟩,⟨(R Z2838 u127 127),Z6418,(R Z2838 u127 127),(R Z2838 u127 127)⟩⟩,⟨⟨Z320,Z4741,Z320,Z320⟩,⟨(R (R Z1280 u17 17) u57 57),(R Z5234 u127 127),(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,⟨Z2168,Z5699,Z2168,Z2168⟩,⟨Z3141,Z6628,Z3141,Z3141⟩⟩,⟨⟨Z495,Z4860,Z495,Z495⟩,⟨(R u32 Z1531 32),Z5352,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R Z2343 u77 77),(R Z5831 u127 127),(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3397,(R Z6890 u89 89),Z3397,Z3397⟩⟩,⟨⟨(R Z720 u77 77),Z4971,(R Z720 u77 77),(R Z720 u77 77)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5444,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2482 112),Z6140,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3663,(R Z7195 u77 77),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4088,Z7601,(R Z190 u66 66)⟩,⟨(R u85 Z1128 85),Z5128,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z2023,Z5598,Z2023,Z2023⟩,⟨Z2979,(R (R Z6514 u54 54) u89 89),Z2979,Z2979⟩⟩,⟨⟨Z349,Z4761,Z349,Z349⟩,⟨Z1371,Z5269,Z1371,Z1371⟩,⟨Z2223,(R Z5731 u127 127),Z2223,Z2223⟩,⟨Z3192,(R Z6701 u58 58),Z3192,Z3192⟩⟩,⟨⟨(R u75 Z547 75),Z4910,(R u75 Z547 75),(R u75 Z547 75)⟩,⟨(R u32 Z1573 32),Z5376,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2375 112),(R Z5867 u127 127),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3455,(R Z6957 u18 18),Z3455,Z3455⟩⟩,⟨⟨Z777,Z4996,Z777,Z777⟩,⟨(R u52 Z1824 52),Z5467,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u113 Z2616 113),Z6220,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3706,(R (R Z7253 u34 34) u98 98),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3821,(R (R (R Z7452 u34 34) u77 77) u98 98),(R u65 Z24 65)⟩,⟨Z967,(R Z5046 u127 127),Z967,Z967⟩,⟨Z1912,Z5513,Z1912,Z1912⟩,⟨(R u113 (R u85 Z2725 85) 113),(R (R Z6340 u58 58) u77 77),(R u113 (R u85 Z2725 85) 113),(R u113 (R u85 Z2725 85) 113)⟩⟩,⟨⟨Z258,Z4384,(R (R Z7747 u34 34) u98 98),Z258⟩,⟨(R u85 Z1188 85),Z5158,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u112 Z2065 112),(R Z5642 u127 127),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3034,(R (R Z6554 u34 34) u98 98),Z3034,Z3034⟩⟩,⟨⟨Z391,Z4804,Z391,Z391⟩,⟨(R u32 Z1431 32),(R Z5312 u127 127),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2273 112),Z5766,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z6754 u34 34) u98 98),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u75 Z600 75),Z4934,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u32 Z1634 32),Z5404,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2411 48),Z6030,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3555,(R (R Z7071 u77 77) u89 89),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3868,(R (R (R (R Z7526 u18 18) u34 34) u54 54) u98 98),(R u1 Z104 1)⟩,⟨Z1023,Z5075,Z1023,Z1023⟩,⟨(R Z1971 u98 98),Z5547,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z2807,(R Z6388 u18 18),Z2807,Z2807⟩⟩,⟨⟨Z293,Z4676,(R (R Z7847 u54 54) u58 58),Z293⟩,⟨(R u96 Z1232 96),(R Z5192 u127 127),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2128,Z5673,Z2128,Z2128⟩,⟨(R Z3104 u116 116),(R Z6584 u54 54),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z459,Z4829,Z459,Z459⟩,⟨Z1485,Z5334,Z1485,Z1485⟩,⟨Z2314,(R Z5813 u127 127),Z2314,Z2314⟩,⟨Z3337,(R (R Z6844 u34 34) u98 98),Z3337,Z3337⟩⟩,⟨⟨Z678,Z4955,Z678,Z678⟩,⟨(R u96 Z1653 96),(R Z5430 u127 127),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2469 48),(R Z6110 u77 77),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3617,(R Z7127 u89 89),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z161,Z3884,(R (R Z7565 u18 18) u58 58),Z161⟩,⟨(R u85 (R Z1093 u81 81) 85),Z5107,(R u85 (R Z1093 u81 81) 85),(R u85 (R Z1093 u81 81) 85)⟩,⟨Z2002,(R Z5576 u127 127),Z2002,Z2002⟩,⟨(R Z2888 u116 116),(R Z6430 u54 54),(R Z2888 u116 116),(R Z2888 u116 116)⟩⟩,⟨⟨Z328,Z4745,Z328,Z328⟩,⟨Z1347,Z5252,Z1347,Z1347⟩,⟨(R Z2183 u98 98),(R Z5704 u127 127),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R Z3155 u127 127),Z6652,(R Z3155 u127 127),(R Z3155 u127 127)⟩⟩,⟨⟨(R Z506 u66 66),(R Z4867 u127 127),(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u32 Z1535 32),Z5357,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R Z2347 u77 77),(R Z5837 u127 127),(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3433,(R Z6902 u77 77),Z3433,Z3433⟩⟩,⟨⟨Z738,Z4980,Z738,Z738⟩,⟨(R (R Z1791 u33 33) u51 51),Z5449,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u112 Z2487 112),Z6154,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3670,(R Z7207 u18 18),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4124,(R (R (R Z7690 u34 34) u89 89) u98 98),(R u1 Z195 1)⟩,⟨Z1133,Z5134,Z1133,Z1133⟩,⟨Z2027,Z5602,Z2027,Z2027⟩,⟨Z2991,(R Z6528 u89 89),Z2991,Z2991⟩⟩,⟨⟨Z353,Z4774,Z353,Z353⟩,⟨(R u75 Z1394 75),Z5280,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u75 Z2230 75),Z5738,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3204,Z6714,Z3204,Z3204⟩⟩,⟨⟨(R u75 Z557 75),Z4915,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u32 Z1577 32),(R Z5381 u127 127),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2385 112),(R Z5871 u127 127),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3462,(R (R Z6992 u34 34) u98 98),Z3462,Z3462⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5006,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1853,Z5474,Z1853,Z1853⟩,⟨(R u52 (R u50 Z2640 50) 52),(R (R Z6296 u18 18) u77 77),(R u52 (R u50 Z2640 50) 52),(R u52 (R u50 Z2640 50) 52)⟩,⟨Z3713,(R (R (R (R Z7401 u18 18) u34 34) u77 77) u98 98),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3825,(R (R Z7487 u58 58) u77 77),(R u65 Z30 65)⟩,⟨(R Z983 u81 81),Z5058,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1922,Z5523,Z1922,Z1922⟩,⟨Z2775,(R Z6351 u18 18),Z2775,Z2775⟩⟩,⟨⟨Z267,Z4452,(R (R Z7752 u34 34) u98 98),Z267⟩,⟨Z1193,Z5167,Z1193,Z1193⟩,⟨(R u112 Z2073 112),Z5654,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z3047 u127 127),(R (R (R Z6558 u34 34) u58 58) u98 98),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z404,Z4813,Z404,Z404⟩,⟨(R u96 Z1445 96),Z5317,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2280 112),Z5775,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3320,(R (R (R Z6796 u18 18) u34 34) u98 98),Z3320,Z3320⟩⟩,⟨⟨Z620,Z4938,Z620,Z620⟩,⟨(R u32 Z1640 32),(R Z5411 u127 127),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2432 112),Z6050,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3561,(R Z7087 u18 18),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3872,(R (R (R Z7530 u18 18) u34 34) u98 98),(R u65 Z118 65)⟩,⟨(R Z1038 u116 116),Z5082,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R Z1975 u98 98),(R Z5558 u127 127),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z6398 u18 18),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨(R Z298 u66 66),Z4733,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u96 Z1241 96),Z5211,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2135,Z5684,Z2135,Z2135⟩,⟨Z3115,Z6600,Z3115,Z3115⟩⟩,⟨⟨Z472,Z4839,Z472,Z472⟩,⟨(R u85 Z1507 85),Z5340,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2326,Z5823,Z2326,Z2326⟩,⟨Z3372,(R Z6851 u54 54),Z3372,Z3372⟩⟩,⟨⟨Z692,Z4959,Z692,Z692⟩,⟨(R u96 Z1657 96),Z5434,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2474 112),Z6118,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3642,(R (R (R Z7132 u34 34) u54 54) u98 98),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z173,Z3984,(R (R Z7589 u34 34) u98 98),Z173⟩,⟨(R (R (R Z1117 u18 18) u21 21) u54 54),Z5117,(R (R (R Z1117 u18 18) u21 21) u54 54),(R (R (R Z1117 u18 18) u21 21) u54 54)⟩,⟨Z2014,(R Z5585 u127 127),Z2014,Z2014⟩,⟨(R u113 Z2921 113),(R Z6440 u58 58),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z336,Z4749,Z336,Z336⟩,⟨Z1351,Z5260,Z1351,Z1351⟩,⟨Z2189,Z5712,Z2189,Z2189⟩,⟨(R (R Z3179 u54 54) u58 58),(R Z6684 u54 54),(R (R Z3179 u54 54) u58 58),(R (R Z3179 u54 54) u58 58)⟩⟩,⟨⟨(R Z511 u66 66),(R Z4882 u127 127),(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u96 Z1549 96),Z5363,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2351 48),(R Z5856 u127 127),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3439,(R (R Z6932 u18 18) u77 77),Z3439,Z3439⟩⟩,⟨⟨(R Z746 u11 11),Z4984,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨Z1799,Z5456,Z1799,Z1799⟩,⟨(R u113 Z2515 113),Z6168,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3680,(R Z7214 u18 18),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4164,(R (R (R Z7695 u34 34) u89 89) u98 98),(R u1 Z207 1)⟩,⟨Z1140,Z5139,Z1140,Z1140⟩,⟨(R u48 Z2032 48),Z5609,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2997 u114 114),(R (R Z6535 u34 34) u98 98),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z359,Z4785,Z359,Z359⟩,⟨(R u75 Z1405 75),Z5288,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨Z2242,Z5744,Z2242,Z2242⟩,⟨Z3210,(R Z6726 u54 54),Z3210,Z3210⟩⟩,⟨⟨(R u75 Z561 75),(R Z4920 u127 127),(R u75 Z561 75),(R u75 Z561 75)⟩,⟨(R u32 Z1581 32),Z5385,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2389 112),Z5958,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3467,(R (R Z6997 u34 34) u98 98),Z3467,Z3467⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5013,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1868 u98 98) u116 116),Z5481,(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨(R u52 Z2645 52),(R (R (R Z6310 u34 34) u77 77) u98 98),(R u52 Z2645 52),(R u52 Z2645 52)⟩,⟨Z3735,(R (R Z7412 u77 77) u89 89),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3855,(R (R (R (R Z7512 u18 18) u34 34) u89 89) u98 98),(R u1 Z37 1)⟩,⟨Z989,Z5063,Z989,Z989⟩,⟨(R Z1948 u54 54),Z5535,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R Z2782 u114 114),(R (R (R Z6362 u18 18) u34 34) u98 98),(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨Z275,Z4560,(R (R (R Z7761 u34 34) u54 54) u98 98),Z275⟩,⟨(R u32 Z1206 32),Z5181,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2083,Z5660,Z2083,Z2083⟩,⟨Z3052,(R (R Z6564 u34 34) u98 98),Z3052,Z3052⟩⟩,⟨⟨(R u1 Z414 1),Z4818,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u96 Z1452 96),Z5321,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2287 112),Z5783,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3324,(R Z6804 u18 18),Z3324,Z3324⟩⟩,⟨⟨Z634,Z4943,Z634,Z634⟩,⟨(R u96 Z1645 96),(R Z5416 u127 127),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2457 48),Z6066,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3575,(R Z7094 u18 18),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3876,(R Z7542 u18 18),(R u75 (R u65 Z128 65) 75)⟩,⟨(R u85 Z1070 85),Z5090,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1989,Z5562,Z1989,Z1989⟩,⟨Z2832,(R (R Z6410 u34 34) u98 98),Z2832,Z2832⟩⟩,⟨⟨Z308,Z4737,Z308,Z308⟩,⟨(R u96 Z1247 96),Z5227,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2159 u58 58),Z5694,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R (R Z3131 u53 53) u57 57),Z6613,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z484,(R Z4848 u127 127),Z484,Z484⟩,⟨(R u32 Z1521 32),Z5345,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2333,(R Z5827 u127 127),Z2333,Z2333⟩,⟨Z3392,(R Z6876 u54 54),Z3392,Z3392⟩⟩,⟨⟨Z697,Z4967,Z697,Z697⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5438,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2478 112),(R (R Z6130 u34 34) u98 98),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3649,(R (R Z7136 u34 34) u98 98),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z186,Z4024,(R (R (R Z7594 u34 34) u58 58) u98 98),Z186⟩,⟨(R u85 Z1124 85),Z5121,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z2018,Z5589,Z2018,Z2018⟩,⟨(R u113 Z2933 113),(R (R (R Z6496 u34 34) u89 89) u98 98),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z345,Z4756,Z345,Z345⟩,⟨(R Z1355 u89 89),Z5264,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2203,Z5720,Z2203,Z2203⟩,⟨(R (R Z3184 u54 54) u58 58),(R Z6692 u58 58),(R (R Z3184 u54 54) u58 58),(R (R Z3184 u54 54) u58 58)⟩⟩,⟨⟨(R u75 Z543 75),Z4904,(R u75 Z543 75),(R u75 Z543 75)⟩,⟨(R u96 Z1559 96),Z5370,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2361 48),(R Z5862 u127 127),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3449,(R (R (R Z6949 u18 18) u34 34) u98 98),Z3449,Z3449⟩⟩,⟨⟨(R u75 Z767 75),Z4992,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨Z1814,(R Z5463 u127 127),Z1814,Z1814⟩,⟨(R u113 Z2612 113),(R (R Z6194 u34 34) u98 98),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3699,(R (R Z7248 u34 34) u98 98),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4236,(R (R Z7734 u34 34) u98 98),(R u65 Z227 65)⟩,⟨(R Z1172 u21 21),Z5145,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R u48 Z2041 48),Z5617,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3006,(R (R Z6542 u34 34) u98 98),Z3006,Z3006⟩⟩,⟨⟨Z374,Z4791,Z374,Z374⟩,⟨(R u32 Z1414 32),Z5298,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2249 48),(R Z5749 u127 127),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3234,Z6740,Z3234,Z3234⟩⟩,⟨⟨Z565,Z4924,Z565,Z565⟩,⟨(R u96 Z1601 96),Z5393,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2403 48),(R Z5972 u77 77),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3505,Z7012,Z3505,Z3505⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R Z5020 u127 127),(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z1873,(R Z5493 u127 127),Z1873,Z1873⟩,⟨(R u113 Z2708 113),(R Z6316 u77 77),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3758,(R (R Z7437 u77 77) u89 89),Z3758,Z3758⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28837 ok28837)
