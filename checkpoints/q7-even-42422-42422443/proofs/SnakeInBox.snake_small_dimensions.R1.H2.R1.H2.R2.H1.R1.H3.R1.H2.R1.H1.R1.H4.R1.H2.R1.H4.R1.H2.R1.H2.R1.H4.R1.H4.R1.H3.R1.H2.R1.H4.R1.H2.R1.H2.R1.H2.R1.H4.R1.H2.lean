import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1
import Mathlib
namespace Q7.Orbit033355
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
def fstPort (b : Bool) : Nat := if b then 0 else 62
def sndPort (b : Bool) : Nat := if b then 48 else 14
def common (b : Bool) : List Nat := if b then [16,32] else [30,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [54,58,60,63]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [6,10,12,15]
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
    (degree : ∀ p ∈ [0,62,14,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit033355
namespace Q7.Orbit033355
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

end Q7.Orbit033355
namespace Cert033355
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
end Cert033355
namespace Cert033355
open Q7.Orbit033355
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,62,14,48]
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
  if b then [7,11,13,19,21,22,25,26,28,31,35,37,38,41,42,44,47,55,59,61]
  else [3,5,9,17,18,20,23,24,27,29,33,34,36,39,40,43,45,51,53,57]
def which (s t x : Nat) := if x = 16 ∨ x = 30 then s else t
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
end Cert033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 62 14 48 = [0,3,3,3,5,5] := by decide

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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,62,14,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit033355
open Q7.Orbit033355 Cert033355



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
private def s40598 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457321) (lf 6936777505910978658346) (lf 57349)) (node (lf 270359) (lf 13087146080) (lf 270359) (lf 270359)) (node (lf 12027736546106338197510) (lf 963870382258569270) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 62129722712109) (lf 1044957723190165586) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 1812045835) (lf 3440987) (lf 972878680487919672) (lf 1812045835)) (node (lf 1342130966025822218) (lf 1117010363385823248) (lf 1342130966025822218) (lf 1342130966025822218)) (node (lf 14832836757) (lf 1004384089891045384) (lf 14832836757) (lf 14832836757)) (node (lf 139104933028021) (lf 8707628889501600137224) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 15944596496389) (lf 13086588944) (lf 15944596496389) (lf 15944596496389)) (node (lf 101716973740181) (lf 981868289167409176) (lf 101716973740181) (lf 101716973740181)) (node (lf 8191345281055680184474) (lf 1004411578487455764) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8389615731) (lf 8117333081340843999244) (lf 8389615731) (lf 8389615731))) (node (node (lf 119307280490633) (lf 13086867500) (lf 119307280490633) (lf 119307280490633)) (node (lf 138001394393259) (lf 100060793061420) (lf 138001394393259) (lf 138001394393259)) (node (lf 1876069) (lf 1004423675531460664) (lf 1876069) (lf 1876069)) (node (lf 2105567) (lf 8560117993903508357140) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1204363) (lf 3326265) (lf 8560136020396645777450) (lf 1204363)) (node (lf 1237135) (lf 83568118398992) (lf 1237135) (lf 1237135)) (node (lf 1663051) (lf 102262098362426) (lf 1663051) (lf 1663051)) (node (lf 1958123) (lf 1098999263142862940) (lf 1958123) (lf 1958123))) (node (node (lf 7453250302387237781643) (lf 3309923) (lf 9003002001051137835064) (lf 7453250302387237781643)) (node (lf 7315234829) (lf 8043483061248158040088) (lf 7315234829) (lf 7315234829)) (node (lf 47834326425623) (lf 945830694914506760) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130791) (lf 8707691939896383438856) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537345173) (lf 136352529055760) (lf 10537345173) (lf 10537345173)) (node (lf 65424633258007) (lf 85769423519772) (lf 65424633258007) (lf 65424633258007)) (node (lf 14832853149) (lf 1004406082137194534) (lf 14832853149) (lf 14832853149)) (node (lf 68727732084845) (lf 8707691942095406694412) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 6107389979) (lf 837768497676632116) (lf 6107389979) (lf 6107389979)) (node (lf 68723570860077) (lf 1135024762163740716) (lf 68723570860077) (lf 68723570860077)) (node (lf 7449944167) (lf 1098981670956556348) (lf 7449944167) (lf 7449944167)) (node (lf 2105593) (lf 9002956945263654748180) (lf 2105593) (lf 2105593)))) (node (node (node (lf 9463472261) (lf 3162439) (lf 828760192534904882) (lf 9463472261)) (node (lf 1466531) (lf 1134992876326060048) (lf 1466531) (lf 1466531)) (node (lf 15906463885) (lf 1135043453861691470) (lf 15906463885) (lf 15906463885)) (node (lf 8255332435) (lf 7748263089678137262088) (lf 8255332435) (lf 8255332435))) (node (node (lf 5301723147) (lf 3178869) (lf 8707836083671761879100) (lf 5301723147)) (node (lf 63225878470707) (lf 6862999526919656341528) (lf 63225878470707) (lf 63225878470707)) (node (lf 66526963769369) (lf 1004400582834143244) (lf 66526963769369) (lf 66526963769369)) (node (lf 66528306077785) (lf 8117477194329896861704) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12282175639) (lf 89620398997528) (lf 12282175639) (lf 12282175639)) (node (lf 1515577) (lf 837755299040804892) (lf 1515577) (lf 1515577)) (node (lf 53332555800609) (lf 1004411579963850794) (lf 53332555800609) (lf 53332555800609)) (node (lf 139105067245757) (lf 9002983962463372509196) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 51131384602653) (lf 100066497790006) (lf 51131384602653) (lf 51131384602653)) (node (lf 16980091061) (lf 9150404814656219037748) (lf 16980091061) (lf 16980091061)) (node (lf 9076870068535266164902) (lf 129757338239044) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440913) (lf 8117369124431514189862) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13355835527) (lf 3195219) (lf 8560235103986494619698) (lf 13355835527)) (node (lf 466983) (lf 98963563118608) (lf 466983) (lf 466983)) (node (lf 12470512451469747699730) (lf 9298276025712291807322) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 68727597867109) (lf 6567788562548890320904) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 5570256915) (lf 3416479) (lf 1099008059235991620) (lf 5570256915)) (node (lf 31339638579221) (lf 837753100017549336) (lf 31339638579221) (lf 31339638579221)) (node (lf 51133398278219) (lf 1044957718492545036) (lf 51133398278219) (lf 51133398278219)) (node (lf 141303956283625) (lf 7969660049559096819724) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 48930482233353) (lf 107212853329948) (lf 48930482233353) (lf 48930482233353)) (node (lf 16711622839) (lf 85769423945756) (lf 16711622839) (lf 16711622839)) (node (lf 1892581) (lf 1004421476105519154) (lf 1892581) (lf 1892581)) (node (lf 9335178535360133824700) (lf 6789167512429386874900) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 121508719730843) (lf 10939662414) (lf 121508719730843) (lf 121508719730843)) (node (lf 614467) (lf 963869282746941492) (lf 614467) (lf 614467)) (node (lf 7449960523) (lf 1099000917913403462) (lf 7449960523) (lf 7449960523)) (node (lf 3440925) (lf 8560136018197622521894) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 155655) (lf 3326251) (lf 828755794488393770) (lf 155655)) (node (lf 221199) (lf 138551552344160) (lf 221199) (lf 221199)) (node (lf 14430036103) (lf 100063075106870) (lf 14430036103) (lf 14430036103)) (node (lf 110016824881924623630630956) (lf 990910671653404760) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 5033287691) (lf 3244381) (lf 1098979471933341752) (lf 5033287691)) (node (lf 15772115115) (lf 1135026961187029008) (lf 15772115115) (lf 15772115115)) (node (lf 120960776290452) (lf 1004400582565707784) (lf 120960776290452) (lf 120960776290452)) (node (lf 16980549861) (lf 801715505026449416) (lf 16980549861) (lf 16980549861))) (node (node (lf 10182836931263069331474) (lf 107214597963792) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 134702322573461) (lf 1116976278525444120) (lf 134702322573461) (lf 134702322573461)) (node (lf 1810525) (lf 972858889748545556) (lf 1810525) (lf 1810525)) (node (lf 8255135803) (lf 6789203536828359393292) (lf 8255135803) (lf 8255135803))) (node (node (lf 6789122479188201341064) (lf 119859854393388) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 138001260109979) (lf 100063074762796) (lf 138001260109979) (lf 138001260109979)) (node (lf 860261) (lf 1098979471933562936) (lf 860261) (lf 860261)) (node (lf 2023663) (lf 7453331363877431509012) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1597587) (lf 3506491) (lf 1044928579018194986) (lf 1597587)) (node (lf 1318945) (lf 83570400100368) (lf 1318945) (lf 1318945)) (node (lf 12175328513094792527882) (lf 1135009369001164858) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13577380161132323242088) (lf 1099005860212703327) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9887580933094851559428) (lf 3244397) (lf 972880879511175228) (lf 9887580933094851559428)) (node (lf 1958059) (lf 9297861658262689251352) (lf 1958059) (lf 1958059)) (node (lf 135804250415255) (lf 1004423672310235144) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577880247) (lf 7748479262460251439112) (lf 16577880247) (lf 16577880247))) (node (node (lf 99516339626117) (lf 878287699444989976) (lf 99516339626117) (lf 99516339626117)) (node (lf 101717107957927) (lf 6862999529118679597084) (lf 101717107957927) (lf 101717107957927)) (node (lf 2072797) (lf 1004413778718703654) (lf 2072797) (lf 2072797)) (node (lf 70926889558109) (lf 8117414146134136815628) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 14698127515) (lf 963869287243235380) (lf 14698127515) (lf 14698127515)) (node (lf 68723570810909) (lf 1135026961187029036) (lf 68723570810909) (lf 68723570810909)) (node (lf 7449927751) (lf 122608834625604) (lf 7449927751) (lf 7449927751)) (node (lf 3252619) (lf 8707908119275567382548) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1105927) (lf 3293511) (lf 8707691962986127622194) (lf 1105927)) (node (lf 434181) (lf 117653515894800) (lf 434181) (lf 434181)) (node (lf 15906611341) (lf 9298140915524447191126) (lf 15906611341) (lf 15906611341)) (node (lf 16577896691) (lf 8707493781512778776584) (lf 16577896691) (lf 16577896691))) (node (node (lf 10035172900632860393480) (lf 3342709) (lf 9003002003250161090620) (lf 10035172900632860393480)) (node (lf 100617462112403) (lf 810731502253277208) (lf 100617462112403) (lf 100617462112403)) (node (lf 1549304248956297240) (lf 846753702135431180) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 66527500640313) (lf 8707836055084459556872) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12282159239) (lf 1116982327987077144) (lf 12282159239) (lf 12282159239)) (node (lf 3825655833) (lf 981870486714171420) (lf 3825655833) (lf 3825655833)) (node (lf 106390194929471084095537184) (lf 1004423674591936554) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 141304224719069) (lf 8707908114877520871436) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 51131384569869) (lf 107214866595898) (lf 51131384569869) (lf 51131384569869)) (node (lf 516155) (lf 8043618184630142189620) (lf 516155) (lf 516155)) (node (lf 7584161893) (lf 1004413780866187334) (lf 7584161893) (lf 7584161893)) (node (lf 3178773) (lf 828753595465138214) (lf 3178773) (lf 3178773)))) (node (node (node (lf 7305658333200028598407) (lf 3359063) (lf 9003056040948131495986) (lf 7305658333200028598407)) (node (lf 7046897703) (lf 100062001020944) (lf 7046897703) (lf 7046897703)) (node (lf 14430134419) (lf 1135043453861691504) (lf 14430134419) (lf 14430134419)) (node (lf 13724936103172250681396) (lf 7969741112153366380552) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 12013707411) (lf 3539325) (lf 8560280160873489334360) (lf 12013707411)) (node (lf 7852171315) (lf 963853888912998424) (lf 7852171315) (lf 7852171315)) (node (lf 51133398212635) (lf 1099000914021089292) (lf 51133398212635) (lf 51133398212635)) (node (lf 136905641238713) (lf 6272640659568023879692) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 84628054252200188107210772) (lf 107212853477404) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 136901614280857) (lf 1134992876326748188) (lf 136901614280857) (lf 136901614280857)) (node (lf 1876131) (lf 1062972119552196658) (lf 1876131) (lf 1876131)) (node (lf 1056879) (lf 9002776801278559600660) (lf 1056879) (lf 1056879))) (node (node (lf 103914654638221) (lf 138551552344142) (lf 103914654638221) (lf 103914654638221)) (node (lf 1728707) (lf 981883681256456244) (lf 1728707) (lf 1728707)) (node (lf 16040960235) (lf 1004421477716131914) (lf 16040960235) (lf 16040960235)) (node (lf 3359007) (lf 990883183661187110) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1138821) (lf 3326259) (lf 7969822195638356869162) (lf 1138821)) (node (lf 86441664369572614215221262) (lf 138551552344176) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1630345) (lf 9298276005921082507318) (lf 1630345) (lf 1630345)) (node (lf 13429788193594314358828) (lf 1044957723592818776) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 10403029131) (lf 3408225) (lf 7969939296925250109496) (lf 10403029131)) (node (lf 4094009387) (lf 136347495825424) (lf 4094009387) (lf 4094009387)) (node (lf 134155184308372) (lf 846751503112175624) (lf 134155184308372) (lf 134155184308372)) (node (lf 2023543) (lf 9002812823478508863496) (lf 2023543) (lf 2023543))) (node (node (lf 86321931657363) (lf 13086867472) (lf 86321931657363) (lf 86321931657363)) (node (lf 134702859460757) (lf 9298275989428408090648) (lf 134702859460757) (lf 134702859460757)) (node (lf 68725987057693) (lf 1044916484390510612) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980598971) (lf 9002812825677532119052) (lf 16980598971) (lf 16980598971))) (node (node (lf 7969822190145161576584) (lf 10939662380) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1126003273486450842) (lf 102262098051116) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 7852564549) (lf 1004411581171810364) (lf 7852564549) (lf 7852564549)) (node (lf 8658067577) (lf 8707709960891962720276) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 73733) (lf 3350935) (lf 8560262121186212380714) (lf 73733)) (node (lf 2214797329) (lf 810733698323546128) (lf 2214797329) (lf 2214797329)) (node (lf 14698504331) (lf 1117010363385823310) (lf 14698504331) (lf 14698504331)) (node (lf 1657395039200723048) (lf 5460866824533992112136) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 9887652997286160605188) (lf 3375473) (lf 1098981670956597308) (lf 9887652997286160605188)) (node (lf 16040386703) (lf 83568118562840) (lf 16040386703) (lf 16040386703)) (node (lf 8191327264458147414166) (lf 1062972116733624328) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9150697582724241866934) (lf 8707709954294892953608) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 6641530511650192507012) (lf 878300893584719896) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135802102669479) (lf 810733701276532764) (lf 135802102669479) (lf 135802102669479)) (node (lf 1826911) (lf 1044926379995160614) (lf 1826911) (lf 1826911)) (node (lf 68727329235005) (lf 972854491232108556) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14698111115) (lf 98966986162228) (lf 14698111115) (lf 14698111115)) (node (lf 11658900734476825231388) (lf 136347495825452) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 16577798375) (lf 122609640030276) (lf 16577798375) (lf 16577798375)) (node (lf 3326211) (lf 6936741474914936373286) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4764852231) (lf 3260747) (lf 8117414167024857743410) (lf 4764852231)) (node (lf 3691307015) (lf 136347495268368) (lf 3691307015) (lf 3691307015)) (node (lf 61028197556239) (lf 1117010363386036310) (lf 61028197556239) (lf 61028197556239)) (node (lf 16577880275) (lf 6789068426640514777096) (lf 16577880275) (lf 16577880275))) (node (node (lf 1224996691971784712) (lf 3424633) (lf 1044950569250865220) (lf 1224996691971784712)) (node (lf 133603213598867) (lf 7896026202248525037592) (lf 133603213598867) (lf 133603213598867)) (node (lf 16711885015) (lf 1004411577950584844) (lf 16711885015) (lf 16711885015)) (node (lf 113643491687329514818043960) (lf 9003056017858387312648) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1253401) (lf 1135014318682636312) (lf 1253401) (lf 1253401)) (node (lf 8120639541) (lf 8043744272225569259548) (lf 8120639541) (lf 8120639541)) (node (lf 876645) (lf 1004403883919212594) (lf 876645) (lf 876645)) (node (lf 139104664527069) (lf 6789149498030877360148) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 85837127663781805736280076) (lf 107214866874426) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 2105533) (lf 9297996781644673400884) (lf 2105533) (lf 2105533)) (node (lf 16712016103) (lf 1004421477447696454) (lf 16712016103) (lf 16712016103)) (node (lf 3326229) (lf 8117396146029278461990) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1677795333) (lf 3539287) (lf 7969840217733447778360) (lf 1677795333)) (node (lf 860169) (lf 102261024309264) (lf 860169) (lf 860169)) (node (lf 8929206034056095482002) (lf 122607492390962) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104933028083) (lf 9002758780282980319240) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12013756563) (lf 3473791) (lf 8707908158857985982556) (lf 12013756563)) (node (lf 7852204085) (lf 1116976278525296664) (lf 7852204085) (lf 7852204085)) (node (lf 104576584825608357357895706) (lf 801722103908155412) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136904835801273) (lf 7969741114352389636108) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 84122774184073) (lf 1116999920441557020) (lf 84122774184073) (lf 84122774184073)) (node (lf 33539064487979) (lf 98961281417260) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892515) (lf 101159633674296) (lf 1892515) (lf 1892515)) (node (lf 1007679) (lf 7969795161945964691476) (lf 1007679) (lf 1007679))) (node (node (lf 121508719730829) (lf 1117010366271782998) (lf 121508719730829) (lf 121508719730829)) (node (lf 1459221259480481796) (lf 98963563479092) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040943819) (lf 1044957722653294666) (lf 16040943819) (lf 16040943819)) (node (lf 3490079) (lf 8707755006783841157158) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1138823) (lf 3424567) (lf 9002839863767970807850) (lf 1138823)) (node (lf 1826977) (lf 83565836697616) (lf 1826977) (lf 1826977)) (node (lf 1777801) (lf 9150548933142830039098) (lf 1777801) (lf 1777801)) (node (lf 1957999) (lf 1044956066809110620) (lf 1957999) (lf 1957999))) (node (node (lf 13624270987) (lf 3514795) (lf 8707836081472738623544) (lf 13624270987)) (node (lf 59927477723179) (lf 6641530511643681980440) (lf 59927477723179) (lf 59927477723179)) (node (lf 48934106587159) (lf 891787499385962504) (lf 48934106587159) (lf 48934106587159)) (node (lf 7986896951) (lf 7748461248061741924360) (lf 7986896951) (lf 7986896951))) (node (node (lf 10537312403) (lf 10939531280) (lf 10537312403) (lf 10537312403)) (node (lf 1098981675319574676) (lf 85767141818396) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 12839492374438441861148) (lf 1099000914557960212) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16846250171) (lf 7748461250260765179916) (lf 16846250171) (lf 16846250171))) (node (node (lf 3959660571) (lf 136352529055788) (lf 3959660571) (lf 3959660571)) (node (lf 33539064504365) (lf 981902372551442476) (lf 33539064504365) (lf 33539064504365)) (node (lf 16443580645) (lf 1004423675799896124) (lf 16443580645) (lf 16443580645)) (node (lf 8658034785) (lf 1044916484390289428) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 4630618117) (lf 3227973) (lf 8707908131370195288106) (lf 4630618117)) (node (lf 1319069) (lf 981870486713761808) (lf 1319069) (lf 1319069)) (node (lf 1941707) (lf 7516979278) (lf 1941707) (lf 1941707)) (node (lf 7852679251) (lf 6789032397843495747592) (lf 7852679251) (lf 7852679251))) (node (node (lf 1171471) (lf 3482023) (lf 8560235109484052758588) (lf 1171471)) (node (lf 63225610018867) (lf 83570400264216) (lf 63225610018867) (lf 63225610018867)) (node (lf 1777753) (lf 1004384090159480844) (lf 1777753) (lf 1777753)) (node (lf 66528440393785) (lf 990866690986770440) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 5838659603) (lf 107212584894488) (lf 5838659603) (lf 5838659603)) (node (lf 1107986675685277862) (lf 7896026204447548293148) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 778319) (lf 1004400584847409194) (lf 778319) (lf 778319)) (node (lf 114852675792889672658288700) (lf 1098955282677530636) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51129237069845) (lf 1135006073083625524) (lf 51129237069845) (lf 51129237069845)) (node (lf 103916399665309) (lf 819754093462863924) (lf 103916399665309) (lf 103916399665309)) (node (lf 16040911015) (lf 122610311200836) (lf 16040911015) (lf 16040911015)) (node (lf 3293453) (lf 9002776811174164250662) (lf 3293453) (lf 3293453)))) (node (node (node (lf 10134560903) (lf 3408207) (lf 1044932977064706098) (lf 10134560903)) (node (lf 15503646887) (lf 98961281417232) (lf 15503646887) (lf 15503646887)) (node (lf 63228026216531) (lf 1117012562409160794) (lf 63228026216531) (lf 63228026216531)) (node (lf 16309182643) (lf 8559955857719852957704) (lf 16309182643) (lf 16309182643))) (node (node (lf 3422724115) (lf 3187075) (lf 1044956066809086020) (lf 3422724115)) (node (lf 8929061900174174208146) (lf 9150404799263056248856) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1777817) (lf 972854491702034444) (lf 1777817) (lf 1777817)) (node (lf 136905775554777) (lf 6567707499954620760076) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 48930482233365) (lf 878300893853155356) (lf 48930482233365) (lf 48930482233365)) (node (lf 12416639157) (lf 9298122869240100470812) (lf 12416639157) (lf 12416639157)) (node (lf 843843) (lf 122607492431922) (lf 843843) (lf 843843)) (node (lf 9445872513900345131228) (lf 8117315071340380995604) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 103914386186389) (lf 117660831105102) (lf 103914386186389) (lf 103914386186389)) (node (lf 140750106329248) (lf 98963563331636) (lf 140750106329248) (lf 140750106329248)) (node (lf 7449976939) (lf 1044957722384859206) (lf 7449976939) (lf 7449976939)) (node (lf 3473689) (lf 846767993974652966) (lf 3473689) (lf 3473689)))) (node (node (node (lf 10268778629) (lf 3293529) (lf 9002857885863061717048) (lf 10268778629)) (node (lf 32438613270539) (lf 6443089936) (lf 32438613270539) (lf 32438613270539)) (node (lf 16443482323) (lf 122610042732607) (lf 16443482323) (lf 16443482323)) (node (lf 139104664576181) (lf 765686708007419912) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1220629) (lf 89620398407696) (lf 1220629) (lf 1220629)) (node (lf 64325524299797) (lf 963853890657894424) (lf 64325524299797) (lf 64325524299797)) (node (lf 138003407855819) (lf 1004406080929234964) (lf 138003407855819) (lf 138003407855819)) (node (lf 9187586568371679461560) (lf 6789167508031340363788) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 88520954912905) (lf 107214597963820) (lf 88520954912905) (lf 88520954912905)) (node (lf 103916399648939) (lf 98963563118636) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990851) (lf 1004411580903374904) (lf 1990851) (lf 1990851)) (node (lf 115457138689183988937637950) (lf 6936804515414115024916) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 8117414157133615939724) (lf 1117012567442522202) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 47834057990151) (lf 1135006070466281524) (lf 47834057990151) (lf 47834057990151)) (node (lf 15772246187) (lf 1099000918181838922) (lf 15772246187) (lf 15772246187)) (node (lf 3260709) (lf 8707908129171172032550) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 90117) (lf 3162411) (lf 8560090984400371990570) (lf 90117)) (node (lf 270351) (lf 136350381572192) (lf 270351) (lf 270351)) (node (lf 12027736550504384708614) (lf 963870383332311094) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 62129722662957) (lf 1062964968028889170) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 2885787659) (lf 3490139) (lf 990893079265837112) (lf 2885787659)) (node (lf 10994736881380184383498) (lf 1135024762163740688) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 16443449493) (lf 1004393985495842824) (lf 16443449493) (lf 16443449493)) (node (lf 16712114405) (lf 9002776794681489833992) (lf 16712114405) (lf 16712114405))) (node (node (lf 29139004497941) (lf 98966985670672) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702591025331) (lf 9150566928849641881624) (lf 134702591025331) (lf 134702591025331)) (node (lf 9224371956933029675162) (lf 1004413777510744084) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615707) (lf 8560054939110678544396) (lf 8389615707) (lf 8389615707))) (node (node (lf 119309428007061) (lf 117658683621420) (lf 119309428007061) (lf 119309428007061)) (node (lf 138001394393243) (lf 963870381587218476) (lf 138001394393243) (lf 138001394393243)) (node (lf 7315726437) (lf 1044957721445335096) (lf 7315726437) (lf 7315726437)) (node (lf 2056439) (lf 8707691946493453205524) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1335435) (lf 3359035) (lf 8707709972986590625834) (lf 1335435)) (node (lf 1826967) (lf 963853888912556048) (lf 1826967) (lf 1826967)) (node (lf 58829979639883) (lf 1116994970223116346) (lf 58829979639883) (lf 58829979639883)) (node (lf 1958119) (lf 1099000919389798492) (lf 1958119) (lf 1958119))) (node (node (lf 1155085) (lf 3342691) (lf 8707908139066776682552) (lf 1155085)) (node (lf 59927477723149) (lf 702645111196188696) (lf 59927477723149) (lf 59927477723149)) (node (lf 103367511432038939215151174) (lf 1004418174752014344) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712130775) (lf 9002839845076273135624) (lf 16712130775) (lf 16712130775))) (node (node (lf 99516071190661) (lf 138549404860432) (lf 99516071190661) (lf 99516071190661)) (node (lf 93696104730989123407855654) (lf 1116978477548273692) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16980353243) (lf 91265841004582) (lf 16980353243) (lf 16980353243)) (node (lf 68727732084829) (lf 9002839847275296391180) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 10537361555) (lf 98966985883700) (lf 10537361555) (lf 10537361555)) (node (lf 68723570860061) (lf 119853210615852) (lf 68723570860061) (lf 68723570860061)) (node (lf 7986815079) (lf 1098981670956818492) (lf 7986815079) (lf 7986815079)) (node (lf 3162371) (lf 8117540251321749930004) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000343173) (lf 3211591) (lf 7969822200036403380274) (lf 10000343173)) (node (lf 434221) (lf 98959536521232) (lf 434221) (lf 434221)) (node (lf 1941725) (lf 981902372954128470) (lf 1941725) (lf 1941725)) (node (lf 8255332403) (lf 7969624018563054534664) (lf 8255332403) (lf 8255332403))) (node (node (lf 5301723143) (lf 3195253) (lf 9002983988851651575868) (lf 5301723143)) (node (lf 11289920813158069854226) (lf 810731501045317656) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 1549304248956297302) (lf 828739301478432780) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 66528306077753) (lf 8117513223126915891208) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14429659287) (lf 107212585041944) (lf 14429659287) (lf 14429659287)) (node (lf 3825655861) (lf 9150422815860589019164) (lf 3825655861) (lf 3825655861)) (node (lf 70925010313249) (lf 1004413778987139114) (lf 70925010313249) (lf 70925010313249)) (node (lf 139105067180253) (lf 8560280119092047478796) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 33537050976269) (lf 107214598438966) (lf 33537050976269) (lf 33537050976269)) (node (lf 16980091037) (lf 9297978767246163886132) (lf 16980091037) (lf 16980091037)) (node (lf 1908841) (lf 134148203995204) (lf 1908841) (lf 1908841)) (node (lf 3457297) (lf 8560090982201348735014) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208417415) (lf 3227987) (lf 9002983983354093436978) (lf 11208417415)) (node (lf 319497) (lf 1116991671687872528) (lf 319497) (lf 319497)) (node (lf 12470512453668770955282) (lf 136347495825504) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 68727597867061) (lf 6789149491433807593480) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5570453523) (lf 3441021) (lf 8707908146763358076998) (lf 5570453523)) (node (lf 4094074931) (lf 837753101091291160) (lf 4094074931) (lf 4094074931)) (node (lf 67626206978131) (lf 1062926485121916940) (lf 67626206978131) (lf 67626206978131)) (node (lf 141303956283609) (lf 8559955859918876213260) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 48932092846089) (lf 963877533110681628) (lf 48932092846089) (lf 48932092846089)) (node (lf 136901614297241) (lf 1116978477548699676) (lf 136901614297241) (lf 136901614297241)) (node (lf 1925349) (lf 1004423675128807474) (lf 1925349) (lf 1925349)) (node (lf 9445872510601273245884) (lf 6936741465019331723284) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 88521223348365) (lf 13087146062) (lf 88521223348365) (lf 88521223348365)) (node (lf 680003) (lf 963869283820683316) (lf 680003) (lf 680003)) (node (lf 7449960491) (lf 945866978798223434) (lf 7449960491) (lf 7449960491)) (node (lf 3473693) (lf 8707709970787567370278) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 155659) (lf 3162419) (lf 7305739408983605051434) (lf 155659)) (node (lf 778267) (lf 136350381572208) (lf 778267) (lf 778267)) (node (lf 1035945575395639430) (lf 1116992771199860790) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13429734148749317144620) (lf 1004423677678944344) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 5033385995) (lf 3277149) (lf 7969885253729721565240) (lf 5033385995)) (node (lf 15771984011) (lf 7516979216) (lf 15771984011) (lf 15771984011)) (node (lf 1098999269854691476) (lf 828737104602660872) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 16980549813) (lf 8117369107938839773192) (lf 16980549813) (lf 16980549813))) (node (node (lf 10182836929063844724740) (lf 102265520603152) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103916265447573) (lf 1134990677303361560) (lf 103916265447573) (lf 103916265447573)) (node (lf 68725987057755) (lf 1004421474092253204) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980599027) (lf 6936777489418304241676) (lf 16980599027) (lf 16980599027))) (node (node (lf 7969714099905612644488) (lf 10939531308) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 138001260044443) (lf 1116992771199516716) (lf 138001260044443) (lf 138001260044443)) (node (lf 7852630117) (lf 1099000916973879352) (lf 7852630117) (lf 7852630117)) (node (lf 2023647) (lf 7969840197942238478356) (lf 2023647) (lf 2023647)))) (node (node (node (lf 7158066364012550996100) (lf 3522875) (lf 1062942977796112426) (lf 7158066364012550996100)) (node (lf 2214830105) (lf 1116976278524854288) (lf 2214830105) (lf 2214830105)) (node (lf 12175328519691862294538) (lf 9298276008120105762874) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13577380161132323242088) (lf 1099005867393450088) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9887652990688889487364) (lf 3260781) (lf 990895278289092668) (lf 9887652990688889487364)) (node (lf 1368207) (lf 810731499300421656) (lf 1368207) (lf 1368207)) (node (lf 118211661586583) (lf 1044909887320743944) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781975) (lf 7969840191345168711688) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537312389) (lf 89620398571544) (lf 10537312389) (lf 10537312389)) (node (lf 101717107957911) (lf 810733700068573212) (lf 101717107957911) (lf 101717107957911)) (node (lf 1810589) (lf 1004418176765280294) (lf 1810589) (lf 1810589)) (node (lf 70926889492573) (lf 8560136003903971360780) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 12550627475) (lf 963877534721294388) (lf 12550627475) (lf 12550627475)) (node (lf 68723570745373) (lf 7516979244) (lf 68723570745373) (lf 68723570745373)) (node (lf 7986798631) (lf 111057050353732) (lf 7986798631) (lf 7986798631)) (node (lf 3285391) (lf 9003056024455457079316) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2617319431) (lf 3162443) (lf 9002839868166017318962) (lf 2617319431)) (node (lf 827445) (lf 119852807585808) (lf 827445) (lf 827445)) (node (lf 129757137682572) (lf 117655261151318) (lf 129757137682572) (lf 129757137682572)) (node (lf 16846332147) (lf 9002641686692668473352) (lf 16846332147) (lf 16846332147))) (node (node (lf 10035172900632860393480) (lf 3252619) (lf 8707908141265799938108) (lf 10035172900632860393480)) (node (lf 133602945179827) (lf 810731503327019032) (lf 133602945179827) (lf 133602945179827)) (node (lf 1777879) (lf 1004406080392364044) (lf 1777879) (lf 1777879)) (node (lf 113643749955258445950943320) (lf 8560280116893024223240) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14429642887) (lf 1116999920173121560) (lf 14429642887) (lf 14429642887)) (node (lf 8120639543) (lf 85768350056476) (lf 8120639543) (lf 8120639543)) (node (lf 12987084341976450695200) (lf 1044957720505810986) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 141304224719037) (lf 9003056020057410568204) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 85835946946058649289785356) (lf 102265520914490) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 516151) (lf 837768493180338228) (lf 516151) (lf 516151)) (node (lf 8121032805) (lf 945864779774967878) (lf 8121032805) (lf 8121032805)) (node (lf 3227925) (lf 7305739406784581795878) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1122313) (lf 3408215) (lf 9003074055346641010738) (lf 1122313)) (node (lf 7046750217) (lf 100063074762768) (lf 7046750217) (lf 7046750217)) (node (lf 16309248211) (lf 122604673818632) (lf 16309248211) (lf 16309248211)) (node (lf 13724918087124272316468) (lf 8117315064743311228936) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 14161191059) (lf 3359103) (lf 8707854113463434182744) (lf 14161191059)) (node (lf 64324987412501) (lf 981868287690915864) (lf 64324987412501) (lf 64324987412501)) (node (lf 50033349713947) (lf 747678908379611156) (lf 50033349713947) (lf 50033349713947)) (node (lf 136905641107641) (lf 6789149493632830849036) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 84628054252196339615170568) (lf 89620667564060) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 16711622809) (lf 9298275991627431346204) (lf 16711622809) (lf 16711622809)) (node (lf 1925351) (lf 1099000916571226162) (lf 1925351) (lf 1925351)) (node (lf 1056863) (lf 6789203541226405904404) (lf 1056863) (lf 1056863))) (node (node (lf 103914386137229) (lf 117658683703382) (lf 103914386137229) (lf 103914386137229)) (node (lf 178127595151426) (lf 981883682330198068) (lf 178127595151426) (lf 178127595151426)) (node (lf 16846266603) (lf 990902975072010314) (lf 16846266603) (lf 16846266603)) (node (lf 3408159) (lf 1044926379994939430) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204357) (lf 3375413) (lf 8117396148228301717546) (lf 1204357)) (node (lf 1319067) (lf 1135043456478969976) (lf 1319067) (lf 1319067)) (node (lf 14564253833) (lf 102261024473146) (lf 14564253833) (lf 14564253833)) (node (lf 16980484331) (lf 1062968266563772504) (lf 16980484331) (lf 16980484331))) (node (node (lf 11476770955) (lf 3440993) (lf 8707809059874974351416) (lf 11476770955)) (node (lf 3020251149) (lf 138546787516432) (lf 3020251149) (lf 3020251149)) (node (lf 1761367) (lf 1004406080123928584) (lf 1761367) (lf 1761367)) (node (lf 8121147495) (lf 6936804508817045258248) (lf 8121147495) (lf 8121147495))) (node (node (lf 99516071190675) (lf 117658683621392) (lf 99516071190675) (lf 99516071190675)) (node (lf 846777897163571348) (lf 810733698323677212) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1567320846489067610) (lf 1044957719029415956) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 16846315739) (lf 6936804511016068513804) (lf 16846315739) (lf 16846315739))) (node (node (lf 7969822190145161560200) (lf 13087146028) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1126003273486385306) (lf 117653516173356) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 958565) (lf 1004413780195098684) (lf 958565) (lf 958565)) (node (lf 8658067569) (lf 9002857866071852417044) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 4630585349) (lf 3547567) (lf 8707836073776157229098) (lf 4630585349)) (node (lf 6509830169) (lf 819740897712504848) (lf 6509830169) (lf 6509830169)) (node (lf 15772246155) (lf 119853210615886) (lf 15772246155) (lf 15772246155)) (node (lf 1657395039200706664) (lf 6124949611188743929864) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 10537246859) (lf 3408241) (lf 8707755018878469062716) (lf 10537246859)) (node (lf 130853293572238) (lf 963853888912719896) (lf 130853293572238) (lf 130853293572238)) (node (lf 9076798002144061571222) (lf 1098953083654496264) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2039929) (lf 9002857859474782650376) (lf 2039929) (lf 2039929))) (node (node (lf 1237015) (lf 819744752580083736) (lf 1237015) (lf 1237015)) (node (lf 100617327796375) (lf 810733702350274588) (lf 100617327796375) (lf 100617327796375)) (node (lf 794719) (lf 1044957720237375526) (lf 794719) (lf 794719)) (node (lf 68726792364093) (lf 990868890010025996) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14698373275) (lf 107214464221236) (lf 14698373275) (lf 14698373275)) (node (lf 12685107381) (lf 138546787516460) (lf 12685107381) (lf 12685107381)) (node (lf 15638257863) (lf 118753631862852) (lf 15638257863) (lf 15638257863)) (node (lf 3350935) (lf 765703200681836582) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764917767) (lf 3293515) (lf 8560136024794692288562) (lf 4764917767)) (node (lf 6912663591) (lf 138546786959376) (lf 6912663591) (lf 6912663591)) (node (lf 12322920488879339945998) (lf 1135024762163953750) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16577880243) (lf 6936642379230459625480) (lf 16577880243) (lf 16577880243))) (node (node (lf 1224996691971768328) (lf 3449251) (lf 990910671452045380) (lf 1224996691971768328)) (node (lf 6863008549520194945170) (lf 8043600154838469885976) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14564384921) (lf 909804096918732812) (lf 14564384921) (lf 14564384921)) (node (lf 113643749955258445145505848) (lf 9003074032256896827400) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 13745439023113) (lf 89620667007004) (lf 13745439023113) (lf 13745439023113)) (node (lf 66524279119897) (lf 963856088607408156) (lf 66524279119897) (lf 66524279119897)) (node (lf 942181) (lf 846774590708875314) (lf 942181) (lf 942181)) (node (lf 139104664527037) (lf 6936723450620822208532) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 85837127663780156267462668) (lf 1135009371618508858) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1515681) (lf 963869282075787316) (lf 1515681) (lf 1515681)) (node (lf 16712016101) (lf 990900776048754758) (lf 16712016101) (lf 16712016101)) (node (lf 3375385) (lf 8560118003799113007142) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1677860873) (lf 3178841) (lf 8117414170323392626744) (lf 1677860873)) (node (lf 7046897673) (lf 102262098051088) (lf 7046897673) (lf 7046897673)) (node (lf 14832836819) (lf 122607895044152) (lf 14832836819) (lf 14832836819)) (node (lf 16712114419) (lf 6567806576947399835656) (lf 16712114419) (lf 16712114419))) (node (node (lf 14161240211) (lf 3506559) (lf 9003056064037875679324) (lf 14161240211)) (node (lf 64325255864341) (lf 1134990677303214104) (lf 64325255864341) (lf 64325255864341)) (node (lf 138003542139091) (lf 1004400583371014164) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445854497302812360920) (lf 8560036924712169029644) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 101715094462613) (lf 1134996726765027356) (lf 101715094462613) (lf 101715094462613)) (node (lf 94905178124558541550665770) (lf 963869282075574316) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1990891) (lf 101161445654584) (lf 1990891) (lf 1990891)) (node (lf 974959) (lf 8560090972305744085012) (lf 974959) (lf 974959))) (node (node (lf 6936696433977169445004) (lf 119859854442586) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1459221259480481796) (lf 1116991671688233012) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040943787) (lf 1062960569982378058) (lf 16040943787) (lf 16040943787)) (node (lf 3522847) (lf 8560262118987189125158) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1204359) (lf 3473719) (lf 846770192997908522) (lf 1204359)) (node (lf 1269911) (lf 810731499300257808) (lf 1269911) (lf 1269911)) (node (lf 1908873) (lf 9298122885732774887482) (lf 1908873) (lf 1908873)) (node (lf 7584211051) (lf 1044957723861254236) (lf 7584211051) (lf 7584211051))) (node (node (lf 11476885643) (lf 3539297) (lf 9002983986652628320312) (lf 11476885643)) (node (lf 59926403964941) (lf 6715317487938654404632) (lf 59926403964941) (lf 59926403964941)) (node (lf 65426915254343) (lf 1004411577682149384) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986667575) (lf 7969822176946659196936) (lf 7986667575) (lf 7986667575))) (node (node (lf 12147925139) (lf 13087014928) (lf 12147925139) (lf 12147925139)) (node (lf 1098981675520925844) (lf 963856087935975452) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 1567320846489067548) (lf 1004396186532397094) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 16846119099) (lf 7969822179145682452492) (lf 16846119099) (lf 16846119099))) (node (node (lf 6107144219) (lf 138549404860460) (lf 6107144219) (lf 6107144219)) (node (lf 33539064504349) (lf 117654187327532) (lf 33539064504349) (lf 33539064504349)) (node (lf 16443613413) (lf 1044957721713770556) (lf 16443613413) (lf 16443613413)) (node (lf 8657969249) (lf 1062930883168206868) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 172037) (lf 3260741) (lf 9003056036550084984874) (lf 172037)) (node (lf 1319065) (lf 85768349646864) (lf 1319065) (lf 1319065)) (node (lf 1663117) (lf 136347495694414) (lf 1663117) (lf 1663117)) (node (lf 7852679219) (lf 6936606350433440595976) (lf 7852679219) (lf 7852679219))) (node (node (lf 1140973579) (lf 3506545) (lf 8707809062073997606972) (lf 1140973579)) (node (lf 32439150206995) (lf 1116976278525018136) (lf 32439150206995) (lf 32439150206995)) (node (lf 66526963769431) (lf 1004393985764278284) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528440295513) (lf 1044909887320522760) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 5838921751) (lf 963859940656201752) (lf 5838921751) (lf 5838921751)) (node (lf 1107986675685277846) (lf 819740900531290140) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1827035) (lf 828755794152849450) (lf 1827035) (lf 1827035)) (node (lf 114852675792889672121417788) (lf 8117540246923703418892) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 18143888187405) (lf 1135006070465912884) (lf 18143888187405) (lf 18143888187405)) (node (lf 139100906021045) (lf 7896026217641687826484) (lf 139100906021045) (lf 139100906021045)) (node (lf 16577781959) (lf 127550328922180) (lf 16577781959) (lf 16577781959)) (node (lf 3326221) (lf 6789203551122010554406) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11208302727) (lf 3457359) (lf 1098976173398458418) (lf 11208302727)) (node (lf 15503515783) (lf 963869282075574288) (lf 15503515783) (lf 15503515783)) (node (lf 50033618214931) (lf 1135026961187078234) (lf 50033618214931) (lf 50033618214931)) (node (lf 2007157) (lf 8707529810309797806088) (lf 2007157) (lf 2007157))) (node (node (lf 5570207763) (lf 3219847) (lf 1062970465587003460) (lf 5570207763)) (node (lf 8929061901273685835922) (lf 9297978751853001097240) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16711884953) (lf 1004421473555382284) (lf 16711884953) (lf 16711884953)) (node (lf 136905775554745) (lf 6789068428839538032652) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 31337759285257) (lf 878301993364799516) (lf 31337759285257) (lf 31337759285257)) (node (lf 101717107974297) (lf 981870487116922908) (lf 101717107974297) (lf 101717107974297)) (node (lf 942187) (lf 1004411580500721714) (lf 942187) (lf 942187)) (node (lf 9445872513900345131196) (lf 8560036929110215540756) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 121506572230805) (lf 119857706909774) (lf 121506572230805) (lf 121506572230805)) (node (lf 1597507) (lf 1116991671688085556) (lf 1597507) (lf 1597507)) (node (lf 8255283307) (lf 1062958370959122502) (lf 8255283307) (lf 8255283307)) (node (lf 3490073) (lf 7453331373773036159014) (lf 3490073) (lf 3490073)))) (node (node (node (lf 83572078723204) (lf 3342681) (lf 891813885987291192) (lf 83572078723204)) (node (lf 58827831877675) (lf 138546787237904) (lf 58827831877675) (lf 58827831877675)) (node (lf 14832787605) (lf 127558314950719) (lf 14832787605) (lf 14832787605)) (node (lf 16443662517) (lf 7969759126551875895304) (lf 16443662517) (lf 16443662517))) (node (node (lf 15944596496403) (lf 107212584452112) (lf 15944596496403) (lf 15944596496403)) (node (lf 7852171285) (lf 9150548914451132366872) (lf 7852171285) (lf 7852171285)) (node (lf 120410684874907) (lf 81370236354580) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445854497302006923448) (lf 6936741460621285212172) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 101715631349909) (lf 102265520603180) (lf 101715631349909) (lf 101715631349909)) (node (lf 103916399648923) (lf 1116991671687872556) (lf 103916399648923) (lf 103916399648923)) (node (lf 1990819) (lf 1004413779926663224) (lf 1990819) (lf 1990819)) (node (lf 2105595) (lf 828743699860488212) (lf 2105595) (lf 2105595))) (node (node (lf 8117414155484147122316) (lf 1135026965952036954) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 56630687883271) (lf 9298276004821570879540) (lf 56630687883271) (lf 56630687883271)) (node (lf 9224444023324234301610) (lf 1004421478253002834) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3309861) (lf 9003056034351061729318) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 155653) (lf 3244331) (lf 9002812842170206535722) (lf 155653)) (node (lf 516129) (lf 136352529055840) (lf 516129) (lf 516129)) (node (lf 98531217821735768159698950) (lf 9150548930943806783542) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 68727060930605) (lf 1062972121699680338) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5033271307) (lf 3539291) (lf 1044936275599589432) (lf 5033271307)) (node (lf 1342130966965346314) (lf 119853210615824) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 16443482261) (lf 1004396184519131144) (lf 16443482261) (lf 16443482261)) (node (lf 136905641205941) (lf 6789203534629336137736) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 29139004465157) (lf 107214463729680) (lf 29139004465157) (lf 29139004465157)) (node (lf 103915996995733) (lf 9298140881439586730008) (lf 103915996995733) (lf 103915996995733)) (node (lf 9224371956933029609626) (lf 945837291984273428) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8389615675) (lf 8707628891700623392780) (lf 8389615675) (lf 8389615675))) (node (node (lf 101715631349897) (lf 117660831105068) (lf 101715631349897) (lf 101715631349897)) (node (lf 102816351084699) (lf 981884780365135916) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852597349) (lf 1062950674377728056) (lf 7852597349) (lf 7852597349)) (node (lf 2056431) (lf 9002839851673342902292) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1597579) (lf 3391803) (lf 9002857878166480322602) (lf 1597579)) (node (lf 1826959) (lf 981868287690473488) (lf 1826959) (lf 1826959)) (node (lf 12175328519692063694914) (lf 1135009369001033786) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 62129856946281) (lf 1062977062656868447) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 24740957921293) (lf 3211625) (lf 9003056044246666379320) (lf 24740957921293)) (node (lf 1400999) (lf 702645112269930520) (lf 1400999) (lf 1400999)) (node (lf 103367511432038939215151126) (lf 972852292678778888) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130743) (lf 846751501300236296) (lf 16712130743) (lf 16712130743))) (node (node (lf 10268876933) (lf 138551552344080) (lf 10268876933) (lf 10268876933)) (node (lf 93696104730989123407855638) (lf 1134992876326191132) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14832853149) (lf 122606687125542) (lf 14832853149) (lf 14832853149)) (node (lf 68727732084797) (lf 846753700323491852) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 10537361547) (lf 98961281540148) (lf 10537361547) (lf 10537361547)) (node (lf 33538661785629) (lf 119854284357676) (lf 33538661785629) (lf 33538661785629)) (node (lf 7047274567) (lf 1099000917242314812) (lf 7047274567) (lf 7047274567)) (node (lf 3187075) (lf 8707836061681529323540) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000375941) (lf 3227975) (lf 8117396152626348228658) (lf 10000375941)) (node (lf 368645) (lf 100059182366736) (lf 368645) (lf 368645)) (node (lf 1810573) (lf 981902374027870294) (lf 1810573) (lf 1810573)) (node (lf 7718199347) (lf 8117197971152999383048) (lf 7718199347) (lf 7718199347))) (node (node (lf 1171595) (lf 3277173) (lf 8560280145480326545468) (lf 1171595)) (node (lf 11289920815357093109778) (lf 7896017195049270280216) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 1549291054346977304) (lf 828739303625916428) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 66528305946681) (lf 8707809033486695284744) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12282159251) (lf 89620399128600) (lf 12282159251) (lf 12282159251)) (node (lf 31339772813337) (lf 9297996768450533867548) (lf 31339772813337) (lf 31339772813337)) (node (lf 12987084341976450695256) (lf 1004418177033715754) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 139105067180221) (lf 8707854071681992327180) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 51129237020685) (lf 1135014320695902262) (lf 51129237020685) (lf 51129237020685)) (node (lf 139100905971869) (lf 837768491972378676) (lf 139100905971869) (lf 139100905971869)) (node (lf 7584161895) (lf 134155384815684) (lf 7584161895) (lf 7584161895)) (node (lf 3490065) (lf 9002812839971183280166) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13355901063) (lf 3277139) (lf 9003001997752602951730) (lf 13355901063)) (node (lf 860199) (lf 1135006070465789968) (lf 860199) (lf 860199)) (node (lf 14698602707) (lf 138546787516512) (lf 14698602707) (lf 14698602707)) (node (lf 68727329300533) (lf 6936723444023752441864) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10134659219) (lf 3473789) (lf 8560262138778398425162) (lf 10134659219)) (node (lf 64325524299827) (lf 9150422813661565763608) (lf 64325524299827) (lf 64325524299827)) (node (lf 51133398278171) (lf 1062972117002059788) (lf 51133398278171) (lf 51133398278171)) (node (lf 141303956283577) (lf 8707529812508821061644) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 84626873552489231146975240) (lf 981891931620196380) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12416622745) (lf 1134992876326617116) (lf 12416622745) (lf 12416622745)) (node (lf 1990885) (lf 1044932977064927282) (lf 1990885) (lf 1990885)) (node (lf 1056891) (lf 8560054943508725055508) (lf 1056891) (lf 1056891))) (node (node (lf 103914654638229) (lf 136350381572174) (lf 103914654638229) (lf 103914654638229)) (node (lf 1630403) (lf 9150548929844295155764) (lf 1630403) (lf 1630403)) (node (lf 8255266891) (lf 1004418179181199434) (lf 8255266891) (lf 8255266891)) (node (lf 3490077) (lf 9002857875967457067046) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 9518817189505810874372) (lf 3227955) (lf 7453313361573549899818) (lf 9518817189505810874372)) (node (lf 188431) (lf 136352529055856) (lf 188431) (lf 188431)) (node (lf 1777863) (lf 1135007169977778230) (lf 1777863) (lf 1777863)) (node (lf 13429788193594314407980) (lf 1044953867785797695) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 5033517067) (lf 3318163) (lf 7969903268128231079992) (lf 5033517067)) (node (lf 129205167022219) (lf 136347495694352) (lf 129205167022219) (lf 129205167022219)) (node (lf 134154915823764) (lf 1004403881100640264) (lf 134154915823764) (lf 134154915823764)) (node (lf 16443547829) (lf 8560090965708674318344) (lf 16443547829) (lf 16443547829))) (node (node (lf 10182836931262867980292) (lf 107214866432016) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 134702859493557) (lf 1116976278525575192) (lf 134702859493557) (lf 134702859493557)) (node (lf 53332555816989) (lf 990873288258060308) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980599019) (lf 8560090967907697573900) (lf 16980599019) (lf 16980599019))) (node (node (lf 7969822190145161576596) (lf 6442999852) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 846779546229620890) (lf 1135007169977434156) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 7315693637) (lf 122608163520572) (lf 7315693637) (lf 7315693637)) (node (lf 1958111) (lf 8117414150532183326740) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1089541) (lf 3277117) (lf 1098971775351947306) (lf 1089541)) (node (lf 2214830097) (lf 1134990677302771728) (lf 2214830097) (lf 2214830097)) (node (lf 99740291233317385788735498) (lf 981902372551442510) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1657386792662171752) (lf 1099008059235991647) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 9887652997286160605194) (lf 3342701) (lf 1044938474622844988) (lf 9887652997286160605194)) (node (lf 1958055) (lf 819738698689380376) (lf 1958055) (lf 1958055)) (node (lf 135804116164759) (lf 1044957718224109576) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577781943) (lf 8117414143935113560072) (lf 16577781943) (lf 16577781943))) (node (node (lf 12147990677) (lf 107212584615960) (lf 12147990677) (lf 12147990677)) (node (lf 135802102669491) (lf 7896017197248293535772) (lf 135802102669491) (lf 135802102669491)) (node (lf 16980353181) (lf 1004421475300212774) (lf 16980353181) (lf 16980353181)) (node (lf 68727329366109) (lf 8707709956493916209164) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14698111123) (lf 98966986031156) (lf 14698111123) (lf 14698111123)) (node (lf 11658617006051033448476) (lf 136347495694380) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 6912794663) (lf 122609103093828) (lf 6912794663) (lf 6912794663)) (node (lf 3293443) (lf 9003074038853966594068) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4764803079) (lf 3195211) (lf 846774591044419634) (lf 4764803079)) (node (lf 1315106070263595012) (lf 6442811408) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 61028197556295) (lf 1117010363385905238) (lf 61028197556295) (lf 61028197556295)) (node (lf 16443662547) (lf 6124985639985762959368) (lf 16443662547) (lf 16443662547))) (node (node (lf 1224988445433233416) (lf 3277175) (lf 9003056046445689634876) (lf 1224988445433233416)) (node (lf 133603213615283) (lf 9150395792063801491480) (lf 133603213615283) (lf 133603213615283)) (node (lf 16711885015) (lf 76972189843468) (lf 16711885015) (lf 16711885015)) (node (lf 113643749955258445950943288) (lf 8707854069482969071624) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14429905047) (lf 1134996726496591896) (lf 14429905047) (lf 14429905047)) (node (lf 66524279136281) (lf 1116978477548552220) (lf 66524279136281) (lf 66524279136281)) (node (lf 12987084341976450662432) (lf 1062972119015325738) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 141304224653533) (lf 9003074034455920082956) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 85837127537679366701088780) (lf 107214866743354) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1548473) (lf 837768494254080052) (lf 1548473) (lf 1548473)) (node (lf 8121098345) (lf 1004418178912763974) (lf 8121098345) (lf 8121098345)) (node (lf 3277077) (lf 7748461264554416341030) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1140924423) (lf 3424599) (lf 846777889579302968) (lf 1140924423)) (node (lf 466953) (lf 1116992771199516688) (lf 466953) (lf 466953)) (node (lf 14698569875) (lf 122605479125012) (lf 14698569875) (lf 14698569875)) (node (lf 13724936101522781798452) (lf 8560036922513145774088) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 12013723795) (lf 3383707) (lf 8707908156658962727000) (lf 12013723795)) (node (lf 4094107701) (lf 83569326800920) (lf 4094107701) (lf 4094107701)) (node (lf 104575551798932480008470554) (lf 1004393986301149204) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 141303956185305) (lf 6936723446222775697420) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 84628054252200188107210760) (lf 107212853608476) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1116994424628740248) (lf 819754091852234796) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1990887) (lf 846777889243758648) (lf 1990887) (lf 1990887)) (node (lf 1007735) (lf 6936777493816350752788) (lf 1007735) (lf 1007735))) (node (node (lf 121506572181645) (lf 117660831187030) (lf 121506572181645) (lf 121506572181645)) (node (lf 178125514752004) (lf 9150566944242804670516) (lf 178125514752004) (lf 178125514752004)) (node (lf 15906726091) (lf 1004423676739420234) (lf 15906726091) (lf 15906726091)) (node (lf 3440927) (lf 1062940778772856870) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1335429) (lf 3391797) (lf 8560118005998136262698) (lf 1335429)) (node (lf 1319063) (lf 1135043458626453624) (lf 1319063) (lf 1319063)) (node (lf 15637995657) (lf 1116994970222968890) (lf 15637995657) (lf 15637995657)) (node (lf 16980484325) (lf 1062972122102333528) (lf 16980484325) (lf 16980484325))) (node (node (lf 13624254603) (lf 3473761) (lf 8117540271112959230008) (lf 13624254603)) (node (lf 7315234859) (lf 1135043453861691408) (lf 7315234859) (lf 7315234859)) (node (lf 48934106587207) (lf 74773166587912) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147479) (lf 828737102790721544) (lf 8121147479) (lf 8121147479))) (node (node (lf 10268876947) (lf 117660831105040) (lf 10268876947) (lf 10268876947)) (node (lf 1098981675520925874) (lf 819740897712635932) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1567305453124927516) (lf 1062930883168428052) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 16846315707) (lf 828739301813977100) (lf 16846315707) (lf 16846315707))) (node (node (lf 1269787) (lf 136350381572140) (lf 1269787) (lf 1269787)) (node (lf 1126002723126591642) (lf 6443089964) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 827461) (lf 1004418178241675324) (lf 827461) (lf 827461)) (node (lf 8658067553) (lf 972858889278619668) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1409392645) (lf 3178821) (lf 8560280135584721895466) (lf 1409392645)) (node (lf 6509830161) (lf 85767141687312) (lf 6509830161) (lf 6509830161)) (node (lf 1053962173196812426) (lf 1117012562409111630) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1990771) (lf 6272523563778688778248) (lf 1990771) (lf 1990771))) (node (node (lf 10537246853) (lf 3441009) (lf 8560199080687033729084) (lf 10537246853)) (node (lf 1466419) (lf 981868287690637336) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061472918) (lf 1099000913752653832) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66528440393833) (lf 909801896486141960) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 3691192343) (lf 837759151089598488) (lf 3691192343) (lf 3691192343)) (node (lf 135801968418983) (lf 9150395794262824747036) (lf 135801968418983) (lf 135801968418983)) (node (lf 778331) (lf 1062972118746890278) (lf 778331) (lf 778331)) (node (lf 114852675792889672658419804) (lf 1044912086343778316) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 8043618171440365453450) (lf 1116991674574110772) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12685107357) (lf 1135043453861691436) (lf 12685107357) (lf 12685107357)) (node (lf 15638257831) (lf 122610042732612) (lf 15638257831) (lf 15638257831)) (node (lf 3293449) (lf 8560054953404329705510) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4765048839) (lf 3342667) (lf 8707709977384637136946) (lf 4765048839)) (node (lf 1324114369164140550) (lf 819754091852234768) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 12322920488879339913230) (lf 9298276023513268551766) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16846315731) (lf 666607516205088776) (lf 16846315731) (lf 16846315731))) (node (node (lf 1204243) (lf 3473785) (lf 1044953867785797700) (lf 1204243)) (node (lf 8929061901273753084066) (lf 819738701508034584) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 136903762043033) (lf 945832893937762316) (lf 136903762043033) (lf 136903762043033)) (node (lf 113643749955257345633878072) (lf 6124985642184786214924) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 48929945346069) (lf 107212853051420) (lf 48929945346069) (lf 48929945346069)) (node (lf 8120639513) (lf 963856089681149980) (lf 8120639513) (lf 8120639513)) (node (lf 876647) (lf 1004406082942500914) (lf 876647) (lf 876647)) (node (lf 139104664395965) (lf 747678906567671828) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 85837127663781805736230924) (lf 1135014320964337722) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 2105529) (lf 981883680853704756) (lf 2105529) (lf 2105529)) (node (lf 136355080093924) (lf 1004423676470984774) (lf 136355080093924) (lf 136355080093924)) (node (lf 3408153) (lf 8707691956389057855526) (lf 3408153) (lf 3408153)))) (node (node (node (lf 9739988966106397196292) (lf 3211609) (lf 8560136028093227171896) (lf 9739988966106397196292)) (node (lf 1333122668064718856) (lf 1116994970222805008) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 16443449555) (lf 122608163479612) (lf 16443449555) (lf 16443449555)) (node (lf 136905641320629) (lf 6789167505832317108232) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 14161436819) (lf 3539327) (lf 9003074078436385194076) (lf 14161436819)) (node (lf 4094074901) (lf 8043744270026546003992) (lf 4094074901) (lf 4094074901)) (node (lf 121510733439131) (lf 828743701672427540) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445854497302812360888) (lf 8707610877302113878028) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 119307280507029) (lf 98966985670700) (lf 119307280507029) (lf 119307280507029)) (node (lf 94905178124558541550665754) (lf 981883680853491756) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925315) (lf 122607895085112) (lf 1925315) (lf 1925315)) (node (lf 909407) (lf 8707664924895688933396) (lf 909407) (lf 909407))) (node (node (lf 8117288054694580748428) (lf 119857707090010) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1630279) (lf 1135006070466150452) (lf 1630279) (lf 1630279)) (node (lf 16846250187) (lf 1062972121162809418) (lf 16846250187) (lf 16846250187)) (node (lf 3178789) (lf 8560280133385698639910) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335431) (lf 3506487) (lf 7969840210036866383914) (lf 1335431)) (node (lf 1269903) (lf 819738698689216528) (lf 1269903) (lf 1269903)) (node (lf 15638143113) (lf 981886980865081402) (lf 15638143113) (lf 15638143113)) (node (lf 7584211047) (lf 1062970465587028060) (lf 7584211047) (lf 7584211047))) (node (node (lf 13624369291) (lf 3162467) (lf 8560280143281303289912) (lf 13624369291)) (node (lf 4094009357) (lf 702645109988229144) (lf 4094009357) (lf 4094009357)) (node (lf 48934106488855) (lf 909801897895477256) (lf 48934106488855) (lf 48934106488855)) (node (lf 113038991888536552793096246) (lf 8117396129536604045320) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 86321931657349) (lf 10939662352) (lf 86321931657349) (lf 86321931657349)) (node (lf 1499191) (lf 981870486713892892) (lf 1499191) (lf 1499191)) (node (lf 1810651) (lf 1004400584578973734) (lf 1810651) (lf 1810651)) (node (lf 9298289549712696230074) (lf 8117396131735627300876) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3959644179) (lf 138551552344108) (lf 3959644179) (lf 3959644179)) (node (lf 68723570860085) (lf 117655261069356) (lf 68723570860085) (lf 68723570860085)) (node (lf 134156258181349) (lf 1062952873400983612) (lf 134156258181349) (lf 134156258181349)) (node (lf 17249050873) (lf 1098959680724041748) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4630683653) (lf 3293509) (lf 9003074050948594499626) (lf 4630683653)) (node (lf 1368227) (lf 85769423388688) (lf 1368227) (lf 1368227)) (node (lf 15906611403) (lf 138546787385422) (lf 15906611403) (lf 15906611403)) (node (lf 7986896979) (lf 630578719186059272) (lf 7986896979) (lf 7986896979))) (node (node (lf 1140973575) (lf 3539313) (lf 8117540273311982485564) (lf 1140973575)) (node (lf 63225878454323) (lf 1134990677302935576) (lf 63225878454323) (lf 63225878454323)) (node (lf 53332287348761) (lf 1004396184787566604) (lf 53332287348761) (lf 53332287348761)) (node (lf 70926621122665) (lf 1062924286098440200) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10268893331) (lf 963877532842246168) (lf 10268893331) (lf 10268893331)) (node (lf 1107986675685179542) (lf 819740901605031964) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1827031) (lf 1004403883382341674) (lf 1827031) (lf 1827031)) (node (lf 139105067245805) (lf 8560262104693537964044) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 51129505521685) (lf 100066497511478) (lf 51129505521685) (lf 51129505521685)) (node (lf 139100906021021) (lf 819754094670823476) (lf 139100906021021) (lf 139100906021021)) (node (lf 16577781927) (lf 127558314950724) (lf 16577781927) (lf 16577781927)) (node (lf 3375377) (lf 6936777503711955402790) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13355786375) (lf 3490127) (lf 8117459203021131530290) (lf 13355786375)) (node (lf 127005875298439) (lf 981883680853491728) (lf 127005875298439) (lf 127005875298439)) (node (lf 12470512453668972421186) (lf 1117012562409291866) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 68727597867123) (lf 9002677715489687502856) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5570224147) (lf 3375485) (lf 1062977062656868420) (lf 5570224147)) (node (lf 1482805) (lf 7896044216647034552344) (lf 1482805) (lf 1482805)) (node (lf 16711884953) (lf 990868890211549196) (lf 16711884953) (lf 16711884953)) (node (lf 136905775456473) (lf 6936642381429482881036) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 48929945329673) (lf 837759151358033948) (lf 48929945329673) (lf 48929945329673)) (node (lf 136901614297269) (lf 981870488190664732) (lf 136901614297269) (lf 136901614297269)) (node (lf 942147) (lf 1004413779524010034) (lf 942147) (lf 942147)) (node (lf 9445872513900345000124) (lf 9002758786880050085908) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 103914386186381) (lf 10939531342) (lf 103914386186381) (lf 103914386186381)) (node (lf 565315) (lf 1135006070466002996) (lf 565315) (lf 565315)) (node (lf 7315742795) (lf 1062972120894373958) (lf 7315742795) (lf 7315742795)) (node (lf 3375389) (lf 7969840207837843128358) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1138699) (lf 3359067) (lf 909828284765208632) (lf 1138699)) (node (lf 1342104577746755594) (lf 117654187327504) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 16443400341) (lf 1004379691844468744) (lf 16443400341) (lf 16443400341)) (node (lf 139104933028069) (lf 8117333079141820743688) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 29138736029715) (lf 107212852920336) (lf 29138736029715) (lf 29138736029715)) (node (lf 93091568025198314593337364) (lf 9298122867041077215256) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 138003407855771) (lf 122605479165972) (lf 138003407855771) (lf 138003407855771)) (node (lf 9445854496202495295672) (lf 765688907030675468) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 119307817394325) (lf 107214866432044) (lf 119307817394325) (lf 119307817394325)) (node (lf 138001394393267) (lf 1135006070465789996) (lf 138001394393267) (lf 138001394393267)) (node (lf 1597603) (lf 1004418177973239864) (lf 1597603) (lf 1597603)) (node (lf 2105591) (lf 7453313349478921994260) (lf 2105591) (lf 2105591))) (node (node (lf 8117414157133615890572) (lf 10939662432) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12027736550504854511682) (lf 837769592691966006) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1941613) (lf 1004423677276291154) (lf 1941613) (lf 1941613)) (node (lf 3326245) (lf 9003074048749571244070) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 90119) (lf 3309867) (lf 6936804527508742930474) (lf 90119)) (node (lf 221207) (lf 138549404860512) (lf 221207) (lf 221207)) (node (lf 15503909063) (lf 981884780768084022) (lf 15503909063) (lf 15503909063)) (node (lf 13429788193594314408036) (lf 1099000918718709842) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 2885804043) (lf 3178845) (lf 1062950674377506872) (lf 2885804043)) (node (lf 12550758539) (lf 1117012562409111568) (lf 12550758539) (lf 12550758539)) (node (lf 134155184308434) (lf 801715506838388744) (lf 134155184308434) (lf 134155184308434)) (node (lf 16712114357) (lf 6936777487219280986120) (lf 16712114357) (lf 16712114357))) (node (node (lf 10182728842672787832836) (lf 100066497314832) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 134702859460787) (lf 83570400690200) (lf 134702859460787) (lf 134702859460787)) (node (lf 9224371956382669815962) (lf 1004418175557320724) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8255332443) (lf 9002776796880513089548) (lf 8255332443) (lf 8255332443))) (node (node (lf 119309428007049) (lf 119857706909740) (lf 119309428007049) (lf 119309428007049)) (node (lf 138001260109995) (lf 100062001020972) (lf 138001260109995) (lf 138001260109995)) (node (lf 7047258181) (lf 1062972119954849848) (lf 7047258181) (lf 7047258181)) (node (lf 2056415) (lf 846758098370002964) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1335443) (lf 3440955) (lf 972870983906525226) (lf 1335443)) (node (lf 999887088542466190) (lf 83569326358544) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 12175256455500754599946) (lf 1116994970223247418) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 70926084186217) (lf 1062977070374420584) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 24740957888517) (lf 3178861) (lf 9003074058645175894072) (lf 24740957888517)) (node (lf 1400975) (lf 9150287705672744402968) (lf 1400975) (lf 1400975)) (node (lf 103367511432038939215052822) (lf 1004421473286946824) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577880279) (lf 7305757404690416893960) (lf 16577880279) (lf 16577880279))) (node (node (lf 12147957909) (lf 734172511369134104) (lf 12147957909) (lf 12147957909)) (node (lf 93696104730989123407757334) (lf 6715425576528734748700) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 139103053766813) (lf 1004411579695415334) (lf 139103053766813) (lf 139103053766813)) (node (lf 70926889558125) (lf 7969840193544191967244) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12550643867) (lf 107214463942708) (lf 12550643867) (lf 12550643867)) (node (lf 68723570810925) (lf 1117012562409111596) (lf 68723570810925) (lf 68723570810925)) (node (lf 7047274535) (lf 108858027065412) (lf 7047274535) (lf 7047274535)) (node (lf 3219847) (lf 9002983966861419020308) (lf 3219847) (lf 3219847)))) (node (node (node (lf 81373256810629) (lf 3260743) (lf 8560118010396182773810) (lf 81373256810629)) (node (lf 827437) (lf 102258474057744) (lf 827437) (lf 827437)) (node (lf 1941645) (lf 9150566962934502342742) (lf 1941645) (lf 1941645)) (node (lf 111830139851395719213236274) (lf 8559919828922833928200) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1171591) (lf 3309941) (lf 8707854098070271393852) (lf 1171591)) (node (lf 102816619602099) (lf 8043591147639215128600) (lf 102816619602099) (lf 102816619602099)) (node (lf 1549304248486510616) (lf 1004403881369075724) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 70926621024345) (lf 8560262102494514708488) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 14429642899) (lf 107212585173016) (lf 14429642899) (lf 14429642899)) (node (lf 66524279136309) (lf 963856087936253980) (lf 66524279136309) (lf 66524279136309)) (node (lf 12986944728738600517664) (lf 1004421475568648234) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 141304224719085) (lf 9003001976861882023948) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 51131384569877) (lf 102265520767034) (lf 51131384569877) (lf 51131384569877)) (node (lf 1135011022429913244) (lf 7896044232040197341236) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 8121032807) (lf 909835982755938374) (lf 8121032807) (lf 8121032807)) (node (lf 3522833) (lf 6936804525309719674918) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13356032135) (lf 3342675) (lf 8707908135768241799218) (lf 13356032135)) (node (lf 3825524745) (lf 963870381587218448) (lf 3825524745) (lf 3825524745)) (node (lf 16309215443) (lf 1135043453861691488) (lf 16309215443) (lf 16309215443)) (node (lf 13724936103172250681444) (lf 747672309497905160) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10403094675) (lf 3506557) (lf 8560262143176444936274) (lf 10403094675)) (node (lf 3557187605) (lf 9297996766251510611992) (lf 3557187605) (lf 3557187605)) (node (lf 67626206978123) (lf 1098955282677751820) (lf 67626206978123) (lf 67626206978123)) (node (lf 136905641238745) (lf 9002677717688710758412) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 84628054144109948558278664) (lf 89620667432988) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 16711622837) (lf 1116978477548830748) (lf 16711622837) (lf 16711622837)) (node (lf 1876163) (lf 1044957721042681906) (lf 1876163) (lf 1876163)) (node (lf 1056887) (lf 8707628896098669903892) (lf 1056887) (lf 1056887))) (node (node (lf 121506840682645) (lf 138549404860494) (lf 121506840682645) (lf 121506840682645)) (node (lf 1663171) (lf 9298122882434240004148) (lf 1663171) (lf 1663171)) (node (lf 7181262891) (lf 972888576562495562) (lf 7181262891) (lf 7181262891)) (node (lf 3522845) (lf 972868784883269670) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1106053) (lf 3309875) (lf 7748461266753439596586) (lf 1106053)) (node (lf 778255) (lf 138549404860528) (lf 778255) (lf 778255)) (node (lf 1908935) (lf 1116992771199991862) (lf 1908935) (lf 1908935)) (node (lf 13429788191944845590572) (lf 1044953867785855064) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9597722763) (lf 3375457) (lf 8707773031077955321912) (lf 9597722763)) (node (lf 1053944578863022218) (lf 138546787385360) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 134155184259220) (lf 846751500964691976) (lf 134155184259220) (lf 134155184259220)) (node (lf 9298276040563618513076) (lf 8707664918298619166728) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10182836931263069331460) (lf 10939383824) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 134702591025301) (lf 1134990677303492632) (lf 134702591025301) (lf 134702591025301)) (node (lf 68725718605853) (lf 1004423673115541524) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599003) (lf 8707664920497642422284) (lf 16980599003) (lf 16980599003))) (node (node (lf 7969822186296669536392) (lf 13087014956) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1126003273486450858) (lf 102261024309292) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 893029) (lf 891816086688284732) (lf 893029) (lf 893029)) (node (lf 1153058960071049438) (lf 8560136008302017871892) (lf 1153058960071049438) (lf 1153058960071049438)))) (node (node (node (lf 1409359877) (lf 3309885) (lf 8117540263416377835562) (lf 1409359877)) (node (lf 6509830173) (lf 85764859985936) (lf 6509830173) (lf 6509830173)) (node (lf 15772377291) (lf 117654187327566) (lf 15772377291) (lf 15772377291)) (node (lf 1657395039200723052) (lf 1099008066416705644) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 9887652997285959254020) (lf 3285391) (lf 1062952873400762428) (lf 9887652997285959254020)) (node (lf 1958031) (lf 837753097467297816) (lf 1958031) (lf 1958031)) (node (lf 9076798002144061571270) (lf 1062924286098661384) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577650871) (lf 8560136001704948105224) (lf 16577650871) (lf 16577650871))) (node (node (lf 12147925125) (lf 810737553325326360) (lf 12147925125) (lf 12147925125)) (node (lf 101717107859607) (lf 8043591149838238384156) (lf 101717107859607) (lf 101717107859607)) (node (lf 16980353181) (lf 1004423674323501094) (lf 16980353181) (lf 16980353181)) (node (lf 68727329366077) (lf 9002857861673805905932) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12550627467) (lf 107214464090164) (lf 12550627467) (lf 12550627467)) (node (lf 11658900734477227950124) (lf 138546787385388) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 16040927463) (lf 115455096930372) (lf 16040927463) (lf 16040927463)) (node (lf 3318163) (lf 6789167522324991524902) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2617368583) (lf 3244363) (lf 7969840214434912895026) (lf 2617368583)) (node (lf 1368103) (lf 7516553232) (lf 1368103) (lf 1368103)) (node (lf 43435743043599) (lf 1135024762163822678) (lf 43435743043599) (lf 43435743043599)) (node (lf 16443662515) (lf 6567707497755597504520) (lf 16443662515) (lf 16443662515))) (node (node (lf 1224996691971784716) (lf 3375481) (lf 9003074060844199149628) (lf 1224996691971784716)) (node (lf 102816619585683) (lf 9297969744653746339864) (lf 102816619585683) (lf 102816619585683)) (node (lf 14564384921) (lf 122604942295052) (lf 14564384921) (lf 14564384921)) (node (lf 113643749955258445950812216) (lf 8707908112678497615880) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 7896026202252887867526) (lf 1134990677303123992) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3825639449) (lf 1134992876326469660) (lf 3825639449) (lf 3825639449)) (node (lf 843877) (lf 1099000916034355242) (lf 843877) (lf 843877)) (node (lf 141304224653501) (lf 6567788569145960087572) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 85837127663781805736280084) (lf 102265521045562) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1548449) (lf 9150422829054728552500) (lf 1548449) (lf 1548449)) (node (lf 13282196226605860044900) (lf 972886377539240006) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3293461) (lf 7969822193439333613606) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1677795335) (lf 3490135) (lf 7748479288848530505784) (lf 1677795335)) (node (lf 860217) (lf 102259816349712) (lf 860217) (lf 860217)) (node (lf 133605361344659) (lf 122606687084582) (lf 133605361344659) (lf 133605361344659)) (node (lf 13724936103172250566708) (lf 8707610875103090622472) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 14161207443) (lf 3441023) (lf 9003074076237361938520) (lf 14161207443)) (node (lf 3825639445) (lf 83570400542744) (lf 3825639445) (lf 3825639445)) (node (lf 104576584825608357357961242) (lf 1004396185324437524) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141303956185273) (lf 747674508521160716) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 84628054252200188107194376) (lf 1116982328255512604) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1531963) (lf 837768490630152236) (lf 1531963) (lf 1531963)) (node (lf 1892547) (lf 1004406083345154104) (lf 1892547) (lf 1892547)) (node (lf 1007727) (lf 801722102096216084) (lf 1007727) (lf 1007727))) (node (node (lf 121508719730837) (lf 117658683834454) (lf 121508719730837) (lf 121508719730837)) (node (lf 1459221259480481796) (lf 9298140896832749518900) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15906726059) (lf 1044946171204460618) (lf 15906726059) (lf 15906726059)) (node (lf 3473695) (lf 1098969576328691750) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1597573) (lf 3359031) (lf 8707691958588081111082) (lf 1597573)) (node (lf 1319055) (lf 702645106632753168) (lf 1319055) (lf 1319055)) (node (lf 1908953) (lf 963872581281824826) (lf 1908953) (lf 1908953)) (node (lf 138554371817700) (lf 1099000919121363032) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 11476787339) (lf 3490145) (lf 8560262128882793775160) (lf 11476787339)) (node (lf 33538124898317) (lf 702645107706527768) (lf 33538124898317) (lf 33538124898317)) (node (lf 65426915254355) (lf 122604673859592) (lf 65426915254355) (lf 65426915254355)) (node (lf 8121147447) (lf 7453313342881852227592) (lf 8121147447) (lf 8121147447))) (node (node (lf 99516339626131) (lf 119859854393360) (lf 99516339626131) (lf 99516339626131)) (node (lf 1098979476296319124) (lf 837755296490553372) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 12839492374438441861148) (lf 1062972117538930708) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16846250203) (lf 7453313345080875483148) (lf 16846250203) (lf 16846250203))) (node (node (lf 1946378259) (lf 136347495456812) (lf 1946378259) (lf 1946378259)) (node (lf 1548349) (lf 136347495546924) (lf 1548349) (lf 1548349)) (node (lf 15906709733) (lf 1004421476776607804) (lf 15906709733) (lf 15906709733)) (node (lf 8658034801) (lf 990873288056537108) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 106501) (lf 3195205) (lf 8707854088174666743850) (lf 106501)) (node (lf 10805813401) (lf 963856087935844368) (lf 10805813401) (lf 10805813401)) (node (lf 1810635) (lf 1135026961187029070) (lf 1810635) (lf 1810635)) (node (lf 8255348851) (lf 6567671468958578475016) (lf 8255348851) (lf 8255348851))) (node (node (lf 85771370446980) (lf 3457393) (lf 8707773033276978577468) (lf 85771370446980)) (node (lf 32439284441139) (lf 83569326522392) (lf 32439284441139) (lf 32439284441139)) (node (lf 9076798001593970114710) (lf 666609717040283660) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528440393817) (lf 972852292208853000) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 5838675991) (lf 89620398850072) (lf 5838675991) (lf 5838675991)) (node (lf 828762948696850582) (lf 9297969746852769595420) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 778327) (lf 1099000915765919782) (lf 778327) (lf 778327)) (node (lf 114852675792889672658419772) (lf 1062926485121695756) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1286173) (lf 1116999922052169780) (lf 1286173) (lf 1286173)) (node (lf 16980091067) (lf 6863008549512073887796) (lf 16980091067) (lf 16980091067)) (node (lf 16040911047) (lf 120952655151172) (lf 16040911047) (lf 16040911047)) (node (lf 3244301) (lf 8707628905994274553894) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9597689991) (lf 3359055) (lf 9002857882564526833714) (lf 9597689991)) (node (lf 12282290311) (lf 837768490630152208) (lf 12282290311) (lf 12282290311)) (node (lf 1728595) (lf 119854284406874) (lf 1728595) (lf 1728595)) (node (lf 16846315699) (lf 8117233999950018412552) (lf 16846315699) (lf 16846315699))) (node (node (lf 1543675923) (lf 3506553) (lf 1098997064119550020) (lf 1543675923)) (node (lf 8929043885775664726162) (lf 819738702581776408) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 2040025) (lf 1004418175020449804) (lf 2040025) (lf 2040025)) (node (lf 136905775554793) (lf 6272559594774731063308) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 18143619751945) (lf 810737553593761820) (lf 18143619751945) (lf 18143619751945)) (node (lf 11511308765289750364184) (lf 9150548916650155622428) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 942183) (lf 97862910771250) (lf 942183) (lf 942183)) (node (lf 139104127525053) (lf 7969741118750436147220) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 86322065875085) (lf 117658683621454) (lf 86322065875085) (lf 86322065875085)) (node (lf 2105505) (lf 98962489589812) (lf 2105505) (lf 2105505)) (node (lf 1925227) (lf 1044943972181205062) (lf 1925227) (lf 1925227)) (node (lf 3424537) (lf 9002839861568947552294) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10268778631) (lf 3277145) (lf 8707709980683172020280) (lf 10268778631)) (node (lf 1400875) (lf 1135009369000722448) (lf 1400875) (lf 1400875)) (node (lf 14564352149) (lf 122608834625599) (lf 14564352149) (lf 14564352149)) (node (lf 16980549875) (lf 6936741458422261956616) (lf 16980549875) (lf 16980549875))) (node (node (lf 7748434236364146507923) (lf 10939293712) (lf 9003074085033454960744) (lf 7748434236364146507923)) (node (lf 7852236853) (lf 963853889584152600) (lf 7852236853) (lf 7852236853)) (node (lf 138003542139035) (lf 1004403881905946644) (lf 138003542139035) (lf 138003542139035)) (node (lf 9445854497302812229816) (lf 9002758782482003574796) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 101715094462601) (lf 100066497314860) (lf 101715094462601) (lf 101715094462601)) (node (lf 94905178124558541550600218) (lf 98962489376812) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925283) (lf 891813887665029176) (lf 1925283) (lf 1925283)) (node (lf 909375) (lf 9002812830075578630164) (lf 909375) (lf 909375))) (node (node (lf 8117414157133615939732) (lf 119859854573658) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 56630687948871) (lf 1116991671688364084) (lf 56630687948871) (lf 56630687948871)) (node (lf 16846250155) (lf 1098989367538212938) (lf 16846250155) (lf 16846250155)) (node (lf 3227941) (lf 9003001991155533185062) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1597575) (lf 3522871) (lf 8117414162626811232298) (lf 1597575)) (node (lf 1826971) (lf 837753097467133968) (lf 1826971) (lf 1826971)) (node (lf 127557845958792) (lf 9298140900131284402234) (lf 127557845958792) (lf 127557845958792)) (node (lf 7584211023) (lf 1062972122370768988) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624500363) (lf 3260771) (lf 8707854095871248138296) (lf 13624500363)) (node (lf 7315365933) (lf 7895909108658213191704) (lf 7315365933) (lf 7315365933)) (node (lf 65426781003847) (lf 1004413776705437704) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712130803) (lf 8560117987306438590472) (lf 16712130803) (lf 16712130803))) (node (node (lf 99516339658901) (lf 13087146000) (lf 99516339658901) (lf 99516339658901)) (node (lf 31339772796967) (lf 85768349777948) (lf 31339772796967) (lf 31339772796967)) (node (lf 16980353243) (lf 1004403883113906214) (lf 16980353243) (lf 16980353243)) (node (lf 2072701) (lf 8560117989505461846028) (lf 2072701) (lf 2072701))) (node (node (lf 3959644171) (lf 819754099167117364) (lf 3959644171) (lf 3959644171)) (node (lf 33539064438813) (lf 1117010363385823276) (lf 33539064438813) (lf 33539064438813)) (node (lf 1892455) (lf 1062972120223285308) (lf 1892455) (lf 1892455)) (node (lf 2105597) (lf 9002902902068126203924) (lf 2105597) (lf 2105597)))) (node (node (node (lf 565253) (lf 3342661) (lf 6936804531906789441586) (lf 565253)) (node (lf 1400995) (lf 1116978477548142608) (lf 1400995) (lf 1400995)) (node (lf 14832722061) (lf 138546787516494) (lf 14832722061) (lf 14832722061)) (node (lf 7986896947) (lf 7453115184498247565320) (lf 7986896947) (lf 7986896947))) (node (node (lf 5301739535) (lf 3539315) (lf 8560262131081817030716) (lf 5301739535)) (node (lf 32439284424723) (lf 6715425574329711493144) (lf 32439284424723) (lf 32439284424723)) (node (lf 66526426882073) (lf 801717705861644300) (lf 66526426882073) (lf 66526426882073)) (node (lf 70926621122649) (lf 1098953083654275080) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 10268893319) (lf 981874339165716504) (lf 10268893319) (lf 10268893319)) (node (lf 1107986125593821334) (lf 9150404801462079504412) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 70925010313305) (lf 122606955561002) (lf 70925010313305) (lf 70925010313305)) (node (lf 139105067245789) (lf 8707836057283482812428) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 51129505521677) (lf 107214598307894) (lf 51129505521677) (lf 51129505521677)) (node (lf 12685058205) (lf 819754095744565300) (lf 12685058205) (lf 12685058205)) (node (lf 15503777959) (lf 129749620613188) (lf 15503777959) (lf 15503777959)) (node (lf 3408145) (lf 801731997700866086) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11208351879) (lf 3162451) (lf 9002920932959310135346) (lf 11208351879)) (node (lf 1035927981061849222) (lf 98962489376784) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12470404365078690807826) (lf 1135026961187209306) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 68727329415221) (lf 6272640657369000624136) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 3422773267) (lf 3391869) (lf 1099005860212703300) (lf 3422773267)) (node (lf 3825639475) (lf 8043618169236979400728) (lf 3825639475) (lf 3825639475)) (node (lf 1794139) (lf 1004423672578670604) (lf 1794139) (lf 1794139)) (node (lf 136905775456441) (lf 666609715228344332) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 48932092846101) (lf 89620667285532) (lf 48932092846101) (lf 48932092846101)) (node (lf 12416639129) (lf 9150566931048665137180) (lf 12416639129) (lf 12416639129)) (node (lf 13060808272824844976194) (lf 1004418177570586674) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 9445872513899808129212) (lf 6567806583544469602324) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 121506572230797) (lf 13087014990) (lf 121506572230797) (lf 121506572230797)) (node (lf 581699) (lf 8043744285419708792884) (lf 581699) (lf 581699)) (node (lf 7315742763) (lf 1098987168514957382) (lf 7315742763) (lf 7315742763)) (node (lf 3391773) (lf 8117414160427787976742) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1006739467) (lf 3391835) (lf 945857082321043512) (lf 1006739467)) (node (lf 1342130966965354539) (lf 117655261069328) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 16443482329) (lf 666607518017028104) (lf 16443482329) (lf 16443482329)) (node (lf 16980582645) (lf 8560054936911655288840) (lf 16980582645) (lf 16980582645))) (node (node (lf 29139004465171) (lf 10939105296) (lf 29139004465171) (lf 29139004465171)) (node (lf 103916265447603) (lf 981868288093667352) (lf 103916265447603) (lf 103916265447603)) (node (lf 9224371956933029675210) (lf 891794096455729172) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056315) (lf 7969759128750899150860) (lf 2056315) (lf 2056315))) (node (node (lf 101715094446217) (lf 10939383852) (lf 101715094446217) (lf 101715094446217)) (node (lf 103916399583387) (lf 837769590141796396) (lf 103916399583387) (lf 103916399583387)) (node (lf 8929278100447367282850) (lf 1004421476508172344) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2105583) (lf 7969822183543728963604) (lf 2105583) (lf 2105583))) (node (node (lf 270363) (lf 7516979267) (lf 270363) (lf 270363)) (node (lf 12027664488512300269574) (lf 100062001217590) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 68727060930667) (lf 1044950569250971730) (lf 68727060930667) (lf 68727060930667)) (node (lf 3162407) (lf 6789203553321033809962) (lf 3162407) (lf 3162407)))))))
set_option maxRecDepth 524288 in
private def p40598 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f3e44687cea397166c3a9868ea3930f740e291510f4a471e41f87d190621f428e2c56b0ada1c728e1c5630aca1c72885c5bf221547062cb85b522fd46fe3c2878304b20cfc8dec2210565096e3c2825b056546ee3cf875ea373237c47088b2a36f14cc3cd854aa36b162c397860ea367163c2ef808322e60a048d8d11f0fe946be8bf879d0f1d46b61f2853d081546ae36f86ef0f1d46a604682809017236440551a784da098c7e441938b26163c870418f831e08540c951a581ea11c2192c3cb06490fbe01983eea3470ca488551a18a66152c0e6919d9122465647087dea32308ec8c7c143032146163cd85330c3e11548c1c6312247448c42b517f8e1a1c2c2bf510b847a442a8b7c5990cfe17528b5c5990dd217528b1c70f0a4e1d7a8afc19b09e14566389846b0a05225e44c8896a2af0114072802aa23b050411d835f0321425638481a106e93dfe29d871b0f1d22a626b85d10de5200e33f875c83fb196407a82d683f707ec10981fc8f53157c8ca860e8f4b0bac37ec0d9021916062d6805508050fae2b285690b020fac84b85970b324264840909b007e458c78d916b109641c437e824d231e0b74174915f208620d441c82d90f4a1ea41b78379100622a480885df0506183c046872d211a10fc84a46fd8b020fac84b85972132166484d9081007e45ac425907122c63c6c2b485671afe0a548ab86fd230a40447e7837f04c60a9c74d804122ea45fc113910d00f5212e17b829f04990fae1f591548dfb0a5415290108df31bf43be86f88f5f45e43fb47ab90d223b43e9455d8e5a183a1f5d08122b2426c88e863b208618e4848855d0ab61eac03e8021002216042b385651afe45bc1f58835107a1e943d7884b0ff63dfc78d80950122023c049908d202210ac26f918308e212448c8907103d60c140738143233946664208834a2df3dfc78d84492331447684083dd23061eac00c801122b2426c2c085670ac235fc8cd8835107a1e943d7889d0ff63dfc78d80950122023c049908d202246442f390710abe1694845840b223a01ea7bfc58122b2426c3d59081233620f43d787fb10721ea43db91831efe42348b788350f4a200c03e8293233f179c1404f7f80fa00840088d7f013e027404c9011052602bc8a5824d036e3dfc16e9153026146760bc8226a3370f741f55199a2b2170c2ce51978abe465645388d911391eae3d59080a30f1cb433651858ad2158c14a9186a2e700dc150824c8f9b177430547ab807e0f748ac909b0f5601040218f1b1efe454441e87af0ff6452c149916e8f5700fc8b99159213616042b485670056463441d883d0f561ebc3e687fb22de00fc8c780d5232241c41498f1b230a3dfc05b82fb232706dc086518f849a452c174918f1efd464617b82910499463e0749042a31b0f741f9518b8bbe0a6c3055189846e06328c3c28f202146160f580b6a30700fc8405181816e075c0f18226a2ff016402b800f22ea0dfc113517d87de183c8bdc83922f3232c454517583d202da8b9c05b22e145b617b872f0cd945668b5916d210200fc2cd90990b0215a42b08d7f22e6093416e826504e23f3c74d805b22b2097c80882ab22ea3dfc1739043066645e42ef83dd0b0215a42b2801300820b6478d836f010645a28add15b100545e603d9177847606328bac5690ace010c01580e502f201ea8b9c59b21320a548b7517184ca3f3a8b7d01122b309948ac516da10200fc1ee858107de166c84c915700fa20d43d2880304ca3f3c1529119202145ae3fd87af107a457e840803f22bd45963d588c50cd9458e15085fd006e426c2c085690aca0f742ce916522c6452c12690431efe0b7417b80e905b241c41b783792022020c2ef91698506200c3d29167906a0fca8b2c3dd0b021fec3d7883d07e5458e2c0859921360a84174824ca2c31abc0a6833aa2bf0f742c083f2a2bb212c8adc8d9106945661528fcea2af0a54150901101263c6a8aac2711d35454e0bc8171044d45462c8803d07e5453e32b871b05b1453606d810ca297164c17d824ca2931abc0a684b2a28f02fc307860b0f26451639c80d111be23843df5143821a45063fc913f915e1f3289ec21110fe23843f5513b8dae1b843c75139826e1a540b686d3226f1f6c44c88d6a26b1c3c2815133812602da308c6dd0dda1e3a197c5b5065e018c12f460d8c2215443065131a25e05ec098512f81ca089c0b98130a25b1774307512b8e320e3a894c005224d039e0988021016d039607380e5044d1d8e40588d911811d863b0877b0ec5441e1208309220d449e31d82c29093223442451258ef218c4475912391da22c2890c8d9109521063d28840a23f2364401511d82860f3c113511b800644662ef82809043050c11347b38f662082432c7ab10c922962d284008f4f1e9c45248438f4e210a88bc853100d44563c9863090a71ebc42947ff91b21ffa406c80d100b232c402511381a6444644a87c391721f0a0a5c147029600aa887c149028a00aa886c13f027a00aa885c06704bd442618080e905ad032605280c8a20f03a432782d6a20b085410d81f8a203085c10e81f8a1ff0bdc85050fda1fe440487e51039e160ba4797510185e20b7c82b50ff85da43fa87ed0fd21ff0bdc171904aa1fb40fc1749078a1f71e0402f8063044d0fb61ee83eca1f300c401d80371c61) (ReplayFast.packedGroup 6 0x4a4e946854ca523187c318528f8a964a3644b88baa517215c3de52898b6a47f2943c0d1250b4954318528383a24a06069927f8f861f8a93ec865107549ee38184eea37346e439d52798e7649de4578890a4eb4744939d11101a149c641e87f0a4df20243f9526d913e223a935c7b1111d49a603980a501a5499e03980a51c61499602b8059044d498e3d687f0a4c3165c2ea5113a226474292fc21111454976067862f24ab1f1c45e5215808202dc902c01900f548062c89244a393165c90751c1846e46ce26c9250a35302cc01551a18e0622a28c3c0bf01a14606566836d17e612f45f2814d0d5e4524233833f01ea0b628bec79522eb14442a4516d9056226a8b3c0f50cb20b628afc7390b161cea8a5c241240144e62c8916691eb01148c048f387ba45f2478c23d24a923be11e921491db08f490248eb845e4682470c4bf2271237e11e923491b7162c8c348d98b2645b22aec58b0ab9234e11e91c087e70f741f948cd854246ca1f7c3dd07dd232e01e91c89173179c8d448a98a6a457a452c3df1149226601d914a911b01048ba47a5807a1e92441c6a11151200e3ce8802885b0f84216454b8a66152a1fec3df07f9100e1ef8402864f0f2c193442987c210a2191c3cb06450dce1e48372906700f41f6446187c611821ffc3df07fd10061ef8400880b0f7c202445d87c6117222fc3e308bd13b629a84ec89e314d427844538a72114a3f6c8330fd920ae419882a903f20cc40f47c790661f1a108c89904211f9644c87e490bb226442e48319132220a3e2c8990f891f6e44c87da801b20c400647fd90621ff23ddc8310f75204641888108f5b22343d64879911a21e23dcc88d0f7122de45c88b690b722e442d480191722002436c8d310d922be47088de90ff238443f482591c2209240ac8e11029227e476889e8f6323b43d8487d91da21f2434c8ed10d1215e4768856904723b4411481791da205a34ec8af0d39231645788c4911722bc4454877915e21da416c8af105922264658888909f232c42747b791961eda43ac8db10e9227646c889c8f4723643d1485f91b2217a3bcc8f10ef122fe47a8778914723cc3bc48a191de1de244fc8eb0ef11a76466869c8c8f22fc323455f913e157a44ec89d0abd1fce451855e8fe322842af42118fe208423f7c7ef04211fb63f982108fd31fb410847b18fd20842006c7b100191eb63d6800c8f471e8c00647df845e14cc2a5889111c21f7c0cc81cf11be1c1439c888f11da208c17583749097162c425437587920dd21bbc3c906ed13be29a84ee894714dc25144a58a6e1292253c537094d115629c8454884f0f84213442b87c210aa212c3e10849118e1f184628a9314cc2a445458a6615122a3c5330a8d44d629d9134a3ff1e148ff51fd847a47f28ebc53d23ad47de1b291f6a34716fc8d151d1846a46da12dc5e723a1031e063825aa34b19648d2515187ba45428b9c58f22e5453e120914ea12b0f2484a458187be16028acc53b22b113fe29d84fe886b0f9c21a51098482442212fc23d04bd0a3e11f828e85a7090416942d784820b5a238c3e908e112de29e84b6896b14f425a44b38a7a12ca16dc24105b50b5612082d485b3090416c440b87ca102a257c53d095d12c629e84b08a0f14ec28345038a76140a280c53b0a01141629d8504a4730f9491c523386c648ca917c4d3245d47c611f91f0a41715f490551498a7a45220fec24103f90cbe11e832ea4b7010c9018130a4b31664347525782d2494e44987d791a61f5a5e0c1330282050c9298bc0819308b405280c90412072a92ad10b04be16d420f525397ca1a6c19352518242062a3f5c7eb0421493e01e918ca49b04348e3918ca497036c1f852498b321754923c56d0d1d48560a19215031521be44c886e9033234c40c52458cd6490e8c69241907a231a91fc0d907e148f63e788c6a477016c033841e85631e3c1588226a473019c2df840aa46f0904388870b05b548d606380c5005548ce352923182820cea917c143242d48b6117889b039e1f9e41987e6a457073c15181cca4531c441c7522785120e3a2a6c5330a993d5e7ab8fdd03863bc2912c141066d488e44988d191a6234272bd2231cae071c0e48e309caf395c0e18e44a447394c71d81c51d59488602d921f808601ea90ecaa715ca0e7c55d521b901620d290cc77d0f061d621f8c3dd007a042c8e383f0a42f14f435584070969485629e910b23fa1aac25a5213929601cc4905211808a44ca907c5b50ba9483658480731519482e2b7801f04bd4826109821b031120264188808967f0d2459f5207802e007c03d52058b7247f2901c01b00f5480616d802b050e06bc1c951ff8efe17a43af51fd80b6097a2dcc5bd0b721e3a8fdc711072147e63cf83d88f6b22343da51f7847647d61e083d8a3e7069c0fc51f18bf2027c14751ef8f22198c39c427d810609f28f6c6230c4215fa8f5c495098d47a60418282a2d30a6c8b451e78816107a8f2ca8d014a2d8a8f1cba716be029454351e1954e28ac0528abaa3bf477c0b1815d1db5477e78d815b1dc1477673a8f6102ba40428edc7830ef61bea8ecc7930e71475e0a184b2a3ab00e41f951d38426086c0c551d1811a0a0a8e7c64d09110fce2c683f2a2d316342ef83dd010600e48b4483d911a20f28e6c213043606428a0d1410215)) (q (ReplayFast.packedGroup 6 0x4ebe750815d1f054a76117819b0a1a4a742a45399869a4e629d6c34d026a1a5c19353ab88f2141a9d4d3a921461b1487b53a98d821b248534ee1838e072477053a7a74a2ea42868b24a74b142c2888b1ca523173494844b7829a12da96ac23325a94e8e2858aa8a7431c0c958539f846605b29cec6950d9d4e6e09a813717054e6609a9386a72f068c0f9539581e603bc113539389762a7a9c8cb1109762bf29c7c19906ed4e3623284aea717494c0b2538983f247cc0d2828ea70f1e6411984c125a93076382870318394e160d383b903e54e0e0d38226a703069c1c9537f835210bc28251b39622142c58151a9846e46a48d9534b8a564b4c9a5802aa6fb1e6c30287030a161cea920d2410ccd4ca609d9328a6f7208c1bb5379834e47ea4dac89f13694dde05f822d26eb4b849b9d111019d2fce3cd823517e54dc609d869b04222074192536f822a0494015536d936e033a9b5c2350a6603443de87c30f6222540aa854ca6d3010405b536788ca12ca940d28103954d9629984bd026e49ac2a653638fd24d863eb8164a6a34d440d682d2a6bf166c347535d88da12229a8c1fd26a20b529adc5f7051d4d66081822b039d4d5e11792e0a6ab1c0c39d5313a626073a9a9c2d9229e196428153518cae140a9a7c453269b216c44a534b834604640fa5349856e42529a3c2b706e94d1693b91d8a68703a41695341829a12d299fc14309694cf62a4933ba4ee1ce299cc325266f207c45f533588e2123a958c79525614cce93b854aa64f4c9c23287830a054cc61f483e70a014cbe0d4852b023211b40fa843b0a014cb60d381f6a35314ac10d813f027a4a8c96991a8a657083406853298d360c92993c4650a0212cc218814aa64b10c40d88504a647006c09853218f2608b4302925d814a497298fd2d102c94c760a08189263701ac0685319a516034298bc0d124fe073a98ac7e703a14c4e3f2882891d3066438288e903a14af695e81ce97cb18145f25311808a02da3efc5110fbd49ce039927290a7115422985a510a610aa987c22106794c362329148a61702ac3d6c7bb107d065e3d6880681ff03fc0cb530980864994015530782fe010c982d26500f54c0e93b85489fbf3ab41318fdea603115c24452ff88ae123297eceb104c63f8a97dc14103194be645b862ca5ef21fc44852db8462460603980d097f702fc0674bf7a59e46325f9c61f017e49725f6c869111e1532167c257059e00aa5bdc19916f52f3e0d181a500552dee1d192da966b06a40fc4a63844e0ccc15949b78f861fba42cc87f10b126d6458862e90f708dc09091d303e5031e5f98bf70f362f3c5bd8bed17f6142459a8a6310f626dc4da823923f2460405a80b3088e1d848dd870d0e220a3c344917f018e00ac97ac1a3023207da8c0c3410a1208d443d89b7136a07ec8f981f901f2068c0d2812102562b341b6802b00e6095c8c092e58a9a494c0b75181897246025f6c5090f36298c11a8b350c0a142c5f681a925c94bce8ae918ca5cb2cd4531887b047207e40fb80a302424bcc56688bb00e61f140694bcf96f62fdc53191d1112a22dc3e1888f10fa1e6c11a8b3510f64bcc2fe860517f61e7c29791630ebe2fb437f8711179e068427884210896028c97252f38c5e187c5ed52f190ae114a977c6a70f1d4bb6329878ea5d708e48f952e9912e1532429c8530fe14b7e23285030f0612ca960c3a325812cd696f8b34a5cf1e0c8dd52dfa5be2fca971c78905654b7e5fb8a6325c62fec4db89b50f3e4b9c284850d25be2fb43098615087214ec387850509fe08740d981b108d60a3c2bf85b90c460aca973c79b045a152c44a87c316f60294972c0cf017e2f6a971c51117ee2dec1d5929ea5c314443ca854aa5bf21ec284850d0ebe1c3c5f652dd83324b6e3828376904314f441052d9823a044401552d7a52618ba96ac54d24a605b2969c0b5025607d293cc79b24f24742968c7d70f814b3e3fe883ea59b44442a652cb84420622964d10f06794b1e302925ca58b144494f52c38e36141a0cbc197039d4a7e11780a523a24a7c44a82090f86033a960c705033214443ca822f111e22444119195115e0ddc0e8873b22be020c2ef860b257f229c88f8280a537187c94d42d18e2a06ac1688394a57b46543f548e98e761f9e3f388e8a57706843848376a5733bfc1509032a56f074493f80cea56b085c110818aa567050419e52b1a4f2152a957c13702d94ab60d48504a557187c2294bc18336143c38184f090f72f041e1887aa55302fc30f80d104e218c243dcb3517820e5c1db8b7b048a2fcc5fb8bcf0332298c5bd80a5079221ec5ed529f845e4a7a43dc22f0f3614cc05f861f019e1ef43df87c310ae1ec48ca889508aa072c2a6815501ae1274263810b0fa221ea951c237024207d25e0cbf717f64aa45f983b516f62f3c30283c90e0a1e4c5e04be58f264a8c8e84bc18a66298c5ed8235017e187c31788b5117622c440c88970f8a217444f854d01a21154348849b0972098c039826d07ea2f945668bc109694aa65fb8bfb0f260e5c59a8bf30a2208bc2a592a30c0a2dea953c20d02c918ce0d9871b0a0918b631987690c594a96117854aa547224444a88af116e1cec3b7862ea54318543448758a53f474494ed19d03a14a6e05f8452a5331f0c06852978332074294ac0f903e9) (q (ReplayFast.packedGroup 6 0x376253fc7810a7a086429d8b9914fe2bd457b8b511c3614342858a9f15fa0f0c1ec4b519732360c6de8b51090211cc23f8d131c0238ac06d859105e60fc25a8cdbd0a7a29fc5cc8d830f021e2c70886fb15f61b14715848508f2344c700803d01b620cc41f87d105de042a53fcb991b06088c10c8b511b7a29fc0908d13031a00f4239847f1c0238ac31c80db05e6515c2304a7f96a2110c5a88dbd2966338401c83dd0a52142429e8e2723aa20fc41d87bb10ee10dc6f88085296a29fc26c84c51c2129fe1ee91d5106a4484a30883f0f7600e429e94af2916029453f54af810a187ca5754b596b202bc3028b54a96711145a854b181b2359a5a8c22304322e645a884d903193126a4d848e96a3386c6c1853d0a76048409394b116a231241788e2b0cfe52cc2868351188d52ce1a88b56989314f429d8bdf0a1a2cb25a8cb510a7a14ec62454b1824e360c29e8be12962120c1788e2aa9631e0429e878b0df60d4462654afa94a1e6c05494ad845e52aea51854a989331242868b5896a314f429d850b0a222d428e3d1c7020d52a626294a790ea20daa52c79b23a2528e94686309733528c63d853d0a6214eca528b9d17362e645c9879b0c3e18c445d88b1112e21741af836b17062e7c34b889f149202fc8e884e708a55296a528e27079a0a7c6cd54a5888e33841e6829d1b35528e29e8219043e14ec57a8af715662be41e694a5088e110c0fc94a2a94b366c29e87870f02389c30282a315fa3384222875ea947386c2868a9ea927524c670826f198e09941388cbb18fa528602d9499808605fc03d549781d611c2a49d49319b633842c387810f1632e401e918d107e20ec3e887fd118a526467486f30d8209bc663949705f6031aa4bd40919821b04a4b82dd05fe19bc0868ccb07562262a4cccb919c2524c3c0878b29321bec01e8587231a166c41f87fd0fa2525c1e68ccb05ea0434a2881c70522337c65e8751293f17bc30b5499997200f42c3918d107e1ff43e8949f04de331ca509499018d5286a4b803d0f0e087c16e830d060604346658391038e514466f83ab073e1d44615549f997200f42c38cdb231a20fc3fe87d1292e1e1c29e821f0d92331ca4f82dd061a0c0c085810d19960e4426084bf28a20e7c60b549f99b632e4a4b949f2933526466591cb0c9e0b9c660549f8a7a042c260949d897e2f82a4cc2f51971524ea498ce0a92f14f429d80d501b6036466b8cc10cb211c2a49d49304e231f2a49c03f04ca32eca498ccb0b0e525c65c82f52931526e1f491a4a933332c8c6883f0ffa514414882a51979525e1378cc7030e09949108cbaa92709bca495495863a0b0aa49c3cd198d524666892391975523e38d81b3072552362a7918ca253164446088c7101620f4894918ca9171774a44c58d2889521e32187050589521691186ce87770eec8fd53a395424e8c5515483a8365062a40c36f051d51fe2da945ca8770214a1d547d85422262a3dc2931d0151e62ad8462a2870a748a154778ae60a3aa3ad14d08c6217c3e4547388c251c60048402a8df0bdc14e824ca8db0de4147546b8e1e13fa8a1c2f50386450c12654698d82173aa33c085015551960d48506a8c70de416c5461810a1774214545f8bbe0a6c8f4545d8652097aa2dc7110eb5516619482d6a8af219ca2ac7d1021512de35784b6a8a7020c14982832362514601f824ca89f00dc0188e3ca4c7038c17182c524c60932a26d27d2319498e40587f484a309441299262a897038c3228462983f002c1624b45983e30942868b44915723144554811858a20443f9404f810e013c0064197811a065c45c5449907a4542a23c5df0c1551168c6917b0c15510e8c69441a4fa1182a1fc53708c150f60db80b68abb177c2ae543b89c210aa3d7c7af0c1550e605794378a1e44b2a1ac15107e1212642487f0a8672104a18c835231950be2f3926f04b550b68ad918ca85703a416d5429a26e05a2a13c5730d1d509604180aaa847177c44e52e9a5d22072a10c4c1188550262c282eb2811507e4328846a83b12f462c541b897e130453e5419950228ac25e8a8ca81318eca0454178c8a2272a0ac58f049a1ebc89654138b12504601f8bf797ee0932a07c5a507f9503604685e70855502e04280aea283450412654098d8219aaa03c81d0fb605a2a02c0f50cb20b6aa01d1650ff118268bc8608a803042c91e866aa7ff193c16a53fd810602ba9fdc3710bbe47a29fcc04d08054fde01f83eca7eb19140718460a7e7057c08553f195922b1c2858acea7df09349f6c66b27d723143fc53e98c7619aa9f3c4db0ded4f961b4812703194f0e25f93c2a7c70f24382889ea5db195c97653e18e0a1cea9efc6770d1247b298dc5c32636107a9eec14303154cce9998734a677225c418854b03fe13c2970c50b0e061e5411792e107524cea9a7c235017e4d3c2a653db826e1e649ecc23302d21f5c9ebc8930a994f560d9871b0a054f4e3ce867f0ded4cf63ca933ca7a306649e7c70506e94f36356833ea7971e54285854aa79308d45fd53c7846a15329e2c69b02760c9a9e1c1370d2a12929e0c819104d4efe15a865b06314ef631493bb916e1de29dcc3a10a16431a474c3a311d14ede449889511a222dc36987730c514ed626084bd18a94ece887802b05920cea9d8c61f0c5d455e049823f22ad) (ReplayFast.packedGroup 6 0x1ff41fd824d05e2121c0c18d82929f00e46de44979c5604143c0853d0f1614ec24b8b5b1c020fa48d28d67024e11dc70886f3053a0ba46cd80c70d8a253a5adc509020a115c26c848696a314ec5ad84bb16bd125e68984971b79253e1e68d82892f071446591511ace20fca5c87d11c02036c08343fb8a7a14ec1f491a51ace36f401c859105d22fda17fc53d0a761c9c6a582ff1c020fec68980eb08f611f46de84711c3638ac2b98591086a02546708039231a20e48bc84970abb0a6c2ae43fb929e338429e853b07ce0bfc70091a51ace0fec71385ed087a10d46de8e1b0042232c238864d1c550fee6de894f19c200d429e853b07ce0bfc70091a51ace03641ee83fb086a0084238864d1c5647541759455107d0fee2c683dd0e4e352c2ef894f19c200d4041853d0a760f9c17f8e01234a359c06c8a7f0ad615cc238801b23aa45a48d68835107e37643d187d107f6042c15e889c929f14f429d83e705fe38048d28d6701b211047138dbd0b1a252e01e918d0ed320fc3e8854185ce042a17fc2ff0876338217fc10505fe344c21c85411b36389c15087870f02049c0908769090a386c3af873303922c923b4cd9b1c4e1e1c3c08e2b0eb60bdc3978b7c8a831c9c2a08d4a8e4f14ec35cc09f0bf210d22a0c2ff1a2610e47138dbd07c647548b4883f06de1ff48b982dd079a360c17882df1c56359c07484f18c9e0b6217fc2ff092f10e471342ff85fe36f401a80db07c6471c8ea42ff838a10dc70d410594fe0bfc28481050e3e125c708848108e611fc2a08d131b7a380471580db007a18e48a88835107e217c3e8846302161c0c16e82f305d6360c2788df1115210f421f888110fa389c6708819111e1c9c0dd93290a922b541b094b689e30bfc24b8e110a8211cc700847f1c5618e42408d1301b636f48a8883510be118c0cd81050e06448453f8c7b0a6211142218ce11c4e06ec3939461093e12862068dd8893f128424f844f089a497a24cc019016d125e17f852b097204142848a7f18f61e04298878b1b7a1da471586b90de616443819457129e1e5425d8aa71296466c0cd822f107623145a8866b07524e44700848d0932125c07c81cf0fba21f43d8889f08a213c29c8c53d0a76469423d8d6705d6344a5a8c53d0a76116431d8e01234a359a4a7cdbd0ed238ac2c8878b09721e0437982ff0a56041438f853d0a76250ca5b8aa316120b74362919b1b0620fc3fe885b1a2612341f891a52961216e16e830b1b360eaca2847699b7a0bfc53f848508f2344c70084951bb220cc41a82ff0ed210dc6f847698a7a48e469980db1b7a00f41ee876919c202143d1804b082232b23b4c44505fd1506240847308fe344c6de8e011c5600f48a880db238d0416a578d130a82389c17f850914fe31ec298853b0a5214ac582894f15e62c2c554819b045e041423c847f1b7a3804708803d07e6036c24a8499106a030c3d887ef111e216c22a87690a95030e06080c30f45041617f8529161614ac554822f0a762c14a578d130a82389c53f87810f1638ac2c593910d661bcc2398b511b7a380408283f308b249029c8cb0b05fe142453f853d16224e4434a87991c2215245a8889305e6234436954af85fe1e0429e878b0a5212042428b0b1c221bcc9c8545795da12ec5784b5188e636f4700803d0b22036c31c8b508d7314ec57f8a7f0f021e2c70886f3295d150622182ff85fe1ae2271c4471c4d0bfea2b82ff1c362c2c29d8b0515e652f453f8c7b0a62120c23e8e111c02126424b85410a7e13942718b0f145a187c05f925e8d730bfc70d853b27461ae410c821f297f0f340fb54579c3652fca5e8e1b0a760bfc9d186b90432087ca608d9b03ee0e9c1879456a9830f3435c54bd8d720f34a5e54bfa97e142c55b54bf8a762ad2a5ece1b05fe52f4a5d8e2b05ee366aa5ed4bd1a26386c29d82ff025a4e8aa5ece1b0a760bfc9d18219043e03e40fb83bf1c360bfc71582fb297714ec9f854b98a7a14eca4d523d8042006c07491ad1ace15aca25843509c237c217fc6b9079a386c53f87870f02086410f853b0eba1d7c91e82ff03f211046f8847d1c0219fc24184e11c222bfca57c4bb16050bfe91e82ff0f0e1e043ae86b914fe088c29e878b0906384433f847d1c0212546ec9239295e03a419f836ca95f14f491c93bd9a6604c40218263195948f617f87870f021d74a2b8d9b05ea344a566c01108690bfe35c87870f022b3417f91b38d161d7217fc2dd0e3e0bfc3a9830b1ace38ac68980d90c76164c01d8b51821648f43364acd8f0e1e043af830d0eb11ae63c3878116a246cc3ae83c116a21e1c3c091b30eba1d643c586f51c56360c70d8c7b05e22b3435c8ac90f3217f4298853b158e2b0c2868a99077a2b0456587090c3e4ef28d9c7810f162d4437a8e2b1c3614eca5794b7236652e42858663158d52e66c18351159d52de5858ac90cc62c22a57ce1b0a7652bc9d154b3877e07da5a8ce1b0a762d44a2b94b30d164e8e9d194b715fe144458254b78a1a143c58554b396a2515ca57c219043e0efc09681f6a8af386c53f8219043e14ec5648ac70a1614345678a990cfe2b3425d8e11090611d468981f71b7a38043a980db07e2163c7134b99956a142c55e4b519b0629fc111853d0f160bbc16f8d131ace120c8838e1108fa0cf491c8e01092a)))) (q (q (ReplayFast.packedGroup 6 0x20ec46287690c72021c04482fb0cd502260828e2b0ed218e42c8918d106a217c04380db08c204dc07c845705fe20fc3dd83dd18f612fc24780890cc6040c2288df109d613923ffc2330f321524349d2230da5139628485310a5214ac5b28b4f04661e642a480c324d51146393843d087e352c7138ce104ab0a6c9fe40898a12041431c8591231a20d442f80db08c212fc7088695026e20ec462883f0fa2448463d8531229a19b411587030f220224369815b083232b2044c19b11ae233c4188211113e22a404484510bc210a2043ce2b0ed218e417f8591231a20ec462883f0ffa1eec082853d1a262d6c043866d110a386c2408e110d8a12fc2608d8317c214ac42d8b52810f2d6c6898e2b0ed218e422b82ff0b22463441d888b106a217c3ff884107ba04140a88c7b0f0e1e0429e85310a760b741a98663257a386c27084e51be21c9c6a582550a3606dc11584870972021c2308c4f01aa1d643098acd0261021e09b869508b605a43e988690f62129c04380510f45095608284c127b614f408284c10f3208cc230800901ba05a43ed88d70da61a4c34b84031bb248e412a8d32a57b38ac33181050a7a120470884bf098214a46274b5b9a2638ac3b4863905fe16448c6883b118a20fc3dd883510be0f740828c7b0f0214c43c586670cd6221470d8b5b1c4e1cbc6cd81ef0902384437992dd01aa118409b84bd18762d8c061822b03364af296ec2f11b060b7408281510262010c65682e91ace098c1b683291a65221629d84e10a1e1cb46f88e270e4e11042f684351a96338403e8293015d1da617f8e2b0b22463441d88c5106a202c41f810518f614f4298853b1c020fa48d28d670c76013c689847708f638443b4888185d219aa3b4ce1b1c5618ec08284bf09820ba429e866d17c2143c0968b52809f18ec3e8859107ba0bac3d280d90cda19ac115819b290e0b14161850f09de0e8c09a8881110a206441587ed275a013c96e42ff9c5616448c6883b118a20fc3e8883510160f740828c7b0a7a14ec17f8e0107d246946b3863b0ed2386c9c884771a260bac3d280d90cd608ac0dc82c3283a1444336541d8a7a14c429d8c43186604ec9e180c30fd321b43f45391820a1e0429e878b0a7638443798459283a311a22cc53d0a7611623b4ce2b0a7a14ec1f491a51ace18ec41d88c50b22041423993911c2219ac22cc4bf28410bfe7158591231a20ec462883510be041431c944b08ba118c6b380db1a260bfc70d876908b2199c25f94548ed338ac08287810f160d0437a8769097a51523b4c53b18b212043628e1088b3386c6898e2b020a1e043c5853b1b060c0422c8be90902198c3798c5888b304dc11984bd0f2a495c2a442ff9c56115c28482ff090d0fee1aa88e085ff12e42c8918d106a217c31c846301b6344ca258d6708ba20ec46281050a760bfc336866b0e62366c1828be906aa4f6a17fc4b90b22463441a885f0c72118c06d8d1301c2002c082845d026e20ec41f87bb18f614c429d82f105fe1cc43318d9b09ae316461a82330a2205a45af87d303d61ec467080bf01510bfe25c888b118a164428993db0ccd041617f8df107f617746de84591c361da470084e116a20414715863908c6002c002842b14ff45741f941058ed2380422c8e1b05fe37c42708dbd07f62d44a258d67020a344c1848a7e96a317744318865109e20ec215800307e529fe0828d131b7a116470d87691c020bfc6f884e107f616342ee803f07e620d441c912110be45e4215944b011a359c6a5864f01d20b641bc8d9b0e660a7c30741059b7a116470d87691c020bfc6f884e107f61774082803d01b60fcc41a883f2242217c3e8842b2896118c083810b011a359c31a81c705ba352c6cd837905aa0d7c1778d828ed30fec6de853d0a760fa48d28d6714fe344c01e80d90ed20fca53fc53d0a760fa48d28d6708b2386c1fd8dbd0b1a041408a847d08e238ac31a872d233620ec46282e90cd9116617f8df108b202142228ce088b30414111821908b2344c5a88e01296e11fc7088a7f031552de22c8d1316a2041426c848c96a336f401e94b7107e1f4429e853b07d2469423c8d6716a238aa53fca7f092f12542088dd888b30bfc6f883fb0bba36f4a5b8835224210ac2c683e1020a29fc3c0878b024e11ec24084851c0238443798e2b08b6116424a84971bb200cc44e8cad0b3e52f602e91aca96f0fec6de94b18b1a466aa2ac4811c210fee1fd84e319c145968b2883a96a30364175810a87f7389c1fd8dbd0072515470d853d0a762d4470083e9234a11f46b38d1301b207145ed810696a30414a2a80a3043e4a8c6de803905fe37c470d8a7f044614f43c584e12962049c2418e11092a376491c83ed106a217ca258d67220e193c19e836323962d440e48d9aa963115c08294af89b21222a2acdbd28aa0b7424287510b36041453f8223043211e423f8e011c2206340c584951bb201748d6856d06d61a3aa2ac4851a2600d423c8e0101b6471e0858bdba27e20ec1f643fb9c4e0fec5adc4431c35253e29d80c709762fa224bc53d14fe12546ec92391a66217c31c82ff1be20f8408284630f46012402591ad195a167c0bf889d1b06108c36282f117b50fee71582ff1be202144a7849707f6344c0e280af0f721fec44c43fb929e125c2848e2b020a36f42c8918d107e) (q (ReplayFast.packedGroup 6 0x205629e85a70b4a34bc91c8dd4820b1e6c25c92d681bb4a34317400d8146021c10c821f001a343c68181f5010a037468b881516a233f42c38039231a20d441f87bb015e07240828cf896a30b742c4803710aa1fec41e918d19f921562c48037049920560068d0f1a06037468b8815053a33e240ac59b0ea60a4ca4f8cee85ff1384a2541058ea6217c89083c7020a341c270943b2896179c679837919dd04163a9859b0f0e14f410f853b07d24694a4f839481bb021404385830bba33f401c918d106a20fc41c91210f7645e421582a116a1003640a808708fa120c0828bf7010603747058dfd1bda36e41f185e70b0e00e48c68835107e447c42f8ce118ea358c071864508c2003444e84950092167c8d68dd481bb021c23e8483020a2fdc041821f0f0e1e043c580dd1bca37a46d685870072463441a883f10be21542ad8d131aba193c1848c750726472c37d834104ca0bfa689c47d1bca0f8c2418de90a7a038c230800d092a372491c8d290096104464f485590be447c1f1808319c231d46ae80e30c8a1184006889d092a01242cf91ad1b9103762f380dd1b621384a1d885510a22024432944b1ab231d4670c36f052647a206ec5e70b0e00e48c68835224250ec14980dd04de0f346be4cad86e2096a63ac64f01d20c2416c4bf78a7a34fc6a18d451a8e35242c3803909c2463441a912110be50ec2ad845d092a350491c82651a350416051810508952d460429438902b028c22541058bde166c043849708fa120c08280a30432087c29d81f9102a36c46d68db91b1a13840e48b1c902b00dc2c4918d01bb00dc2c48835107e448442f87bb0ffa5144137826504e22d4404280af102a36646ca84e101b92d466c982e305fd037632d944b01ba0bfe6948d7b1aba0386194910681bb512c0428427015e10ac055855b045a02fc23180dd01c20bfc40ac1c919523604a508d2e85ff14c463a82fd102a1faa082c0370b1214f414e8acd1b1a36646cb8d951b2613848c688352242217ca1d855b08ba12546c8923904ca3482043c10505fe3384043829d05260a846cd8d4b1c4e2b362f787698b36125e3a98616820b2d446de82ff19c200e4043810502a2165424b81b70ed2344c23e84851c02386c0e4918d1b3620d441f831110be1ff4a2594511ace0d3c88380e91b060ca49de4769892e36f42ca82ff19c200e4082810317ed125e6de859505fe338401c8df11a26125c3b4918c892f2d446de82ff19c200e4043810508f211fc7008e1101b605748c68cad106a217c24b845e8ed30bfc6f88e1b1a2636f46708039107e1eec56680af1a9602143b44df196a236f417f8ce10072021c082847d090a120c7008e1b1c220fb441a883f1076217c3dd888b015e145400584bd08bd376693e944a96b71654a284b51810e2d6c70d847f1c2204142428d1302be360c17f8ce116a2070c1e68d9a96a3021c5ad8e1b090a344c23c8e0101b636f417f8ce100722d441f6883f0f761f44042810d015e376416e808708f238042428d1301b636f417f8ce1007216548a182e70526366c6b38d4b0c9e518a6ecc08708fe384408284851a260574656815118f7004c9014b5b9b7a0bfc670803916a20fb441f87d1010e14f429d84e11c020fa48d2847d1ace344c06c81c522992d466de82ff19c200e4043853d0a7637c43938d4b01062d44700847d0c9a11e468984711c36071401083ed086a20fc2f687bb1c4e0a6c0574b5185fe33846f887271a96020c6de803907ba021c0828c7b0a622d4470d848508fe344c708815902aa036c21e8e2707e620d441f87a30f76020c01c829b22d202bc05581a10e1222a405e913c96a30bfc67087271a96020c6de803907da20fc3dd8acd1a262d44713858d0536177c057850f11e52d4617f8ce10e4e352c0418dbd0072021c08281510a7617b41498435015e004401081b7039204c41888d9a959b0bfc6708dbd0072146e0e284e385264ff2250c29b27fa1eb41f942ff810e0bfc708847f1c3611d4700843b1be2138421d8df105fe3844250808705fe384423a8e011b7a120c689803d08fe386c1f6883510be036c23183dd107e146c56683f9001a19042a9855b020a31ec298808b09c6139641c91791076222c27285150a2608ac395849e89cb08cc272849e959b021c17f8e1108ea38046de84831a2600f41f6883510be036c231855b22421094566451b8a362b3621d8df0910b1b2c46888a08a3736f404382ff1c22120c689847f1c3611d470080db09c2117c5a884e285ff0bfc2228e1a85ff021c08281510a762b3441a885f05fe146c442847d008a380424a8e2b1bb248f4098451b820a0bfc25e8acd1076222c41f87d10a1212e46de853d0a7606dc28a851b16b6344c244803d07d246946b380d9229b0b9c0864b5b810e11f40f58e011b3613843998df10882389a17fcacd106a217c8908087020a0544442847d008a380417f8e2b026207ac5ad84411be2138422f845d0016156c2154e2b810e1e0410c8311061e0f6217fc08708fa380406a80e905fd2d6e71385090f0e1e0429e8d9b0ebe1ccc14f8ba0959b4fdc6de48858a76142425c84890a7a021c326847100360414689815d195a010442dc15100f51da63938df089cb1e6c3ca860688a301542d6840085ff359c32284608113130461840879b7a00fc7158591231a) (ReplayFast.packedGroup 6 0x3602456c5df01064afa450c7870f0214ec21b875f1b3222045d7850d1751220629d850f274a2e8a438c5df0e4e1ad404385890f0e1e0410f8397072610dc3af8881039221c46dc860f07520e8ca294881806e4ff458b8b250f720e743fd917290e3229c456911f0ffa517c1cd91728f5b00343938cef0e4e021c1378d3d04e2099464294a11a351ad615082931a99197e21c800c837f03a4098418381c60b12055d18d0f5a02ba025c22d262d003600680ab030606fc35a88710902012c2ee8037010e160c23d853d110209c432f82651a26320a440c3e10fea1fec41e918d1b6237146f886391139197e035804b0bba02141f08037010e160c284917304de099435e918d291620d441f88390b8a448444e87bb22f223cca30842b28ce02bc381865f045a0ea48a34871801a121405546bd992e35d4a508d248d6b00dc0258485010e37e435e86b51b251af623d8de50c72160c397884b05ee500a35ac3cd010e09bc6bd404b806e021c025854384e232c2025cdf5009620d40438dc109cf161c8c6404b8086012c04283e108f6381435a85430036016c3d180e31ad2139c0bf852b0261139e111878b067a441c27346b58092150e04394991b0e11ec702921f02a2060470a86c9082237046ee8587231a20ec43b91ea809702141f0847b1c0a021c16e8543060235a401b885501c61fd43d1804900965264658404b8a7a013402585e59bba48e469a454385ba11ec70280871b0e150c18883091b3e35a42c4803710aa038c32292630fea0dc44058d4d05860c7c1528d348a87361c16e847b1c0a021c71785850c721b0c9f68854837f060c00680ab054206fc14e8d9e837f121404382930a860c2c0df4543879a139e6c380870f021e2c71786f50d860bc406344a387961a5c44f445b8902365a0dfc26f04ca34f41528d1e8307110c00640df8bde0a3a055c00d1a06037c67e8039010e161c8c6883507c237242218d170bba14a4295818319e652e46838039010e161c8c688352242021468b85dd085613ac6e4883f0f7651841f08c6d0156116c01c80870b0e463441a912128c2113c41f87bb1082021429e85310806013402994b5045a26dc0684183913a191431d8d0708f23462055c2a10155037e0438d010a7a48e41328cec801b021c29e800d0306340c24880df1a0248e42098ced04d6320206fcd191a1e33f42c28039231a20d489080850146086410f81f50972128c21585e50bc2156c2138dc910820f84227813901be100c02684191901037e2c28039231a20d41fc80df0f4504e622b848e81bf04e42c28039231a20ec44588c518da14f4298853b1a0e0fa48d28cf301be06fc34a8880837f1294438886d0fda22840df85430a29128e6e485850072463441d88c5106a21041f08c6d0a7a14c429d84e109ce341c1f491a519e618ec5a886b50d7a22742f08423114621bc6ea84a3094a014c2004dd58a7a30bc2868b469b9314f42d385a519da48e46804b518c762202228c4510d861b046bf44519c2e1b246c5418396a20034043845108ee37541ee85870072060c7138de51bf218e48c68835113a14f42d385a51a5248e46e44e27810e161c23b8e2700724bcca1d418388a2021c23b81831c4f09c420c8ca29c371f4c0b64183810e060c70d8271193d386e20c84509c23156c2aa947288b7116c394c3f90f45060e0068451010e060c13884191969060e2ad8b5108a2375401c80870b0e463441a885f09c2118c22e80d52242021421382ff0bce20ec44588c5107e1eec2eb84b90832060c333873109b209c46448c93190a1ca41bc8011051d060e3618e11030609c46464e118d8612e429d8e110b9a315a708c53b27b6173458047298cce19ac39482dd026206dc05485151c1702fc11a8e01a59a03426eac4191ba937c629e85a70b4a37b669292391b5137560438d6784e2325a618cd8d16070f346ba445196a2003404387810f161bcc2288dad1ace2c0c1328d24960737146da86c10b0a0f8429e853b247236a42d28b0309c236c41f491a51a8a35646188635113a23044404b03844614f43c5853b188e31644fc8487097a46946a28b030ada05fc19d91fc9b0713a4273925e9acf021c29e8c9704d63494689d239083d11463c5800d0f021bcc5a8808708a2344c36186c11afe099429e8d2d2472366a689cd671a25350e29e8d2d24723742228c08708a2169c2d28d4a88a3021c70b80390b0e463441a91211bf2350c42083dd0f161e043798d130d92362c6c183f5113a11446cd8d369b7b09c465a4d9ba942107a228c3f50a76160422884bb097e108c57f817f083d360e0438d4b1bc210441358cb49acf161c2ab85a70b4a352c24380390a7a14ec1f491a5231a20ec462866b1ace48e41748d5a9acf0ba468e4d4b8a7a34dc91c8de09a2700e42c383dd014614f410f853b1a2637e470b918d106a44846a1889d1862311c62c84bd16064a8c8f14c318a7a108c61d8c310a1a12f45a6812128ad351629e853b292d350e29e853b0ab618d4a1d94971c0d344e01c8587231a20ec4628bf7090d338607482d897ef161c29e853b07d2469407584710c6a15cc2b286670cd61c7c39682e90c2e35a25a8c00d010e14f429d8e230b0a2d446dc8bf71bfa0fa48d284771ac6382c31d86c105d249125fbc00d08ae121c043841904e232a25a8c0391b71))) (q (ReplayFast.packedGroup 6 0x20fc3e88835101614f429d83e9234a347422b8bf718de14c423984751a5e34dc175863b03712fde29e853b01b60364695949b1a391c1e0a984b907ea14f429d85c31a4a107c2c3870707d2469468e803f231a20fc41d87d1118a2fdc3f894091a6e11e43268d2f08e2004c06c801b23d232ec0e2885b020d47a629d87070a7a0fa48d28d1d02a634942c385c3007e463441d88c509722fdc3f894091a6e1934238801b01b20fd420f8021002620fc3e8885b287a041a8f1c021228f004c05b4bf788f611f46978d37228e2fda383cd250b0e054c0608d2b092a1c1c4308865108620ec20191b180024632383c1531a56125469285870b8612e48d88d2918de030429e853123c632ec0068035010a463407c80db106a20fc41b848908c2117c42087bb0f4e18f438384eb08060ff40298051089a14a429584431a6a52d40dd821111461b1c31385cea3c7054c24a8d250b0e46c469480c1233620d4420912108063844003842b09c2111469751b1886e170c21d8cbb001a34bc28dc7271a3634942c3803d231a10ec41f8cbb0f76146a8d6c899236222e28a3cd370d8234b28a0c787043e016c194945d0ada38ae71582d49be336941e68d8a98630bbc17a8c3083731e9492283f10cda0b0c0dc81bd009e1444a0e415382a64b326f6c3bd0eb937362eb85dd1baa34a26e4c53d1bd9104e11681c503724db20a9c41102a6364413783cd2299054e20881531b9a451c02085891a4e016c2b685c300f605446d48dc9007e377414f918d107e1ff412682f5082537360a9856d0b8616246e64dc99a4e31b4152803b1b920bd46a08291228137360068dc90076450a6e4c53d0a76035406d84711b99205617a8d208bcb07ac98844138b861fc4693826f1029054e20985e502a5350e06d93f2882752f4693805b04461e2c15a84130fd30cec12f45a79016227416285d72901104ea5e8d2723fa104c01d82e70b12349c2d39147054a35041498083049a1fd488f880b0502156c9d245a785ce162406c8d2700b601046d4943500f5104e69385c329421fc2060c5c30b3e169c2d2827123c652f469380c10fe21fa40a98413102b52848a647e98b3e169c2d2827123c617968f494bd25b903062d385a504e2478c060859f1a4e0b9c17781531b9245322acc4710919104e16f80c082af0ca416b801b28b9054e29e926a818337c498b803d0b4a169c2f28d4324060d049c885a30a9e155c2ac859f0a7a14c440a8d4b231a20d441f885f0fa24ef491c91ad082601248f181531a3a52e41818dcd01b6118c23083f1021a1e8c0cd8137094e055c91e80c10fd14ef698b803d0a9e480c2d285a70bca20546a5918d106a202c1a085a30aae167c69393a523fa478c0a98d5b0c9e0c0c16b801b04bd054e01e918d106a217c4058d4301b20fc41618153064e207423a886f1b9a129c23053a5863a0ca46ad80d90585205698b803d10294e4629e8c77247231ba40ac54f0aae205298bc5a50b4e17946a1854f0aae170c3f88483007e352c40ac5c7248917962d285a70bca352c40a8df0a5bb349c6e4c05b28b92056360854f0aae4af22f2c5a50b4e153c2ab859f0a7a14ec2f28dcd07d2469423e864d1b9237c4238803d01aa006c8c683f1235a20d40ae8d271936356c4058814a59b09c48f152bf8076042a40ad49523f9179690185a50b4e153c2ab853d1be217942428dc901b600f41f8918d106a20fc42f87d108c2043425e84bf102a0c34343868b18ce504c1d58d912472348240ac5c517e117966f884570972480c2d285a70a9e155c2aa85c3102a122407c830f18da179401f948d04e217142e388351072478c063885f22f205fc33f860729762fc428584bd08b94af601f9244a4d7356c91c8d1c9b9b14f469592391b99498e2e18d4ca47b2f5c23f850d1029480e2d385a523d309bc8a651e38a7a326c91c8c82a29b14f46bc92391a3d451e29e9490a27b0a941c94e2b854a38aa889c26504e2320a715c3cd0725389e336803f248537d642094709a9b120c3f84d03997252745644cb9897613045624c6d801a111c3d647f1801a32e43f884471a2d317e19482d48fe3003465c8d4d1a0631b468c8c5f010e37242c483e10fe220f48cd8cfc98db340c6364dd58a76025421a4d038bba177c681872719dd31b6043800d197214f429d8c6d1a0e193423c84710026008410c821f016e07dc1378d93879a33da636c00d1972021c67e8c6d1a9b10ec6814c6d888a162401f918d106a448468784e1085602346778265054a33b262fc53d0a7618e431d8d07293633ca5a8c5dd113926de11a9112915b160ca1148a19c5e388c3998da491030b5c1ca487191022da23d6d493199d197e14b81c9015d157693891d48a870f742ae917b23a90036043865f001a150c68b45e58a7a169c2d285e48a87150c13782651b0e528469a46bd804204c2006c00d010e1af43d6843704e2320420c84888f5b1af43d6800d010e0f9c29e853b234a33cc67e8dc9006e16241ee918d0bbe20d441f911f113a1ff4a2f82bd22e51af63d6800d0e4e197c35a8037010e162443881b70d7921c63d6800d0e4e197c35a8037010e162443886bda7fa1eec41f827104de09948c686bc90e3003432f88710f59220662f850d18c921c643887270d6a021c45084370bbe1c9c35a8589115a183c44083cd04de) (q (ReplayFast.packedGroup 6 0x24f42bf44ed897613b24f8c9f1097a280a17ec2b705f931be30287930c5d31b605f861f08a93116049828e98631dfc3c2875897db1e743794b0384720f62533c4d7146f1a1c37c494b8c3e5292452c369031919060cd864090b708bc0e74729846a4f2a320c22f03a113b63cc939c830f37e43938d4e80a71e641198bed278501460c3815307be03042e186410b0e014400687f118da11f402984ed19b638546fd8d61007e1914394889d28611ca62eb85dd1baa37a2276c0530b8601443f8847d001a19042c3815309da330466b864501c6125401f944289db014c2e180510fe211f40c3815318da19042c3808b07be0fd4060841f087600fc8c68835294209bc6be8d7b1aa2361c2ee9416893f125432280e32881104e24a93f480a7170c02887f1001a022c883832900a609bc663405382a6061c32085c300a231b43f8808b220e0ca423e80530b0e030421d826f1afa361c6bd803f092a17748c68835108244842018007085613842428d8080a709bc6bf405180a2014a07ec30305ad014e07e86410b0e061c029872b1ac1014e07e808b10b619040c38587297237ec06d83f105ba0bbc8a08d7e80a303f4045885b00b601ac320818702a6161c01e918d107621dc41f87d1106a210407c8053092a104c02884c90d9213b424f87291abe1cae06c894a8e53127c0db806b08f21ca406a802107e20b749b482e71ac6071439544ed844608640c68d7d00f6004c39440518116190401e81530b0e463441f87d101fa1254209849d09760142209c10f020e0b7406a80d90e52357c32782d705de0ca46be40518c82061c0a98587007a463441b87a70182173c3cd80fd10b620d442080f90a76170c117841304120144452844f017e13b4288850d151219fc54344ed8a9628dc447887d09d9104e117806b01f214c4209854b111e225443e87c301a228dc0cd877189de1dc43d84a378446086429d8a25150e0dac0c64413836e03e429e85310a761424286848907d2469439480d5146e0fc4543841305ce31c251bc7810f1614ec37d867f06d64e8a029c0f902a6030429e853b0806131c262800900a6014436386bb0d92041c1178a370a1a17346224a37844614f410c854b1126225440c87c3064e03445118a67115b0d7c0c647298a7a14ec1fcc64d08e103f6045885b0a7a14ec0a880fd0c9a11c400981bc81fb054442d8641030e054c2c3803d231a20d442f8841223e022c06080fd1bf60fe42018e11000e139466d82a51a8e0a4c14043f9830e03f46fd80db02a203e4244885b0c82061c0a98587007a463441a912101160f7c2728cdb086e110c6f48e1528c2021439440fd82a2216c32081530b0e00f48c6883f0ffa20d404588ad146e12546fe84e519ae44841ef8437088637947029461010a45cc1fc80fd0f4528de456885b0c82061c0a98587007a463441d88770a7a28dc26185cd189528de2c3803d231a20dc3d3806b02b220d442080c10806014426085cf0f36152c44a87c301a203e4244852b02a214f4a0c8a370d0e040c52d48ad830e03e4284848890b7061c0a983f50b86107a320c18702a60fd42e1841f115a14f429d86411b6211e4326847100420354009808b01f2086410f8589007630c442d810b04de44fc6ba87f9049a2c0c66794bf26d12c0e14982a51a7d216e045805b10b519064568b030b12036c01d91430c823632581c8ad030e333c07c8445260122b60c3815301160fd42e1800d0fe2333c20f84e502fe09bc6ba47ad8c9e1a3a0dcc1eb2421061e0dc9263030e19061378b02830f06e413786410372022c1388c97030e35d2320c589007611d46d88d8d199e036c8a141b984de22b41e685c3115a120c3f8803d0b0e463441f87fd0fa2190406d81b90116127c2719451021a11fc3d68ccb038a36623d6d143053e1eb467248ad8b8606e4663800d006a161c8c68835223e190406d808b228635bc4568d8705420a9469e8bf78bbe020c14048ad8b361d4c30b85ed0bde35ec69e8869852622e224bc5ef092d1cae660914118f919060dc858708ea170c66b800d006a463441f87fd04de19046be470790d2233a320c5c3001a161c23a83cd1b2a0bd414e9450837309bc0dc808b08ea09c46be81871945181e0a884e48a37166c8e587530ae6185a272c041037910f63cc929c8373170c0dc84830fe200f42c3918d107e1f4441a885f011609c421e449f8606127a271c2e705ea355224fc787043e193c1948e2a887b061c24187f101b610f40a892bf05ea118e1e68c92887b061c375847f195210ec64f82ff19120ca4181836c830f01040c381bd80b601ea0dcc26f011609c4646804100b6136403d408b8e0e34b42e1808b0fe2003465d84771a5616240a983df018206e469b86391a4a00fc8c68835113a37346368d348373170c04587071a9a34b2045c1b91a6a022c2218d2e837306e469581531a4a00fc2c3918d106a1c1c696808b1a5e11fc69b8639037a34a41ef80c116a106f60a983df01821c9c21e8d1b115a34d2045c1531a4a00fc2c3918d107245e441f87bb0fa220d442f9121037234ac5fb8c6f0a62138c28d8d2909c2117c231855b0c8210ac212808b088e34d42728107037a127c313872b0c0d138e5fb8cbb038a47a4694872709c6346a8f4c4e128f250ea0dccd250e0e34b40a983df0b0e00fc8c6883b118a) (ReplayFast.packedGroup 6 0x391aabcc58921ed39b6abe957904de09847365579aaf23a7aabec26d04e2098c7e9557b8b12163c2ca90dca3670f048d9557984ca398aabbc033240155d631d866c9cbf39fc1328e5eaae718e43365571aae23abc1328e64aae3098c1388fe0aadf049c0c5556d9d36098c7e754ab8f3652aaab5c27104c63ed2ab4c2951c6940e61499038a8f751ec72452b9852a4ae2815d02b052242baab3d10d0321559614890c0aac700f49004e5580763952ab0c58d0325557e14a8e74aabb0a5480455178d16545aaadc79b294555661508f2a9e5b3cb4149902290b7066c286885aaaaf25ac28689f4aaab530caa9d28d0c595546096831aa5af1e6c96b554f82ba3de2aa6c6810ded552e1f2841e904b03d4246473b8e0a0664412873aa2db4d5c8b68b7aaa93166c3d655018daa133ca8054538f32514a9e8c79909764f44276482b87921a5c1a382b7117e207c41595479c56081c1ba5137826e44dc9ce5545825a07eaaa1c12d2a1545d63c884c122e955061a984c1290d1f9e1d487e6aa7f0ea4612553d9ef20b9c81f40cb8196152aa90c4cb22914f963cc869509764f92202c2c72a420e4202ac05508091ea62ee87a88ab314742ac548382a2520aa9dc0eb090d54e68b38c75091154de10a833caa6b07e424081f2aa670adc98953038a224c0aa98c67905960c52936c3c924d951e6a3c95332a622c1aa99c4c1097e312aa98c4bb15f154be32782d6aa5b11a4259552ba936122aa89c5372a251d9ea7e8766a90308bca4055298122023c113552781e20dec1695525856e4ca2a91c4d3267d548610d833aaa3f1224248864d0d1d547628e84fea4db14cc936893c8fcf1c0c287819b0fcd53a6331879929d150a634a813728521b4aa8dc059029d546625d8ad0a3df147c0da47e7839e1f9c8f747ab8f564f0a4c2c3e907ca12dc4c254878f2a040c2889486aa2f14a43ac551588ce12caa89c69527c5544610d9134a4a7494c2a4550f808a04c2a86c5e90c2d542e29581faaa1308f41208338a90f08ac2a4889311221f5c8ca948702d153a6a748548aa0f237439c55058b5e1752989d2030746066498946d5899e1b52a81c2cd07215406a7e857ea9ff049c06354fd87d20f9425754fb84820fa432c857ea9f3135c37d54f7925624b42bf54f5932a26642bf498f9316263c2bf54f38e12068427754f18cb21232a77c4cb29dd1d9e0a584b48dab119c8eb46d18daa1d9c36854ef88ce4522a76c5230a0953ae0a184cf26cd53a6449889111a222bc367876d23dd539e381819b0e7220963f381ce8fd720943f55303a6064f82a72c79525a9538e297875ea9c306a42928504a9bf149c95654dda5a205aaa6dc7990a99495e92b8546a9b3053419f54d782761292a6ac0732731534e5d6834d170d48b6916854aa9a30d8437a533787961a6c99b93c4a99f1eac0b654b7846652daa66c135069a44dc05846298f2e18a21ddc2c70775532e09a8e2aa99308bc94bc39f252d4ba63cc92e8894f1a5425352e984664ba2a63c79b0a99531609a8168a9871e6c2a252e9a75a130497454c181ca053aa5ec697069a1b4aa5bc79b277a1532a5acbb30a222c82a4ec68d0b3944de89b816ca92b1ccc39790a08e431c8444f44058b5a1012a49c14d067952461de875e8c1318243fb40cba222032aa11d4232841513e078944ea91b066c98a935483ab514428241d386f20c5a0b7c1d303fe07520b5c16f040205aaa43c207039d521617d9142a90314449ab919d03a91f7e3ca87dea8f3318c58684bd18a10d161a280c7177e0d345654345868a0d4c1a38ad6868b303c1a28b0ca8e7018c12f541d81225072a38c3b526d1518e2918758a8af06cc1ca5455898228a2601c137026a300aa29c663290a1532a28c1b303520f1aa27c37b05b1510611984c10d2e04d43cc9440a88714742328486a883153444987d710322344715816905d61b3aa1ec7910cc61b3aa1cc4c1175550d634b813524bd50c63cc82330982153224cc00f093150be55b84bb1565508e26084bf1735508655d8bad097a2e7aa0ec1dd016d039e02280e6a55f12fc957541786fe0a3aa08c4cb1739500e07482d6a7f7447c45c53f381ca04c2877c6c321dd49b6384926c81cf07ac07353eda72a11c29f2c6930a9902c634b86d2815b02c400180aca7a3488c2a646298c521b4c46888b4a77b22549d2c8b70c514e8607682d6a72318ec900537f8e623b329b8c10d001602ba9b2c0d9224d4d3611792d2a68315942b0832928ba006c16d513987ba44e298bc3e1285d4c0629b9370a5cb08cc97252dd84664d92167c241059d49a6116926891e71634479465f8106197a969c50b27411f7e1ce87de9a9b16bc6a6493d845e24f2320c50d0c81014e25d8052a59b161c92752c580724632950c58d225949ae26d93e4a4c70a649fd52518a564b4a922c529254148f61d592c497ef0a6c5fb5227807e513a901c3a327a147de292937ea3d31c6491351d587ba47528e5c79f23ed34ce0458d32a34b161c1f751438b2a50428a0c5a5080543a62c8918ca1cf1abc9a050e58b5e16c43c74dcd8a423732715c697064938462a5934d08a937362328dcc9bab439487484e121cd37360d485029abf08dc9284d4f8be210d26a6c5e90b2e15fa694c061044d31c617a82e31ee1280e97682d8927b14342a4493b9276))))) (q (q (q (ReplayFast.packedGroup 6 0x6a4a6f852722c611040fc4d8186c21a9437d4d63869e01cc1188103263e49a26a4c79b29464f1a697c5cd04e90b0e07182c29a1f53041134cdf85223c12654c5950b1242124c6c56b0ac61752467c56f0ace1752433c5710ad21752415c23f2bb1207e352833a902f0b2419b46478bbe183a191c0830f45082e10586471952106c19148139a8a121a407d30b07dd191e4078e230b26082c1368d811b720fbc41f87fd16b60bdc1e68d988417191c654820b101f098c136810f1a5e36043e5c5b522d5191e105858388360bf62d0810e8417082c6a482950526160a105ce2305fa164c32382fb0416337c1508e1f0bde36e4962883b118a19b4152871f1a5e0dcc2d0c265010d082e049864701f236e41058d632972123a105c6471c460bec01d820b0b420bf43e58e1f07e620d441f880b0fa2449c95f8349102d1f2e17d80df06de0b14a24880e8c8f388c2d087cb010e191c2f7859306e61c7c2238cdf1b72204c1788817879a3602409c2fd22ca4b12323c5a11a1e387c15086468f97343c2e1800d0c8f06e466f45a19b320a7414f858399be111c70f43738b2e185a105c0db01b2082a191c08704de09c41328d811952043c0458e2306460bec8a18db88647528468742fd8c7618e4105cd63297237f20cfc4fd09ee12220cec347056e1a5c38287910cc6205c40988cf11ba0bf4a1e86cd0e6e00ec2c18323104e480c84a837506e6081c105819d033e177c14a8e2b1056207c31285a10c8e041c3e591790c15191e26084bf131a551c43387f308be191aaa3c80905010c8e33187050f220adc1a388170d2e233c366881904ca0c8a40bc8171046551ab1ec511045e4cf2315c7370ede18aa43fc6a3095d21ae43f886aa3eb0d9c8fa563b8d0619cc2bf56398c461e3ab1bc30722c158d62919324ac5306c4b1456138082584ab19c143046e062ab18c4650a014c5698a8738ac5f0d84581562d83661c6c1c8562b86d608ec1ec5629835a00aaa8ec42f2a394b0e0d992c2ac4f1c4c38b857eac4b164c39882f72ae5588e2c892c4800714e429a8002ac4317ac2f684fea5e700e4979960aac3f14e429a85331865221eb0788872c21586eb0d918ca273503c4209138ac3b14d429b85331885000e4228841109e20d421380032319586ea5384c2ac1714e429a960aac3311ec66a561783da4c42b0ac6390a6a14dc22e56118a6a14ccb085613812a00aab08c72d0a25583e29c85350bba1092a07c5390a6e503ab06c8770989582e0428426a4fb49f4b04c5350a6e036c22f4887a242221ab03c0eb0055581602683fe8587191416156038bba10aab00c4d52bb54d6e352878e87f708c403983fa878b0f143b0438187024d6aaffd2ed05a94fbe2c993ee91c308c403988e08ca31954328878eabfb16d412f55fb8c9619243c755f9845a0eac05281d0a4bb08b492e55f7823204ac91a55f589b64f4a6bfcd7f044d57ce350869f0afd57c62f78c44abdf1e841b395e6abdb1a5425f86d2abd70d8c95955e98d46133437944a7826e12fc25355e7877e2c0aaf1c5d12bc557963c184d12b814f1e3cd93c6abc7174c8bf55e18f3a1d62aefc797278e224c44a88d1116e1b2c3b98630abbb19c45f655db8d4612d2237c46f0a0d16ee2dd878e823b04740889235044e069496c55d9847a0acaaebc1f9034a10d2971d2e3067d0fe624883f9091106260a08188abab111c3b055d3843a574609081f6ab9f193c16d55cd8ac215ac30b548d845a0eac052948cab9717ac30b55c9877e0d9458155c78a5a1d82ae2c7972249570e3458760ab8319fc5f6410f80a2021a084c10f000a0422adfc5970ad617ac8d585d4a95b1e6ca5655b387ca56caadecc5718ca143c5b055bb805e4632ab0c5fd2ac154563539514a9970d34a6555b9806643a2a6fc70f29bd1b5635386d4a9271abca4951f78e2e47da9bcc3bd26f1360e29a8d82a7b712ec9ed5327a6624c9a8f3d54b23cd56de345831aab6b556ca63542f824e12428b8d171212d508e13782611fe55086a109423285d56ce2db857ea59f4b3c8b94fd18f3215224f8c4ab090d27ae1328fd692933f44132909c927724ec4f88948927724ec4a084bf13d524ee26084bb12753cb677d8f2cab6315fca7b898f097a260a77dc29f1df540e681c8f489df70a8414a8efaab5f3f8c13290caab5b026c1c280f1036956ae1cf8b62ab533cac14990209fbb42fc1328fdcab4f46342898889911220e2ad2ceef03863d52ad1c29d052256241328f029dfb0a4414e8efcab4316448cd559fa19a09947f2559d9fb2099485640a9838a043400580a8a1e7437c1328fee9eab3d541328f989def3bdc1328f4a9ddf3bbc1328f349fef43cc1328ff6ab233fa413290d8a487164401e92430cdd4ae695c9590a9871a5c2e6862881bb1e6c06e94c29cd739ac13882631fe9566e7ee82631d5549be2f3926f11714a3e3cd928f0c5d4ef63cd93bd0a95566614a9014ab2f17742ef900cab2b049c0c74e6fab2a09b41308e6eab2b3a841318fd4ab273c841499016aad30a84ab45591a0660a4c79f558fab1e3fe41318eceab1f09c41328e6ea4af08cc92b558d84c63fcaac5c7fd04994e463609390ab130a741488ee8ab0f3c9c149901c9c6b0a4471a4e6b9cd60994765558584c63bcaac1c26d04c63f5aac0d57f0526397aabfce3304ca) (q (ReplayFast.packedGroup 6 0x1c0c29789248d271e64a18854511f612ecb36891489db13b4490857dabde2414121890089db0f941f484b7122a08e448884bb09da24141df835923f2249448f861f01ba181448044ed87ca0fa425b89150d2a12ec3cc8351123e17343498544805300a4488891f09da135c2be88fb12020fa42448127048624122bec91b0f36135c30f81510466481caa585c30c6222ec44b854d097a254448a44ed919e248448f85cd1242247c3cb89110c3e14e41f283e9123613b4243954b0cb601ac2be8915096e59b4484939911f515f61f383e909761a546ea8e0d110a256c48b44ed89b2132c47d891504660d549f2402987d2255401484ed0cfe135c24344ed87d213b409094ae89db00a44bc8341078623840519207119e0f9420f84b90996111c3b0865b12c615f411a854d1126225446887c3019a4f2490984ed13b123860149207119e25e41a083c307ca0fa40fd954506da12dc4ac88e112c7258c502879b1419258e3cb87991401256625c954a91c303e490388cf11c2120caa548e18ec217f42be82350a9a225445b88e112724ec44a348e180e64b922beca051402250c4f685cd11c100a6014857d06d6481c26b856f07ca0fa4243916b083d254626694fc8afb0d042be88cf07aa0f342b385750c2e4cc411c857907d2123c0fb868f034e57241ac92072416258c498d58f1cd61cccab8457d8afa12e42b385750c2e0f9c07c812112a2112c051807329ba03322bec5790ace0fa4244966f090d00a6998857d0052159c2ba856f130a2c0c3be89312a02136409083f89263009458187a112b2028c467877b266215d4903954b097224c416e812d2966069c1478951135601cc1aa8a0513f22854506850b136d26ae2b385750c2e01cc4d54951927224b44a88943128e187c302823525ad26ae7508e952abe450a498d54b099615e4014856707d21a3c24780f9126243f416c9381134f0a947364931935e031c49889ab06aa4f6a4c2c5790ace0fa41df89850d1e123c0f58958930b159c2ba861707ce0fa426b848903d6112a4bcc239078647e24b1ca1113aa27a44fd8a1512a2271430f87970792068429c80bf0e1208c4a1a4955804a005c05b89548fc708b43f191950f8622449ab8bfb13bd256e37f84fe92ab25544acd6630ace15d430b4955acc617f42bc85670aea15bcb3b967d12aa08b44ac89a72cf525668e592072cee0f9c1f4895913ee264c4a380a500e6391472084e11c7d25668e59207045a1e7c012857512b20d641ec821307760a3c4b180a512b6259671a8e3a92c715e42b385750ade24b44c2898f097a59e24acd207045a59dc9058959014a26044c4892d12f214e405f819b00e60f2c09a83491cae03e49b1495992b2256e039893917e6250a4acd20707d255fc345848709ae233a4aad6632cfa59dc3cf85fd07d225544b0896d12ca14e405f861f12c6256c1e589592396481c4948231026a01cc06887bd10ae1ec495584eb09d23b0a4b1c3e507d212dc4b1968107b225a4114823b25ae12f4494568187ca0fa425b896306be0d8449489712cff1e5c2e683faacfb59dc2fe83c12cfa25544acc24312b159f6116967d134f029412189b3134e2fcc4d7567d8af2159c2ba856f2cf726044c989890c3e59ec286898eacf7264c2bc85670aea15bc947898eacf315e42b385750ade26044c99675131d59de1f383e928d559d630f92d6915302fc30f932090b34aac42c88a8ace7050c25854fd8d4653f2b38c8950f864f22b37c12d0d1d59b61f283e90286134c258566b8f8a0332b34c21b042a07dab33c21705655996b3290c7052a407ab32c291053e40dab31c3e708954cc60d49330acc30d84352833b0672088c156878e822f068c08b81f6a96708e4a59565f86c64bea0e9c1d30635597611b9382acb72dac1aa8aa8914b050c26a88a4acb342241778f9c83c3004c00881e10369595e7c882fb219d1d3617b90568e871d343a1878eabb30664aec522d845e143491651d7899e475a958c511045e4ac2b2ac09d08694c9e28e9326aca717a42f5878eaca3130409a834d273d55061d49540ac9f1cf43a18490ac9b1a949e954278ac6509ab25c0f5229159262919134aa5b1a8ca9656478f121dfc37d467d8ce219f42bf50efa1de43b26c0c7a11b0150e6a1c8ab8ac8b031404e8226ac871a8c357836ca8b71e7ca2d564183d6543aa77c3e5080e53bc2bf563f87ca101c36a857ea8ab515454540d782aa035c95f4c1f86e2307c141524d807a4932a67c4bf026e533c253562f83364bdab15c22f0a1a152ab03d19927ed57ae1f585d5212d576638492f6aa8f08d4a6d5503828251caa6cc6af29b1062611d8188a9c70e749e0c2b726924f049944847ac1a211a7b6c2e905ee0bec7b65057a9c60b9c17a9056a9c73e4c1718f76a9831a94af541d183320e8c0e854a38f4258aaa3ac79f0786538a97bc22f0a1a46dc97b84eea39f473c347546f8cfe1d62a24c83d2589498e93182e3223e1fd48b952ef8a7a4bbaa1ed2ed05b5500631c80db280111b60d6846d0a014c7e2c9946ea6331654962530b8aa651d2101c0432c0d0336066820301a51fb61e581350fd9458e05f931918d9449e05f91849e0b1814a464e2b84ce09ac3694e238e2a540a70fc711237537f6ae692609b730e9c5f24d99aaa647420cec39d0339149e3d0962e8883) (ReplayFast.packedGroup 6 0xd9448148f78f3e12e4013801d047a15c400a807b11f255c425e8867081e1b7c8b5891323ea1d74b2784b5220a04c2128ca11121623dc1ec8bfb0476241c47c834904a139162fe88ff07860f04706c2431c19243e11f8f2d0782240a2d5c8ff121e23dc2998241004608f42b8823f002a02dc2228447087608e447e890b1c8a24743cd861f0b56248ca3a8f058ec225e43c3878522d60accab8821d260e07da2d5c3c9048208f411f87050c0a26d485790b720aa408c7f185ab0b2a466c2f3863f24e139161df89038486240a720c5c30c6138fe34383149c6b22ec3e288b50fae08c403992a725b538364ab8903135a268c0528bf29c030f0412189b09bab3f5413290a29ac7555c4fe4bfb848208f411f8215042e4b8a5f6c241047a08fc10d821d25c5285697c88d49423090411f838d071e08743c2882a941b08f4504c4b72afd281677582631c712806295812d0921041630f810493f7099479542c182060afe039816a84f74324174905084a3090411e823f207e401c1288fc684f31e4c3028736823f090408f83bf0625094613d827905820afc123824504a12376118807302c92216120836707820c52418c0a500e638e22f0c79311090406093831681f704d411586970f220f2c381850f033614d439c94e7262a238c47388dd020203ec40c88d11062084444f94cb275a1b348d0927b00fe178432285cb04a127e67f282631d6527de31082b293e70d64af3457d8f061df41d9857d072127b63cc80b08d9f1a5c09a87d7103223440b494cb0d9e03e49df49e9878646ea4f1c63b225219aa4efc01709ae19fc3c195e317d9276626695da8e0f57b438384a68dc72b2c3028ace8db31b64371878e93ab1e243bf86f293a3426414a9010939b0dac4bc49c980e62716aaf8ea093871e6c4dfc0bf1c0126ceab4947a935f1e143ae49ab8a52200a4cec3b51605266611d835f0f3e0edc1ec49938f061d724c7c10310b523f61da88fc93130a4c78d4985879a3e4a4c0c3cd1e5925f6221848e92e30d3c1aa80c692db0f34ab8496987724cb24b1d3ad2ca209aca5e4961912650c24adc0bf25b92566109839292ab0e341c7821312a31dec1ec4947868225e2406c6451019250e11b81f30436063249cc4c9125b529c1f6491f8f36187c48f88a29253187c9de4925824e0d94189492186ca063248fc8972c55246e14e9142922f20d498c49158d4a1bda488d01905263c8a141c0850526179c141890da2b64fda3b8c75706e5127643e8537092a12743b8490982be0fc2482c21f0f1d0bfe01f8595289a0bfa480c6a5067120360718371058a203412d48fd834e0e3247dd671278d23a61768b5a91c30bdc17a8fa6919f410c174909a9153453c27f48598a56121a3f1c2712b191ea6242844a8d2716341f745c985d248022bcc7830ef61bda2bac79d2a9915be270940c8acf08d406743e5846a4dcc2a540298a5e112a00bc029002e14ac1f244ed8b9a031a1f3cf6d20ad0f96276850907ca25844b680bf0c3e25a411a91d1294a22542e687c312e24c6c1f384dd12510fa63cb83da87cf258405f92da87b702fc30f85cd250d0eee198825e804b187c00fc235251d005e014801709da007c4ce85090af2159c2ba856f131e260405f822d07ca4d5c44a87c301a201cc49689931296173498d84dd1331007e27680a5045a14241f383e9003e278c50880bf019e1efc8ca95f903a2066c4e892c313ed007e27680a5045a142400f802513d2275405f8199073e4ada012c0a5045a1e4c30288e91152272200fc3e907ce4b0c27680a5045a142400f83ab13d202fc06787c3112a4744504401f89da0294284801f253e27dc50887e30c81007e5008a0913e61e4c7824017805213b428483bb036e009400b80b7045a15e42b385750ade007c4c08993131e252c2e485cd06d6266200fc22d07ce0fa4052801f13c628049e487bf0f86465444a94c90a9627444b192c306ce27dc4d983a50c81007e05283cd07a6007c2b783db06d60d7c8e588cf12c6097c25b89b713be28144d780bf0c3e17341d2955924b912de138958487b7029490383db00e624e44a193c9222247421edc0a50f3e38ec4db8965074a0a944d7957f23ea233a1ddc1b7004a005c05b879f09da14242bc85670aea15bc1ed83d9042608ec9038693131e250c05284b700e6358c71c8965135e0d2414783bb137d1a4e11685c9014a1a4c1d2839f0f5247444db88950f864f2403989388f53251c4d989d100e60eec71c834913851a4e052929f1c7601cc4a345c98af2159c2ba856f1302264ca7b80bf24e647421edc71f0a120e5c1db86930a460f6c4c989f713c602949e4927f0c810f6e299822d07b61e6c94f91d1130226244be888f017e187c4a5819b0e120f2444f928f0b92171442c92f70c7a1ea2349c22d0af2159c2ba856f131e277c4e680a5017e066495b44b787ca0fa409a8137137e12dc4f644ed9236247c27688fd045e2444284861f0f36152c4488895115e22dc34989210f42240447d890d11c20e5c1d583a5124a241438886810eb617f431748e187d20f9c961891726fa238247dc79b0a120e7c44288e18a522492442c60527c11a4e28484ed11fa244430f85cd295915f610983d889db244429c850907ce0fa42768909079615f449087990d2e247c30f8693111e227c37f9465122e))) (q (ReplayFast.packedGroup 6 0x243c1e240d3910a034c1ed801d047a00542d5880300f6106420d836b11fb508c8b84803847a22f420b88031cd20f34130956c900708f413683cd2ad916ae00e823d002a528c03d88bd082e566a1edc88501a6007400a83971422528c03d88fd121e0f6c2d5880312f214bc37886eb2baa23fa481c5cd0c612216069823d0ae2219c44288bd0832508c7ee83cd1f9e0994af548bd847a25b4736488590ce034c00e8023002a0e5c508888500f622f41e280b711fa23fe11e823f120d23f647f8991125620ac4bf48bd803a005403d85690aee185c45e879511fa23fc495897f046a01cc4df48fd847a0e8448189ce917b253450789e7124620ae118807313850f161cb879f0a5e25e445e83c5088e44040fd882b061e26ba45ec9790a5e08e4442839710060db45f681f903ee120caea4885872e221426c8802910b090449240d3848212e406983971422200c47e8885121e24941cb890b122622f429495c292270e8c1d5897a921f09041b38e3e910b23f425c80d3100615a42bb84430c2e472c48786811109243e00e801500f6008c05b88671216283411e81c91cd5242e49384c112dd241e5069581052e55aa47ec4b901a6200c1cb88fd088e110caa248fd8972034c40195ef10ce0f1409688fc92071814ac748fdabde0e5c120801d047a0054189836500f614ac49888bd929a130450943c5847a08fc297897928ea0f143c2830f05660874a594803872e284411e823f07b616ac11c852f0af6200c4f487852ba60aca401c447024207ea2bdc79f160614bc11c857b088e44040fc882b17da1e14401836c8b5716ac45e897b074a257245ec3990736254a2d5c97513420e7c4ab457b8f3e090411e8571047e14bc58189e925ce1d843c2916b0566088419f95c106d90f6e1ed897513420e844dc43db87b60e741d3897a87b7266c1cc89d284a3090411e94d90af615a42bb8571244a240449d411f82865802069c251046a12e400e8569047a15c400a80d313c2047c1ed85d5141639b4abe8799097601ec208918713de08ec3e18143096222540c684650a9604846b143db81a6047c4c889e104a208d425c8241047a08fc3d0890113820f6c11d94a31c02283c2d5806b0836461cb2387c3056622541109357031a04844b545ab8972090411f8191031e4734110882b0f121e1437b83950d0e04841e343db932200742b48577047e005403d894500e60d244e28e931c02185a08fc0d313c20944120801d002a0f3450889cf023e27041ed836706d626c403d8945056e01cc74343db846a12e400e8569047a15c400a85d5141655c425d806b00f610440bb89ef230e0d9425887bd13621194411934913e9047e120823d29b20d7c1b0947881a7034c128879b046a12e4299811f12fe16ac05f897912a60f6c50891f912f62fec11d83c9033225dc4958073069204d49b5936287b725e44a9861f017e1e6c11a8533047a0edc1e7897b0792066445e957d07b6265447bc67f0df122f62bd82410ad215dc11e85710b86106c4338631120222ec45e897704221fb4099819129ed047e06982510f3608d408f85ab803a08f400a897f017e187c1e685ab2ae201ac03d83db294626522d5c5c310ce18c41b588bb12561f1496d411f8f3608d42bd85690aee08f42b8897f1336047c05f85ab0f421754a7a957d07b516ae508897b0a662c0c1ec895317f608ec9ab819912ee24ac3f6889a823f08d411e897f023e4d5c288889512961f0c2e1957d230d047e3cd8235097214cc120823d047e25fc4a980bf0c3e23f44bd83c90e0a047c73685c3081e52948c291250a161a4424d8987271a260a08fc61f00d6106c1ed9187132a1ef41e886fb0d224f8a069c251097215a42bb823d047e034c30b85ab023e028c0528f2d1206181447b490392e60efc12189b8823f15a42bb8617003a08f400a811f13ce4f2447c87c30b86173444a8e6d1426474403d85091206528a08fc01d047a005491e86051cde2fcc03d895f023e241a481c5690aee185c00e8023047a08fc00a89e7017e4f2447c87bd0b86173442b8e6d14264aac1e7807b2c8e1084159844b044202dc0f5818c8b570f342b4857701a6185c11f8981088a005401180b7014609441ea85ab0b86219caf7890711f31e6c30f9285279116ae25c857b003a15a411e80152ae201ec0bf94a32b921a3c24840d3847a15c411f85ab01a608e4a3a852f07863c12069c5ab0f3e094411a80230aee15c411f8015016e260479683c11206029494f88f90a12108421a870f0eb245bc11e957d01a61ef442b929b120f090c4d149038486255a47cd29f0a12112a2d5c2510f3608d425c85fd088e110c21c88f90b56257c94f89030a1a02e44ed882b0e1e13fc3c4846513ae12ec25e89e5126e0dac9e945ab8f3614cc120823d047e23f41e1897929be271c88081fb220a0d044ed83c910564b8c07c87090c3226f44da862f0d2e22c471a89e5104616aa481c79b047a08fc94f925d0a1a18644ed82b30e1e0874a7648f9887217f405f861f2762497445d88b10f8a217441192db230e31b403583f5083e219c2d58927239638322d5c241047e23f41e194df2bde2734293893f126a24cc9a4892e84a3247447f85690aee08f411f85ab04a2248c30b8605130223de7379593083609bc81c425191fe16ac487879f0886391412883d311ee) (q (ReplayFast.packedGroup 6 0x43467c829f0522345c06f8cee968b16548a185090432087c0fb8b4519f20fc40a891ec968b14ec1cf83ab168947b667c807b23d9443e24a8580a21b061c23e86e90b32103c20d910d1a4e098c64d510da40e443424a910ea40f481c6928263192d481e9fb8835108217542c0859f27f2320a887cd2b04c6328a886cd2d04c6329a782c53d130d381628488130c6a385c8c28db4999f450c6e28ccf006e4fba6cfc2e905ee35520c3c509030e34cc2cb878d0f0e08943c083cd0eba527c1594d3996ea2ddc2858b7c919314ec29e910d2936443c68341879a66061c464840f1bc123260c38d331192103c6d448c9830e34cc464872d081e3772464c593233620ec46281871a66142433688c9082e121a464d4b9081e356a336c59305d255d20c3cd331192061c20b83df0a12121c4098457297218d433685ad1a6a349468e803f05d23c12336c5931a72466c6e08d5905d219b4460889d0bba177c6d687271a7d34e62c9883510762274462866d05d235a42ee85df1aba1c9c69c41879a660f7c2848d371c5e37142d69561233620d420b88130c6a061a464cd33119238146cf8d189c0b34cc464872d1a2e367e20b83df0a12204c31a8d9f2ac21cb469b8dc50b5a466c41a8187913a17742ef81869b3f14244098635090e115c29e8d351c5e370470a8d690e6200fc1748d9f24020c2c1318d0302fe32c2464c0f9119238bc70294b9221a481c14f91f4a40f450c6e24e0581f23796284848e919303e4284813905f600ec6f28d2b1a6a52e468e863b11b623243fe884b079a34826f2c2fb007603e46998509091e1244a5c841d04c632c464b8c890c763c126aec53d0a763574a4d8de49a67021c1328d329ad314f429d8d69293638128fac3cd1b4928e65208a390a1628ea8f6cc9302ba365a8ecc0d91ad546ce6bf8ca702b6342a889c0872226043a8d7c15d02be3232889c24f222546a630f879b2536448c31751a1a93635f28c7c0bf0c3e4b1a8c2c591257945fe44a87c30acd45d639687311b3d459623e84831bd213846fd5157825a52ca8a7cdb51ac237ec17f8de8a29704dc9ec512986d657d2887c2fb1c0d44368868d1905d233ca886c2fb05ce35aa409c813092142de73d8bf4a13718e431d8db12972356282bc5290cfe486281ec77b0f064f9a7ead5891f620a4c776457d861a58da202c69b29ad034e1ac857d080a0cec3bd80d29f9f1e548ec88e7112e151240fc7a101a6207a7b6cf4d052640f2342c041260919d634286750afd2ba60448af109762ba2044c4bd01113dae07496409c4f16547134f058b221cb48b283f28d4f1a9c0a384b09dd307f49614e7b9662143c5f44e5f814a4dd2722cf2305d23c2271fc2fb1ed538d635186f69c1b1e6c3184e0188ca12c2694d1952bf101960328d289ac7174c2e8857e9a9b143ca464bfb8f364a92441c70f0cfe1e744ab8883090e4914309846b0afd2fb63cf91b2979f26c40fa4b35a0020a5482a444184721e7c1e184409427095c971435b86b64bea508c5290ec1283e29081a90b55283623293670a3e5442424c23524e91a9e25790e70d4e0b5a33ec0010012042a200c849080115c62b885b50b6601a401545bb899e463a2dbc5b70b75005e00b867c8407005c1014a0b802e58ea503c0172c2527f600b962693eb005cb1449ef802e57da4f3c017179d279600b95e293c3005caf9411d802e04724edc0172591275e00b956693a7005cad849cf802e35324e6c01727bd272e00b93b2938f005c8d449c3802e4b624e0c01726dd26fe00b934a937b005c8ab49b9802e47b2167c017059d26c600b930891bf005c46f49a3802e452a469c01711a5268600b91ae933f005c8bf499b802e443a4cac0172219052e00b814a8057005c015457f802e15fa4c8c39d2691261ea1082431307340c06346558caa13cc238497f802e44ec2fb963a92f704d446e48a58d46229426a83110ded25de26686f692eb09947c04973852a0a84774481181b218ec408496f9f6e0a4c77a493392de24cc1a7899e92df0d241a1892e92db55ac72f448b89ae122a4b5c2611de60a4c7da49679dd6099478f495f899658ca493c22f124d17861d085e08e9b0e5c3a6495d8f4259824abc70f28c52536266952c928b1c3ca76493f806e4c7a0c4c35f0311205e0a2881688df06b4237493b8d3e577249bc093070124d600b80152469013e29a804e92570f2ca1a40a9806a02a22acc55909211cee1d1873a819708d406549278f2a4c0a492c50f29cd248e1d49486923b14dc99b49198c3e52da489c3cb2601243e115917492170d4ca204907852a39ea47fc4c128620d343678892917b1c3c8dd488585d218ec9f748038352148495145ab846e574200ec241047a00721edc4c124ad0f1619c83370efa034e10a83d8804f08e459a401d86c2240200ac5690aee08f411f80d313ba0f144fe861f1232262c2d58015140e185c3028c6f1e5a3f8c45d80a304c659aa00ac5ab003a0054013807b07b615ee11d91f887b7034c00e801500f6262c1b283da804f16ac069898b12320f140138569004615c400a88bd0baa105ca51890f0af625044d680b712ce04c408192668b57034c4c585ab07820f6a2d5c0d313ba246405f898b13fa187c503932112ce0efc1edc24313590f1606983971422272c4c58399073e0e844d68967140e) (ReplayFast.packedGroup 6 0x52e46a8804f05d64d9454392e91509168614181870f021e2c37a810f05061682228c28305fa0a0c043826f0506021c2c48909030e35d46468d8b233620ec4628c9b198e32143f88c9f1aa20ba431d866b04ca1144045818109c9327e14180870b12061c6ba919b107623146c585090a7a14eca4d84871afa0604b128d6f060a3daa642c283010e16240c38d75233620fc3e8803f0a1203e4642848f2972354264dc283010e16240c38d75233620fc3e8800d030e14f429d81c5006a041c64280db23423542642c18701b2042c17082eb1b152d16175923e92130a0c5ed48e984d6043a409ce7b0a22142c59747e98d6649822a0c2a519090c7e2cb8263241e347a017c02f007a00cc640402f99fa00bc64b4283882e0a0a167c2950c8d0a361468cf705da33e2146c2ef05ea35ba141c40f059e0a0c2a081870a12088c29e878b0a760a3418f949b090e441c19e805b0fd10c7e1418541030e088c3c5831e8fd309b464d443380861fa2146c2831b520a3416785411026061c28482230a7a1e2c29d84331ab60904a4d8487220e31d4327833d06de4fdc2da883504da15fc88f8c9b054a175c0218d410fd32d141424433850615040c382230f160ad418f428d859e0a0c2a0818704461e2c00d80e9051a0c7e19d826104da349c9448c9a859f0a0c2a085090a7a14ec1fc848901aa006ca5c828d1b5234046ad82e10e4e3742146c53d1b350a0e2a081870a12088c29e82190f1614ec14194b906760a340c683f900360b3c2198cfd1ab2057c17087e9063e57f46924433859e14f4284853b051a0fe406a8283297215042198cf305de1c9a219c54105be10ca3f4c53d157e2b5469f951915b11c9e0af849f807a471a219c2cf0a7a142429d828d07f2035411181870f160a0ca5c833b0a821654130826d121233b49448c80859f14f4284853b051a0fe400d80d50026061c10c8223031a0a0ca5c85411b6a358468582e1007a0fb441f87d1021601ec667428d850611f46a2856d0f16061c89f42838a82204c0c3850904461e2c29d8489090e09841418d2d1b6a08f42da93f7106a20fc89087fd051a0b3c2bf84350c9e00643f442cf8e4e351c11e85ed0866385414a914305be09b46b08ca701d2016c021802a851b36d428484870912453c6f4916518ea193ca06857f1a8e17bc1bc8e151b2e0a7c47442839026142424484870a8209840c3849f047a16d4111878b1a3a0cec327857f18ea0dbc1848219083606441418727087610e41368c97196232148b48c7c85070dbc2848219043e14ec1469251008a112c2f786132746058c64b8c9f190a0a0c63e428d8446061c3c5833b01d204c41678225043e0a3405980a09a3b142424484870a82098424f9107251234741368ca29a3b34741368c969a3b4fdc41a885f082609b4644449f830e088c3c5833d1a56349488393f7093e34722a0c187044a088c10c821f1afe37047028d51221a347c2a08d671af915060c3854108fa35142b6878b227f1e0437b88130ba944360c38e051aa2088c3c5833b1b8215046ba821f044a08646bf88130f024a24646803307da20d442f84131afa11f437b920e9c0b37042a081871aea087c1128223043235fc284853d0a76526c2438d7d18ea12541b793f7106a210442f841b191a0134201855708ba13846bd8727087610e469e8cc722d2361a6e0c187081e35e26cdc5b3081515060c38d7519ee20cc41f87d10a121224a5c8d510a7a14ec1fc80d5007a106c0c3821f044a088c10c8d7f235e15026b3c495221e507c9fa4d3f830e1e043c58d178d0e1bda667c2250446086410f91b2983f0bbc68548138b32359a0c3c187049e345c40948a1808604c2409c1871a7e307c2848491090e03ac409856d0a7a48e46cd8565241e22841b583610262003c12f48a18a12228410c821f03f20f0c1cb88a11b82061c29e9239183e14242488d9b102615942b98635241e1acc667861708961c9c4c048a19b82061c29e9239183e14242488d9b1026159469f87870f02443409081eb0eba52ec223920f11421acc5fa8be7097a3812886c1870a7a48e460f85090922366c4098565090e03ac69f950f06d6483a6e0cc1f0a12121ca5c83cd1b3f367c6d282e31ad5359e2848565102534fe60f85091a7e0c3418584909a7f061c1278d3f01f2370269fc187221a34fc6b387f0a21b142460f8187061e204c2b685650a7a48e41b3835923fa483c20f4dc19a7e043c6b3c68d0d0e483a69fcc1f0a1214f429d952b063122862849175114134ce06094689a2f1f2c0874c1f830e093c60f8417021d307e1e68c1f0a12123c22b88c9082e1fc404394b90832136426b831906da0c746b392cd106a09c44058cb526ca3222677c30106520db260fc417010e10646b38483082e0f34043858908ee10648cd883b118a021c1388cb5194658946494bdb84e2021a5a2c07d0055061e6998417030d1f26690826319251e3601e8bdb0219061e88687c9079a061c3748509221a16648e78489297214f429d83f900421e343c382250f02087c3af839101be0aca3e4c53d0a1214ec1fc801b0042035400984892972061c3c3821f05ba1a2c1868391168a33f46c68d590076071c08687c9227e447c40587f91a2e09342a885530b1e307c6774d17853e0a44677cdc101be34fa5a2d3f7007e450c41f87d1168a)))) (q (q (ReplayFast.packedGroup 6 0x88c8e083cd051910fe6d884951b910a36112804d04d201d4063853d1a06088c10c818b030e03e435f853b051a2f7c5f08b2d033648b4475829d16e50a361348225009a01d44a780c709762cc40cd8bd70a7a1b0432d81870d6e1afc3c387810a6210fc3ad8bf50e060a3491c8bf114be187c94880bf045a4494458849d18ed0a363e4872f051901d61128075024e08945ed8075009a0c2c3c3821f06020e44134826306b219f46928d212286246c14f8291197634d4af88d1a8cfb061c105853d11e216d400c9261054a585ca1086b51df6339203ac0750cb6061c105847b29720f3418c41618aca175203ac65b091901361b386b304d2061c105853d17b6170c37480310cfa164c464909b0cd6230446388410f9e1ed443c82631b9201341b5807519fa11ec6d891eb092a058420184c317c646dc2d4955a91931acc374867d006209a40c3820b2286480431a863b0c7200546b183cd1192246c14f82911ad217bc2248cbc91933654a5c8d548cfb09a46e29143050647d203ac269030e057433e8ac315922b2c4a58074863f12ec0634225863e323446491af17b6087c11282230432105c6bf48c99aea09a40c3820b0b2a492c6be84792972362c40a8d50863f061c10582250446086410f8cf7063e12046bf431f8446086425c8191030e082c23d8d7d191a09a43c0853d0f1612146c586f71aea18e48a18e2704e2021c18f8d870c0a51e240ac59116891dc60c38445041516b61348c97240232d2271cab912162e2221fc1870886082a219c53d0a763224a4d8ca287c732d41318d4a851b32c41318d3484d30a341e68268851b0f8c17e843309c616b421f8415051a00ec17a8d951b22363488785952865138e134843f0b5a138c3b888148b5b0f8c0c3820b090a10fc20a8269083a0a344738d0b1a02341c6798cfd007e16548c688351082443c3b88cec887f0f8c0c3820b087e324c17a845b890a320221fc43f010e23a41f1443f87c609a437482dd030e082c111853d043210cc25c84850316261a219c3e3030e082c23f84851b2e0bd468543e3887e36942d682f508b6385c4738d6b07c609a46e2803f086632d420a8de107da20d4420910f0ee234da141c18704160a7c14e8282886710fc6d282f51a32239c6b5826905ba1e1c10f8263086634da2d6c2f511ce35ac68c826905ba061c1058087001a33a402281ed037e05fc6de445b993e346221fc18704160bdc17d8cf908b60bdc21f88e71aaa0bec67c83e304d20b740c3820b0b5a010c20a817f037e36440f68ccb1b1a00dc1f688351082443c690877180b651fa2d6c2f705f633e464988e71aaa09a416e8787043e098c2198d20887f239c6aa82fb19f203a413482dd030e082c043800d199607b4a87817f04e2324a219c329227a4d0a1f1c28d1c0e0bdc6ca428d830e082c22b847908f62322134c28d04d2362c1f182f71add0f8e14688e71aa209a46c582fb19ee03a41f182dd030e082c111878b08660cf416b8573087e1dc46c3443f851a09a46c582fb19ee061c10582dd0f16239c6a8822308660cf49a1836f190a08646ba853b0a7a526c6be8d1f133234f42c983e30c720a548b48cc71ed610fc0c88d7b082a4c5c2d68d7888670a341f185b5133234f41348d8b05f633dc4738d5101d2164c12082dd044a088c3c08219043e1e2c5a8836f190a1bdc6bf92611e0a361c0c885df1aea016c219803f2859321614682691b160bec64f8cf696a3061c10587810f1633842b2920f09021bda4ccc28d04d2362c17d8cf711ce354416e82230f160de49a182a506790f8e14682691b16021c2c280c10a7614f44738d51293635f431c83e3030e082c17d800d198e35d44cc843f1b0e466c5a88d7a98e700841474b5196a220d2134c2fd051a239c6a882dd030e082c2cc82690a521eb2134c28d0a7614f44738d51293635f41348cf7043e0894111821908a235fc3598d750836165464691af2b7620ec43b91eb04c64532473c2e311cd314624287f091cf0b9c4734a81944e288c25d8a2a91cf0ad414688e71502364a60fc00f26452a060c3820b090a0a341e682e91b1526660c384490415239e6cf826919f111460c3847f04150a3622881870416266423f8c1f08a209a40c3820b08a211e425c828d04c20bbc29e8c852472341c24a8d00851b114432d834f0682061c10582230a7a086429d8999051a06341cb875515ee2bd457e87030f2a1ce447388970e52288a4ccc26908a30d441a1834105ba061c10587810a7a1e2c29d82df08a2326c07c8ccf0086120437b8d1d037e349c1cb8c73188e31346028b5710b61f744119095183226645cf8a8118a248f462a4c7388a2061c105848118e611ec17882611c0e12546a54d2786821e0410c83d89a3b061c1058781043207bc1ec4ccf85e209b465a4c9f830e12041054c9b85be0bc46b54c8585de33b2228c2ef05e23462141ce2f089233a2134c187090a082a0c3c187050609bc043418784d20a0c04380f9001a11440a88187198e0994138808b09ca3232639c2f11c2d168691d825e84d311441348de529720a0c3c581870f021bd42d0831712e109a614185a1010e09a408745a18506021c28485a109222426132810e8b43106422882830fe2021c0c38d75259a168441d88c5106a202c41f803d18e614ec646826b00e6043c6f28d8b08ae) (q (ReplayFast.packedGroup 6 0x11ec66b408b809a01d4028849505fa021c966883b118a022c02692cd107e1ff4134826f123645cc6f8804d00ea4b3441d88c500a212540c3820b2812110c6b4408b830e082c66b8479297233a4a048cc080eb01d4043826502a501d6026802f030e082c20a877119a2110c6ee91d504d24b3a028c02f019601d4028841b030e082c21b8087009a061c105808b021e16044208835259a3142045c08709721e0429e878b0de637e43608c4c80a301340658075097200bc060810d010e060c132803f07da022c028883b244212346fc88c50fe2115ca048d5c818308640658075005e106c0a8802f010e03043f8800d02fe088c364821e844735ec21d8cc6843f09a4a7f40c1809a161c0608269259a0fc46fa88348433032c134853d043e12e41f140cb897209a43c0853d0f162f4c06586870845032e29e826917a612e41118219044a0b1203ac187041614f4298853b089e113403a80cb050614a429583f708a21e5422c843326ae223c44d882308b62bec57a8703087e088c29e878b06760ad4163920315b9116e11782230a7a14c43c5853b0982311c0cd87ed180a0cec15a82c72406306222ccb5709822a7a228cc5509822bf2219c53d0a6214ec3ca9357111e226c2198afb15ea1c0c1ac843f89462b42219c22f0a7a14c429d84c1188e066c1ac87ed18090fde111853d0a621e2c29d8c4d15ee310c6278b530e061e440cd822b125630041fb835906750fde115853d0a76310c0cd81870a620ad41638c1707924c4c90181550fd50a0e14180cb805e01ac1348187041614f40638be10f32296c29580cb165a02945b94075889e09a429e843300ea0fdc5f0821f94b6087c5f14075897200bc134818704161e0429e85310f160f8c5f08ac50a5614a41198b2d17ce066c9ab889b0fda2eec1b0807487c700bc3c0878b07c510ce25c802f04d21e0429e878b0a762f7c1f1c68707c50fde111821924d50b1629e82c5185d01360268db501131064017404d87ee0544044804d1b8a426c1348433099221d446185930cd510ce0268dc5005e1b0420d808687ef022402684b904d21e0429e878b07ee2f5c6178aed097e30ec211c3670ded0fde044804d0972371484d802f04d2061c10587810f1614ec20d8411010e1bcc6d485850d820fdc62c8423086e36b21fbc3df0cd62304463889d10f20fdc2614089809a12e401787810f1602241f1c41b0de50226017841b01110b1629e8ae8811301346e2909b04d214f404385850d8219ac46187a71a660b141f1808915e10f8e0268dc5010e1b0429e9419043f00bc0358187043d0b160268dc50d8209a406382838972088c10c8225824e248210fc0bf1091043620d802e80eb106c37d404d8b0600be0268c97009a087c653802f030e082c1128cb50d8a043423d8074844b00fc026802f043e329c1348187041611e465183ed107e1f446a1845a843f01341418087192e08942288cb50b26087c017826904c2320c2da92611962463441f87fd16b60a542a0428384de00ba112c04d007e325a10fc6b3043d0436026810c843f01340c3820b08fe11cc086c10d196a18e4651404d84da00be017804d04e2105c0434183830e10dc105404d992e1dc463e822504d24c6441f87fd16b60a74231402f805e329c0188269030e082c6da8595088a110c8c68cdb259e3852017c225009a00ba086cc97007e16b2017c269030e082c017865b0b26325c01f83ed228620d441d880b10be231443b807508f6328c31c95730b5a1adc086830b0602324c64483a10305043608686b3030e082c23d8ca304d2088c29e89872382087c25d8b310756118a10fcc6b04d214f4298845d098a2f4c5968703123e2f8a086c187041611ec65182690a7a054425f8d0327ea0c0464440758cb6325c01f83ed1076231441a880b107e31ac640848d08ae10cc31d88150b5a013c22c402f830e082c65a84851902325c0178187041632d423c8ca301b609a41f69143106a20fc40587d1021a01d488986e9093901d60c3820b08f2328c134830d0606324c644839f0c8a0b12026c225009a01d424e826907c6087c185830f1b4a37141419142843f013424e867d04d21e1c29e821f087e2bec0ae8d190d160c341818c5519f20e4467e88e7183110fe026849d0cfa09a43c3821f087e057425e8d1919fa1a2c18683032286319c67c83910742308a21fc269030e082c3c3821f0f9211e4345830d06062c444648391087e2b921f1c22500ea013424e86b5097e0f8c33e84bb04d2061c1058787043e1f2423c868b061a0c0c58588c907222b8421fc3a104c6450c21f43e3830e082c23d830f1c0e12541f146b5809a127433e82690f0e14f410f87b515ee0574474830b06020c3c0968da5072237145a986b5182d23a613487870a7a087c68c868b061a0c0c6278cf9072233f460b88e78742450a3dac4c1009a127433e87b5030e082c3c3853d043e1f2423c868b061a0c0c57e839115ba23241d09420919309a46c68d9519f2165492547c984d2371468c848d0b2a0fc4a5c91d88f6b09a43c3853d043e0c2c180830f025a36941c88dc5153e2b7435ac39f228519f611182192add127613481870416088c29e82190a76031c681818b01f211ec8e084851c0e37141f19143092a2f7c5f08b2d05061e64146c19b245901d629e807504d2089402680c71a06) (ReplayFast.packedGroup 6 0x12326f4c29505423c0a6f2c295053e39da3d6c3070f59337e796829d19bd230e4618f2693f727ec776409d813a27d421a4de185223ac26eed565206537460ae93a29b93052c4cd8d7e9b8b102401547ff89821ffa6e0d017052241da6decfb705223f8a6dac9950056022c0c64db19b1a36b613689b29b5314b40da4da584c63bc26cfc5f70111366e1368ec8918323048604d979c720a847504d95853a3c826c9c29f05423c4a69ec3851a7936460a686af1b0f361c0434d8dab260a8414a8ef89b1755c414f958e9b0f0e2c48244ad895212b424646558caa12326bfc5b10d6135f603489e69af70fb414183189af308c451d4d7587ee179266bccc706751fb609a94072759107611082170fda10740c64ccf99ae333a6b7c09b282d280e5018041031d35ae18580e699d30fb46744d6981360a3a6b3c469096126c64d88dfc9ac31c6438a8d629abb165c69f49b1936249826adc2b122d535662da806318311b4e3cb86d29aab1e643c88c649aa32b5c5878b0d033a2b8a6a5c3ed07e2123224bc5ef293e125c4f0874f0ded2d7630292d290e321c4288850b16b9351e3c4877f0ded236eb2591608ec7046c01544f78ec6236a1c1c9e10de507861c184f703c135163a98d418b3634fe22d86169a7b021c69bc0ed11e91c6e38d94569a6b0104a0e853c9a67166ca1386169a5b1e842db4d2b8c2a184c6634d278aee15a430b4c978032325a692c1030fcd348679e86c31e81347e3d082fc9a3b029459946b58f421ad2646cc8d018d346e007941d00c534660a193dd07ee2702687c78306fa0cfa685c05314bd341e66380889a031e0c1be833a994f329c7c14cfd82da097a67cc08902da331c12f43318662022267bd10b0afa48e2353c1fd0d4d17ae2f587150afd33ce97786ab0afd33b620385c099d30fc42474ce589ae1be2651c28f0ad6328a0adc15b1cb6057c7644cdba75243ba66bd1df1c62057c7214cd18a52112a667d1df1c71332e78d86c11e3d331e35686a90afd0dfe00a828706fe26540434a81a9062a02660c9fd197b27d42824cbb89961ac265ac28f0ae60b6a658c0150c46188450589d48beb17d40444ca785ce4122651c5730d61327e04392ef029d326e36d86e50111325e010814e94d729ac51492e91515324e50d8a5b27b6297a646cacb17c6014c5f84c8981120e5414186b0990b0a0c8844c838e8a1d3c0444c7998f2320c86686c5217d320e36186c92185320611b81f298fb278437a417d82ea05f40434c79a0f241d4360907098ef28f45398a8b124e2a4a635c091016d315676e8f251e5e3c2c9b2921b21d10eee2de83ba95a32b447954afb95f6185a0adc16302b63e92628ce932a9e41c2626c283066a116c2bf49cb8d5e05341fb89ca988f1e743ad4c1984be279c4cd8086982f087410b81f6980b1e0c3bd86f497b7132c99a4bcf829e021a5a8d07905f63de25a2c0e911e92bee4f0810c95eb06140bb83f695cb061456ec177010d2b463618f2e958b03a40154a63933e1d62501c015016e26f64ca918893631d1415849a193fa13fa4ccc0350f9e1ee49b8497f8b1e164c7d6494f829612c2495c03728cd248643b84c2923f282c0284099813a0264162490ba2b210d2484c2fb218523d614182d691db17d421a48e989fa2412473d05702191f364fe85048b1717741f0858b0c72465c3e648d38c6611c2464d1670c66526a461c29f11830a7479f489b93ea10c4050487586d61e8437b4815886214020d5c1af035600aa3f8c6f70d3e0b5a3f6c21725951fae0a080868247044c091893481a70b1c1d980d28f931194a8e47b588ca14749ea47ab86f2459a3d2c9350565018e031805f010d1e3e07a865928b11e2e02c805703051cae2ca872a8f0f0bac9b2478183ae021a239c04308e51dc638883b70eb91d0e26b84908db3026c04346b58d4a5342342c705074658f233ec239034e0ed40f94651810e279c23946118b2e234cae545b98b361d4c1b995cb2a1a03944c645b78d46134437d45ad8822106425a4583876e2f2a032c0bf046a1f0c45b931b1c19003600680648a830034982453d801a1a1229dc00d0b6d14c60068bce8947003436c449d801a57fa239c00d27e5118e006964488b70034b294459801a5972228c00d0e85113e0068d0e889b0034308443f801a50f2219c00d2c71108e0068a02823b003408e43f7801a54a21f8c00d0ca10fb600695fa87c70034adf42fd801a4d6a162c00d22a50ac600690e4850700349764269801a4e0a113c00d137908960069394844700344d8421f801a4c1a10cc00d14c5082e0069264830f00341584183801a23d20b6c00d0b71054e00688ec821f00348d5410d801a2682072c00d2275032e006913081830034897408b801a0392044c00d0f1d021e006822680eb003432893ec80a3278437b404f801a075c9f9404d801a17cc4bf402f801a08f439e87470c2616e42bf400d80a200bc044841b010e01346fd800d1212022a006c187041600342228cda809b00bc02880890836021c63c804d00d609a40c3820b0a7a14ec22b847908f652e470b8d0b1ac200f496680750c7620d441f883b2ac6202c3e888c50d86013c9b287a5273204d41158c430f5605b2045c0f925fd01d60268187041611e4a5c8e17102a3582028c10d0ee201d40288495030e082c04587f1001a))) (q (ReplayFast.packedGroup 6 0x4edc00a9175123e01344e2807314c145d600a8e6f0ba2174c302891f009a27140398a6493531b5c69f89a9123e01344e2807314b526b63a182430cfe2fc43d08bf50c0a4e143d085d30dae34fc75088db80e6297a128c5d304a2524c8b088db229245d427886211ac203923a1c2430df2170c2e987a10dee1a8c9488743159224bc4f089ad12f22a6450d80a5277f23e456153bd903a206c44b88b723a218b428485fd2bc126b656786e3143648f46cc8a990a1647dc56347438df21e8437b86a3252215e42e885d30b861d0c25e89a9123e26b45f38979165a4a9403980a51c72111422395e0935b12f430292a500e6366491e8ea10a12142c59685ed255a2f7a3a1c6a3135a27843a190578c26415a3a1d29117ea181495280731d42527c73a829105263a4c71c844901ce1d0a9dbd10b28e6576a9c2d64723b64e1473653b38a1e2a129cad64723b639b43d09385a476495a338c671137204329c1c7a11229230622288c0a6eb028c4605373a292442c25784b10b7a51ca9b7d36f21314dc69b882a1052a0a7c1318a051f5e24dc7e353718bfa4d2c4e282a1126e38e29b7c2a1052a0a7c78d9011126e41c29b2c6050c594d764b88abb06a22aaa9adce9d0e5a3a829acc7a105fa4cd699a834f06862ab29a5ce93053e3a8299bc0f107254cd6555834916d93b1e1368ec6a66741cc14f909ea66349cc16c532d8f422c0a991cf13054241da56cc97106a22b6260dce93053a38e2417d5a52b390eb64cc882f07592b9e5738c25097a306a98fcd61071d4c6e173904ca62f3f9c13290d4a62b0a747a453099e7a0a848765307aab2432a982cf35054243728e7c573239d43668a190d8a607450c86a5237986201d2461d2370eb9230646082a11185079e3ca8e0a83b7010c0f381db0a8137c66f88558a60313448734d2f9a5e173440088d50da54bfe58f8199171d3bee37983f11ac5337e77d8cdea5f715ac8fe89f6a5f3165c2e88afa9f2f09947f64f3385ee0b8c82d4edf9f2e3ccc0e38ede9f2f07240e18f96a5ef47d412652ef8e8e1cf468349b1931a165c4d8874f0c2d4bb63a082b0a5c70bd45ad52dd83d2077404352d98d0e2802923c561248d2afe55f80c6a59f0d541a48b8a98230d246084ced99da267a6e6c7831b994b2e35286f2957f0d5455f52c99f020b9c82352c78d121d044e6874b19e54af62cd845b0e7a185a953c4bd17394a9652f8a1b097a296a948cbf1159612f45f152878e7e1c3c476844aa50b18cc8b3527f8886124293ad52f24e703c40768086a4e317348d0943095b30d0c56c526f8f3a1bd2933c2f1228544c63cf91308beb17c42fa52658a3a4d72929d16b0f3e1cf4158416b82d608cc929525785fa33f249dc93b13720e0a925c0eb114120960748824a47f17dc2f98c9a957f0d2c55f52358f4238d2916c6a508b545f6372917ca3eb00fc8fa521b8f3a31f2909c79d0eb9482e8a190850d8242227d1cf3b03863e8a903c317240b53c42ac51f5806e00ec76f51ed8f061dec3794999838626626b3cd67284105862b68160a3bf11ac4d046558caa043a854d14321510e0e3ce8382a3b348dc18a51cf8aca185a8e3c63b2309434e8a190d298ef28f463b83a314e547062388486a36f47140b651b382da15fa8d7d439176132e665c80c6a35746ac17a82e31ee546ae82982e71f1d445e45c9117281945f636d845b1415452e5bb8b73097a2aaa89ecb1316fa0e8c5b7478b80321e2a017c615005d229625e914a86d30da4452411d846e0472167c58f059d1c564f295e4894300e425042cd8e2a0b327a0c657227935563cb8d54929b08bc8be47c98e2e1f2207ec64f01f920560d888148ee31e7c3b8481f86c2207a389c6571e81051e0a3894c88df1c4c237480f8066203a8d0c797276d465e3cb9290a3130f8493743e38bd20f8a8bad16104b253ea8b2c2f505ee3e12501c0112409270e00a80932266270c5015155a91e526a8a9c317229f5014246514d812e026c1624d258456349289fc19926b1335e66b823d066d141e283847b0f99276ea8489da859b0b341c74881804206bc440411382260632638cc711f160b9c82744b3829612ca112c489044a0fe232ac655092113563ca9332823f047c0a184d5082a0642679ccf30111249e1d18926870727841c1873d011144f61be82d49217242c2bf513b8a222ed2898c70f011144be3c2875ea2274e6c0b4510d8996439a877d1431d49439613682611cc9401e80390c184de09b47575007a0ea09c47494fe1a00e09bc1308fe0a137394c1318f52a0671faca279224a05f469c74a501fa2aa425a304c609049939a613682611cd10c7e5bb831f16e5401e7e3826520e93f2600a81f903f6010c4f34fb793ea14027d9cead04e243127d2ce3b052639da7b5c29d05223c02778c29d1e7a099477844b789fa123a14bd5712b0255ac14b84b69e830e2407882da9e7f3c4c14990069e53407c1498f289e5b06c40d7871c9dff561c14e82911dfd3c1613295a89d030c649c282da9cf73a74138909c979f082c5e74e319e120a4c7ff4e2fa02a0a4c78f4989931240426b3c1471acd33b63558cec9c4f40bc1498f3a9c2f3f2413290849c2b09847fd4e07a0120a4c78a4e059f6609948144dfb853e0a548104df9852a0a7c7d84de19bc23a026fad007052a41da6f8c08b044a) (q (ReplayFast.packedGroup 6 0x233e371881b15722adc00e8abb284217343cd853326ba524c55683cb0d2e40bc467871f11b639bc2c6919b156220e430f9179224a176c30748cf95562aec9ae9249157a198c569481b803a1b8c9ae881b119e46bc80f48cf90360074371935d203e206c00e86e326ba5084736937308ca233c26080c7174e08cc22b8a5100e6241c5da89791646040c2868e5108f63a72483c50b27962124447820910fa49ea467cbad0b9a2d1474f481b803a1b8c9ae88cf235e206a467c01d0dc64d7440d86e3003a233c06384c116ed233e46784c1003a1b8ca10886702c226349ae8a5100e6103c1248d6721ce0b5c742888505c63a8c74992c72491233e371801d175a29343a1c07304620fa45ca46e3803a090c06387431596173456488cf157e1b8c4838cb91d8d241e8738ac307ea449c50d46e3818e2b2c3cb8ac9120e39a490785970b32366c371879f12f2255c54c8ac7045e14340cd893d1122465491580f9125f14a42484907957e19c44c148cf803a090c06387431596173456488cf212e39b44c1937308ca2b1c7368a1b046a0a9415690151c5e0a4414a900725a6428c1e783d11a362b3c3a28c830d5e33f2467c01d1036007412187431592260c0638acb0b9a286c46788db0a5224bc2488689241e241a497ca1b119e236c0638acb0b9a14a4483937308d211f43b09641054a3632483ce6f05424efa46dc9b124c2485c10a91f8919f031c56585cd1bfa1b8c5678e6f1b324dcc2858465158d1d0e00e8243018e25c43a18bf109820fac400901e8e87007412180c70b9a25c43a190971d3e130446d4743803a25c43a1881b87d62006907956c8e87007412180c70982031c52f807304620fa45eb4671881e439a030d49f083e479c91c80610565043629495e0809b2324243401da72a0074026810d1cd20ab415287a10e861b5c33880e48e870074026810d1cd21d0cafe82ad0f420a9411e85d30af21bdc4f0880112f2126430992b89003170c400881b1592286c56586e32aa64f1a40dc34313522b52400c34f069229545de8bbf17864f1c94693648e870074026810d1cd21a943d086f704ae0ab415292570ce34af42bbcd9b04da241a086c5d10ba655b408695fd28e6017c152901105220a4c8388f1b032f4b7424c410d847a1a949c182ad0dc204340728d3f26dd01360269335009a17442e9801d1d3655b411e910b2bfa4edc01882ad054a422c024801b20220f7c2bb86d70dc20394a9783ed13fa282c82184710bea424484680e3032d15de3d088f5119e09465558073148501362e885d3003a1a94a84804d0f421bdc12886710ba6196c2bb8aab157a286411a92a7177603922bbc34f16f2290c3cd80731c162dc2128cb77069e2ada026c6a52a121744ab693830dc20ab415280e520224af450590990bea423445c8807107a52c4840401d803a39b44978d81003b1d0c0269335009a200432d85d30e860074128914b0ce619fc1a79279156d01363a185d1103620044c58577276e00542e88a0b009a27dc110840f13b115de36b865b0f4217442e9914b0ce619fc4e98d3f0aee17d40269279097a24cc5d08a4900e639d47508e97222e142c9708e95094226da4c5c8010e86262c36b87a10ba2174c33f8a0b009a34fc2eb85f51565206e40086d70cb61e842e885d30e860074128914b0ce619fc505804d0bae17d472d881b24f32af450c823524f24a9e55c85d10ba61bfc6b089fd155e2ad41ce850b268a4f2a40dc5d30f4234fc25e881b1491396e3d085f50bae174c69f8ab3956e293440dc0731cea3a8474b808d05023a54403883d296120063d087430af2351c37b935905fa1a8c8a588011cb645d455c8aad1566286413182350f364f1440e881b0f8a22dc9548ab0a2eb12f40398a489cb72adc5a2c0731499200675182e905f63a145a28e5084eb2e6c5c38ab70b86093c9e2881b149a2004039827495a7560c7514933a54e2eaa3a1c743272924be885841e8e8724bc33f82430e861e842e985d1125e1b5c72d8ad315962b2449985c31a7e2b3c3718e6f2bfa51cc9db805f254a48f46cc8a990a12247c99692dd0bea112a569c34915a62efc9db867f1a7e2f0c3028e6e9cb7090c49785d3003a09449488e5b0ce619fc56786e322ea49e64dc80e4a2eb2b2400e85d10ba61bfc6b089fd15822b1c1d0850b24f24a9272dc92f0cfe1d0c0af8163048624bc1289291003a1b5c2e987a11a7e45d472d538584c2393272dc251003a17442e987a101ca27f448f804d1366028c9528e5b097a26dc5ef850b17cd396e4d98bf517d21e4c3028d4d1cb637840f58b30a2eb1e145ddc95d0c9e26e24d6c22113ed24be3d087430af2351c37b82fd0d3e1a8c4998d63135a2b4c82b92911592170c56786e3254a48f46cc8a990a12142c996892f158d2b4e1a48bbd097a2eea4d6c7a105fa24cc34f8d6306860d3c56a8ad7135225e454d83a5143a4a7c28486132bc126a61a187a105fa0d3c56b85c315b60e9c3028a1d046a48f46cc92d315361424569932d125f10bc0ea47438e8619fc3d09385048626a437187a10e86174c36b85d11a7e39bc4978251276d24be37187a10dae34fc567892f159219cc48f804d202e36341489077079e4a9468d89b9046a495c96989fd158d26a63a1867f0f424e144d684bd0f421d0c12185d30dae174469f89a904a2) (ReplayFast.packedGroup 6 0x121a2bec4c10aeb111c123c9111316381c2c8883b118a4fa471840a7803a029c12385750afa1d5c5838b090b9a0d2c56a80d315c2302c6a6826d1d9d302e1e08d9a8eaf0d540b1834918c6302c0698c230eae319c302826f1d9d01c673a9015201240647ff8071272115f62ba8247003a25042be8d4d053e0f04803457d848e15d44a08e6d0afa300e14a8ab3854a47722bec01d15661a2c2be4ab3848e15d400e812f025a250473682a5156636322becbbf0aeb091c053801d0aea39b4601873b160e2c241a586c50b9a2b5466080d315c23a7458595cd0742401c2be825723cd3a763a98d9b92f2401c1cf8aa28e77058c0af873a9807300c5838b0906961b142e68ad501a633045708311200e0e7c0968aa2998309b47684c039cda0d541a48c0b01a6308c3ab95cd18ce0e84803830522c248ec8f34757878225e4ad590068aeb15d458380a7161217341238e6d1806401c3ab8acd088e38ba601c291054a405233cc07304620fa22bac247003a1d5c2cd85750cf224f6a4f91dd0526111c66746799cda19e401745758eae166c1238e6d0aea0186ae6950d08fa4dcc0304757848e00743ab893d17770f0418d47578eae091c49ece6d2b9a48ec152844723ce262c71789110926248641d86c112411d5e00e8247025e046c00a8e6d083e48ec2df910b055a1d5c1e095310c2a15fa3abc0151cda158c3ab83150f3e31323abc5ed0ae6158c3ab8c83090e33043578470848f2eec05382470b32483c737893d1a9a300c1aa8c630c0a319a601cbbb014e091c2cc920f1cde24f46a685d50b6616c44c68c029a9b2c1c3028b0a980700746018cb9053e0ecc6284c03862211f49a584af241a01cca0d493d848e15d6345801c848f2eec0538247160e2c246018b0b0c0a15d4362826d1da515d65dd8247160e300c58586051cde029c0b0801d127a20d441d912110ee131424988cf160e2c2c30280f9025e04b455183ab20ee0ecc57082a50aea363480b850f281a423c04a80b69a970f045084ad3a3e2112a123cc031776029c00e8ad30636352c1aa81630692318c6338605048d352e00e8ad3063604b40978c031776352c5598d929a9739bc83b82a50522405a569cc031776029c00e8ad306aa058c1a48c6318ce1814123815a95a7300c5dd80a7131a00746a5812f025a0c1456991611a9a510c6cd8ab31cb70a845024ab3888a484421d89c5156601cc3028a8e9b374dccafe847b0032126421a844a9a9b39bcafe82a5003202dc6c64ad3a8f2332c3028ad31d41352e0ad8cb9052a074c8ee4ccb98ce12fc6274cb982b60a8414a8ccf188a4772601cbbb177f28441e0801c977700740538dfd0d1617f45dd8b0716121e5c5138aed017e187c92e8a0115452eee0538dfd10ce05844e792610b6211442da89b1088e278c5a283550ee2308c1cf897916c52d1622389b11bfa306c46d8ad380e62a024f1d0e51836274e1318fc6814f00740538a369283428c1388ea08e7709bc72c415b82b64eba2bac7930c0a1cec086c22d144d029e00e810d014e2c2c58392d915461e4c51380a5045a463c576410d803a15d43c18681021a029c4a0801d135315d434f86131ac5091e7698ebd048a091c4e941cf9d4201c412389a8814f00743438d470af2029c33781cf0692347c60441cf98ca1a1c6a389e3039e1e8437b8d4b10631a8c46741cfa5b22d841d5822b0d0e351c2bc80f9025e20c4284851d18ae066c0e787e10fae1e8437b82fd0d46300c46e8a8a90632d84559843b10612ace225913313922a2a4f1d2d916c2111c418c831151519be4f1801c814f00744f180a68cd319bc2a9866893c715d434f9057002a358a4e9c2dd240246344f1863910763a3c76288c5060a11ec337937f1d6126a685382dd210e24f4900883b0c7618e44629049212619bc182847b20ee1cc499940a7803a1a1c91a80a69317381cad08910927b3a8485395b9210d029e00e86871a8e15e40538605127a0d2468f8c0c927b007405386050d0e351c49e848d119e1e841f8493d803a4b645b280f9189e04dc5478073014a033496888dc814f4b643438d470af2029c0b18349127a347c59d493d86921a1c35982dd127a056c75e8ed30b22466c4f1883b1d1e2314182866f07563ac249ec3490b860dcc31688bb0f8a49a453487a12459029e96c8687014e24f47508073147524f62e191cf119e03e45a981370c5a22d43eb88dd1475029e34386b305ba029c75090a7210e0574abb95b90b223e0c31d883b20922314182866f075641da053c5d10ba61a1c2bc85c30d66349c8e78373293e17b446780f9014e313c09b862d116a1f5c46e8a8e919f15644128316814f170c16e811b045618b445d88b10fca1f144119269088603e41d5848708e2141c31981950396028c0538e071222480431d920314e1206e9d8912318d9200630287931a991d8e09787628dc729442608a1881cf332c791401d803a1b8c9ae881b15762ae42e680e707d6200484b40e78dc6206c55c801d157617345558ab726ba50840738e6d26e6115c2328ab5119e2af455c8979152e58bc286876f2959233e331850b214a11e484e40e7803a2634371942110362aac9ae88cf241e4dcc2cb859908ca2ad449e8abd26e6119429484910ec2039c225840f086a439c00c88f0927b2aec55b86630a164b84850852b152d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13f62cc85d50b6616c49078161131a170c1838e6f067224f41e083b3077e0f44302965b05621c749c68a81014a1d5a1ebc15b00c200741eb84fd1cde205c18d89a904cf37e41338de4902f0f5c27e866f02c200741d983bf12b22acca498817240d2ace18b91e305b5256627e866f131a00741eb83b3188a0c144ac8339066e1e248de4959814e01841eb84fd003a0efc33783cf0782056c737893d0c0a596c3cd811b008a03e41df83c1072e24d424c941d089e510c1468c6109822c1249ec93d09820d24607493d961a0d2c56b44fd80c2056c22883d7803a029c030815b0cde25642da82a5055a13f418d8315008a03a446f83d72bce08e40eb90fb0432097a1ebc01d0cde483c053806102b6256443384fd062a0c6c02280e911be0ab415280a30b862acc635833501a608641eb80891422470c993893c89fb007415683bf003a483c5748317054a05841e083b307a20f3c559833505920aac10c80890ab2470c27e937295d307ac00e83050146170c559916112792b561528cde92b30a946d6466f803a1a1c00e866f12b2351c56a8a912bde484418d4ad5803a25646a385790f4257bc17e8ab28cdf25640ad801d0d0e19ba559c4992bf919be2bc8d470cde0c5c3d095ef07660bf4480843f011e451a485cd470af257bc24c86709203242c3d082828cdf01140f59133060a15e46a38ab3120207ac08d80450cdd2ace3d083cf1a36495a496c92d098d2a463d0966707b125660308a9102b62562418c7a10dee1a7c4184a9182b636b40304959854a1146737826104da0a84719415b888e165c00e815b12b205846fe9261241e541434585b108a20c6c18a80e90ee247e4a9b82da92b300742cb815b13c6174400a8d4715f615e400e831b062a03a42f787a107b248b44ac843e928309b4467c965053a3e920adc01d02b626c44f1927e82b7007403089b10b2e125c4f183050d660b74038c26d00e20a4c73c8e83238e39ca038ce3d1c96471c71b406182b601840388941200d091e2c3858d214501c6223806102b6091c73640619522233c2cc815b00e2018400e8313269615d4559898d241e175473785b11316024c1478387070a10cc3cf83d7088a15d499981f7274610ec3194ab3919e1a1c00e4a91919e00744f1868b1bf9278e2cc86d70dc21a0469f48cf82b601c418d801c82b7056c00e88cf1cda33dc20f48cf80e227240ad8e6d054a01c493f8d8c8b7316642ea415b8b72233c0ad8e6f13c61664a8285d50b620f449b8808893c7056c467816100e2007418b83b3091a454c07a94930ab1056e03888cf241e16640ad89c9888a1242467c071003a1a1c18b85791a8e1e841d9848d05fa5012338c7a124ad056e0ad85b98b2e26c424b84470b71125e11f84968b7326c4359807100c2007487c80150b72351c48892f90ae6381c874883b10ee131c24988ce839f4c049db407180e219c480381cf12830a7c4a041cf8ce201c473682a5088e073a338c0711cda00742bec30503a748ec20f88f10b7e45848f34071803a01c40e9857d0aea19c44d4c045025a44ca338c07103a615f49a58dc10ce21664907898b84c637e2338c01d025a00742be831501d201c40e980a70aea011405181610b86126449a893d0ce20acca498785134519c62da867104bd15f62be81eb008a44cc00e857d03d6029c03880a3060a0c440e985c300c20f0424c893d22c2510cafe93a31cde111414a9012927b51e4540875791f22ba22bec07102b6074e2cb89b1241e111c4f1829d140901c600e807103a61a1c18a80e91a8e15e42ba80452bde24f22bacd931b2a4c8a0e9c1d30372074c0f5804500e200741888305023615e43ab41d380e2056e6c682a51cb639ba038c0710b2e17f42e18061014e00740ad949f2b96543407284470d660b7460d89111c0e3cfcaf795b910762314334873107562a946cc8a1682b700544d440718b2e1acc00e82dd06220c14038949f0ae901c61888d47002a184c97c406182b639b4030807118062502038c06102b639b42238ccf05262aca030c15b00c22504038829f200d01c60ad80611282007473682dd06220c14152829500e1018600e815b1cda074c2cd868b00c1074e223815b1cda074c123c2a5039d074e00e80a702b639b426082dd060a0a9412341cf9c5e09c460d415b803a15f40e7815b053e31440e9898d076632e20e9c01d0afa073c0e9490b8f420f3c17e84fba4e60b6a0e9c15b0542333c14a91dd053e314449b86871a8e074c68f9152839f13ec2be801d039e1664188847d0baa4d2c2d885b300e612bc54041cf814e13ec00e857d0982073c4c5890b269601cc548490b898226340e7890b07662b5462289c895ab13040e78a91952a1814548498b8afa2efa27dc01d0d0e13ea485c90b1b1913ee2be80a7003a351c2bc84c1025e04b408d81cf09f60c546c9893d9a3e1e841418499134513ee26081cf023604b40978579060a13ec3abc95d0ead13ee096812f09f61114485c2a51cb513ee11f85d10ba6121c899844b0d7210bc27d843112151d5e6a385791b1a19be00a843b18d612642fd87a1079e24d464f8d628afb00742cb8b450afa24f43408bba8afb165c33795cb2a1a039400e82dd014e527c2be830501d25434ae591cf1a4e04bc3ab8d1f05b51d5ea478393043606bc01587570812576a3abc4710886) (ReplayFast.packedGroup 6 0xba48274ae997ea2cc41d18bca95b31e0c3c48cf2957f3f7477090d2956717348684aad96662fe41d18bcc93ab275447a83e6953f0bb4137826d22863aea0f3c07303cd2a461d994a293c717dc1c38c73087d272e23f801c93871b143648f4a936308d472f46d9933e1d6a04bc0970db1025604a80c706962db24d4c0b5016626524c5c3f726212626074842292b3450c79c4941a20a54d48808d7c927b11fc0fd493383ee11140f94919a92a429c398909e827f0e1c09f490b9bca3782480cab715762a5c21e8ab491cf1a5c3ff48df9b3e311246dd599214522063c185c0801b04640eb800d0055219e11a822f142d1b8e8f08aa7162228ac3718b0890630e7c615482b87560e845a1481795b22afa3d7c50f18b11ceeaae90868e3b370414f8df48dc74ddc578467195fa2c2c25d8b108cdf42141388e948afb19dc344857e8aef163c3d7824c892f3a8c17d8e5088a34104174908884eb0c54a15831a844f006c165413f8bee1c7208dd27305ad029e05288f8813f049c090811b138101960328e3880bf103c034401d803a08ec88e8191027e017c16495fd014d017e00e823b032204fc02f87a1013e591c8ed92571cd9073e1308e66813f007411d8191027e4474afe805f002a063c11d81910f4217442e9813f0442247c4e0862100cf0a2c159405f803a08ec0c8813f223a017c033406584e23c7a02fc01d031e464402f81270476447418f8095032204fcafe80151382019409e816105ae43f40e78e6f024240bc1138a0523aa20d488f8bf7013e099e7d782631ce9027e143809f19a20f1a113c01d031e4644093823b00ca0c7c88e8191027a058416b90fd07a2073c09f8015138257f40908221044e0acc3c284450eb2046a04ac35106862e2a02fc05f003a08ec88e8191027e019e4788e6c80bf0074033805f0476073c8c8911d02c2064409f95fd031e005409e82211382019404a879f12ae11c40eac529090d02567378451088a025411384870566099c238878503a9019e02f801d0476073c0c8813f223a57f40b0806500cd073e4c685970c2e26c48fc406784760644110919100ce1e7c2948957246e121a033ce6f002a08ec0c8813f031e270409281210442447403382b3138a1e144c5811b91020f1a033c9c3050e0f1c2ba4065a49245bc3cf92ed23f1017eaca801d80ce019400e8a3700be46bc032866f0236107c1fa81cf0b9a0d5455b91271561046e02f801d00ca19bc8d782dd083e0fd408d85cd039f2aec5cb80730462458a08dd143210901c6960894c80cf0b24032c11b003a01c403289e31a8e15e43d082fd2bde017c00a92f90bfa170c16e861300ce15dc1a48b89170e24645c0411b80ca007493085b11362165ca82898d239237f43cf91f90562085410b92bd0e220cf4159828f00424762038c05f00ca007400a81cf13c61e8437b86a31a8e4be42bc82fd2bde01c42fe85c30c26125c07c812f023624d41598577126615f49cd862d04ea22d4119917526c115de55b8abd152e14442bb41cf9bfa236ca104065803a19c41528065002a073a033d1432101019603386710b8616d4af5840f00be01941aa8bad176229444158b9680cb2adc55c8a19156208d4a63861f00ca2252338c067014d19be3718a4c892f1a1c418406780ce125c2e985d10b86017c00a801d0d0e48d43438d470af21e84af782fd0afa2a5c55b88e70aee144455e457d86922e1c25e8b828aef2adc55c8ab11296286224bc067092e005400e82a5039f1a1c6a38579081e17440e785d30f42495c48f801b0bf615cc21b842f2381125e02f801d205e0f5e16e914280cf017ca108067081e439c0ad406780be508400e82dd081e359c87383d7054a16d4907937328e6166423284b50efa1e0c03383d9062a084c1c9940487af450c817415ba59e2aec1a58aac80e3278c6a3823f0aed0186158857e80bf0f5c00e8a3702b6007424b83d700c2111c1528eff1312278c35982dd00be0c14038405f9a8e15e418b867100be0ecc4804497803a01841eb815b088e165c2be84971cd226222bec9e31a8e005454885778bde4be20adc15b054a018495c801d02b60f5c343890a89fb331c19e43d787ae018416443d790ce058400e83d70b2e26c46fe9261139e483c2d8879f23f20ac410a92bd0e220cf418d831501d210fa1ebc06107ae4ae415280a687af007403083d70aee0a9473443d7931a42644e8829f188a0ecc83842c9a03e09bc76341d39bba0a7c14a901c82b70184053ce692ad9019e1e083d680c313f400e82c90d161a1c2be815b002a01840538e6d0e76074c8038313058e19bc68990e726e6019c23c81fb047202d44e5466fa43a1b2425d866f26e64c3423c93a304da3b2a337ca9f07562bf20e9c15b1cda0074164830703a50f5e1d983bf07ad15f6164801d0612056c0e98e6c85930074164831b02b639b4030815b0afa13f400e82c9062a0b1c80386f9025a48740b182a51bca25042238de08afb1b143648cc089fb056c736910b02b6107a164c15b059239b21ebc3d1079e0f5c165c019036a018a164c01d054a0f041d983d1079e13f418b914f1392007418b82c905960cd4030823d1b5a116c2ac804721ce237c03382ad043200ac796808889fb00740ad857c87af097c8e28cfc82b70074053806102b619bc1eb84fd0b32483c737829f21c9)) (q (ReplayFast.packedGroup 6 0x153460d8aa511fe2cf2406c31b200e39b407c82a5203a20340e4906300c920365e18d551d6e219c2a68893112a1f5c45b880d06aa0afc60d8a3c901b2aa455285cd26c90afe1aa82be8e270b7425c909d0e2620341ac8a9f18aa144472d8ab7193e293262acbaf157a294ca6a8b8c953f2c7c5178a9729aa2c52406c2dd200e2a7c62a471385ba39ac15282ad1fb20d641ea83d304be018c65d80890e260c6423b880c9927143c5d14c55a28619ba5e1cb631d5a28fa0a5c21b0442052a568c2db0f4a26bc8e74aad943229143f68a509283197caa1812d0996250232fc4470cbd250611c844903ee123c0d1908b19d2473a32fc4430996250432f836d063a0d0425c85fd002a106420b8439155a11dc35e8ad10c2a26bc3b8879f0eba262406f8bb7a37e267a568c0f906822b44063901f19264244052822d14123b0467783ab1f6632e4593c2711c752b46121909d15a23eccab88cef19721734a5a8baa95a338dc6778cc0955b123c87c845711920f9c063901f1a1641c472b822d014a31541d5839f1d821dc40398ac0928308e4a85852b002a04ac87d865f06da106420682571281197e22384b90886132c5e18d2f018e17f400a8419081a105c628865f0c2a26bc4c987710f3e02244cf85c1049e0a9412c8817164e2edc1cf8f3e8cbf031c5688457091e401c60f91cf2b9a333c0638e6d054a097c77e831d233620d440582c30cbe255455685cd12363c3232fc0f9037e33840168e831ed6197c73d4f6b92e24e8c7b54ad19a1641c411680a51d820eac5688f129a5f242487e80e9219237f469750c9935e1dc43cf84229a5f242492d890921fa06fc01680f91a5e3f1c4d3865e9a5f0d444b886e29787132c22184b903f6440488292eb047225e4581811901f243248e7877d0efe0b6406f90fd06760acc0638817049e324c6978f3f176e0e845fa8bc329aa2b3a87dc9e703f1435e0528b3096fb2df4589851116ed1af600886bca1930694a9a50c385520222858c12b023200aa630d1e32a1d1ebe3d785110a1a318284ecb23172e2eb45288bb1212f08b4b3a509196622ccc59588672ce90b5616b933705a9422e11c8e4c998f184c4d7879f198d41c65968b3100a62a62726c1f7034606a42384ce9935e39343cf8ce896b33de483981c51e25197e66790070cde01948c681c9107e2d643dd87310cbe406268dc0e92806346c1695065853a3cfa831c26d12c9413e04d87629d034e5c74049e393c60222826c1150f49410e43392d6a03f2aac5bb927116f1219e11988669a5f2dcc5218aab16f21a540398d2ea03b3dac7944c5195562de45bb8c5116e12d4617890c8921324248b28b509ff701e47f7c07700553f9e2e68d989fb30be41368e7a9f8f43fc839490985de0bb41788f9291c32384484494f880e12ba489c0bf122502860d280a0921324247c540eb81d6253a412c82524093ee6a2c856d28b93e960f281d9041533a667484709ee303cc0154f2da496121a77bcf8705f642c2774c487146611c2768c76708e13b1e3e88108801b078c00646298d2a18a2649cc93018d239e4738a169d8b3ba416a4ec385a6195c1c943919ac20e425f1c4bb17c528cea9d849091cf28fc51d88e714653b065678bf91d722f7275fcc65161630f475cc07307d13ade5518a3b16c219e45a54ead846a3a765a6967516cd3a2e3b7928e9a17296c6858a1a964f2c9c54c92e916613a0e21c86329a9b121c8b38af096832d041cd953e8f5f1ebc6334a6b94d6306c6a68e7d845e15326a6ca790c3e3532739c23311fd2ede5db8ac125d22f2a2a2d17f0a8939a61188aa285f3450c75c42e585ca0be4175904e85cb3dc41728f8a9cbf459c2474cc7998e33ca726d1310a3e264a0d7c1af13812416195832d1a2624140434e379c6e393272dc1c90e62256250ac7970b9a28543664e4d85ee392e76882631ff538de17b8e3384e209947384cb9997242e2718c2651c9937d688381fd0911378688594ef24712d665ac8aa89bbb144454a480da1b209c44064bbb9aaa1e543cd8c6896cb2a142878a3a95fb2bf45dd4b5996d62d649ed8b649283250409581fa9b834fac3344dad9b3635f26cfcfd904c63a924d7c77f135d366e9138593049a4fac3364651a4e610fa12ec01503f64414880812b279a09743284c4998920c624c9c77d13253656660957088df11bc1694d93a1d216449204d7d9d12098c7df4d679cce099475d4d4d94d2530c546414b8142052a693c2b124c1347e82682e92161346e32b93809a27021c1c4933099ef266c19f4ced83863d0a667c5950b26162486f4cc78f0a33b2660c2e305ee3a441389068997342d482982ff215920367618e8b1d5a39f44068ec0993f01cc8774ad98efa2b62639d1431fd2098c75c4c598b9a18b2628c2332ce930ae0d48500983717348d04c0f9d7e098c7f74c0b9d6e098c7f34bbfa2120b5c09e818a95fb2efcab8427b95fa09ea601c9cd25dd2efe17b8ff70492092c879919b107e1eec77b865f1f72099481d4bbba2865644879959d1dde24fc39881c90ff220b41d843ad83860eb25c1cb8323562efc5dd4b83a3560bd45c14bbf85ce09947de4bbb84ca3d4a5c1c2e3170309947a74b4196ca0e745a04ae787520e6c5734b45891a07f41f34b05a286435a57ec2f705c64192578caf105ee0b8c8314af1a186) (q (ReplayFast.packedGroup 6 0x20ba0d7c447079a1fb4012927f02fe21ec6fe87ed079a00941e9835f06ca49fc0bf841f239e4424ae685a1088610e4223801512b218cc5198487024a24d423880c1081206ba4acce6b141255c46ca81c916522c4c1d08b36929f494c6fe47ed802a0f3405384d907aa1fb42cd836d1a66184c60147ed86b21a2c2cd95cd239e1fb24a0cbe7097a2fd248dc91b018d24fe29985370a7230ba494c01713c210ca48fcaa327262a9a48dca5f0976296a483c0890b8227f247fd14d1381239e72982711f1d01d6a47838d043a01d2091c2170442048c0c648d384da09bc76548c793c2135ca7c85d1123d220e7e382ed16a120467c682e720a103de4f380f6901b1e4c8c7429789ae0a5a371c6ab129d1b3e1da92ea80cf031403346bf876e516a2abc241158914fe11e8d588a0f08f460c44ab869a1b3a07dc34b01f5102e4fe8506880308b495b42cb87be100215fc2411899013e109804e852f148c441421f897e44da0b5c2eb1021052e1a08cda814f1364012c015088605ac2488025025e28cc0a582a90dc60f5424383f1140244cc15285ef04ee0c041ac82dd08ae03e41a085fd043e1c7c30a899317da1dc4898857f0dfe037c2388a030926331c90b85c302660a5c15f82cb0816029c0e089f90d7e1adc255853f28aa29c453c862d079214e430f93ba8a7f029471d82631dd912ae2998867098214342558a2515d60f240cc80a5017e4db20e0c39f038212ac5388c1318423ae457044ab8982143456f40a7895627e433488c710f2130c2868c5d150e029c61a44ab873e07246138c15184623e453a440b88163adc433853f0982285c5528a9d15362a8430f91a9017e0f2c34b8d8288172a9c5a18b4d16c62d7c51f8b6700e608c41e48539235202fc274936285970b2c7ef839f081612ac5fe8c1318420f2c34b85390c3e5712255c4c1143e3664571440b984e308c6cc8a748597239c1658aa7169a2d8c5b3823112510b2e75b84c11b322a9215fc2dd235e18b4458882318e609d415f82cb271e2e3c5238b7f29aa2aba165cbad2c5e2e9a15fc1c912b2450c6d6427584ea2c8a14bc2bf2b36302c14b81c91b4a390a14bc91b1e75087e00a844302d61244012812f1466052c15486e307aa121c1f88a0122660a9449a830106b20b741e985fd2b9a37f414b82cb0816107c0358a03043e037c0d987af2746130475b822b0956143c6198c5707d22a12255cebf151d102e4a084ab0812413c04342cb999e39acac88ff71406087ca4c84112336037c0d98049106a20fc41d847110821ff4462849305961b04862893f1e850b2e33593e90aae100c82e42979fba3bc416e909d160a434c3988c548297110c0b58a3309220094097893514021b8c1ac83d30296264c4d7877122620acc165922111e1052e22384390dc6110c0b58491004a04bc5008359146617f4ae68dfd0b421e943c48619052e052cad18f051fa9052e248812f002a50840a585ad15f90a5e16e8eff1fba427440690d31cb63152012c44302d628cc24384910dc60f4c1ea836d004a0aa41f88439088e0a5c35e8a6b11a6037a14bd2eb03f2069406f40258dc60db4221816b14660f5400a80250c2a43245db875c804b05ac22186e30922111c519801507a6121c1b688ff114200946fe829715f90096221816b092228cc00a86e307a6121c1b6844711fe228460f83d50bfa47241dd8cef04b2107c22d840b1bc2510c30a8907004a40743d793a30982090c85b4025804a09ec3d793a30982284e5d78ba30a1e2c7a483ceff15e2009247fc12b13de441497590fb22ce284a371c16b003a2ab418d804300f601743c5805924420c5416e8c7b140601ac2218015090e280422b8ad101be034c3b88dfd293e10e43198b27120e23fc371829d12cd23fe18d922105ba1b8c47f87af04de564448d8f42920f056c8d7920b120d2c9ea1183ea95a324d41598789067a1d9c8aa8ad0955b05ac00e8c7b1406110c00a8491090e29a4858804312f22c0c3c5805d239e1df40138ed0953f0aa44f14a6b854e0aa46c880de94d33cb42484907975a2ed45288ba7046a241a4b2c6330e1e4c9406f40259486009462847af8f5e2d8c5b5850b16bd250621c840b08e2006431980de804b46bc5be8b71004a2dda47fc6c90d8a0a747a545eb8bd64e02406cb1f20862c823f6ccbb1a7d1c4e433854c8dc70c6c32fd2211fc109d658f8a2f152e2c8458c88671d7105ae4a0865f097217f400a84430832103420b84470dc618543cf8771135e264c3ae91310e16267c2e0824f054a0964155827506820f4c328831901f205ac80e82bf0e2620343f68a27160e2b8405285cd073e3caa3f6c22b0fda2ffc6048eb914d1203643387990a1a29ac2a680a5183625940398b008e27319c433850d186a59d462e42bf97863adc43387990a9a224c60d87d7147a0afc552416ba13a2a7c389822b0fda05ac5c3850d17091c4e50c8ab11572425c55b416b84561fb45568b8700e61e640b546e3888e10e420b84190886250432f84b90bfa57348e78713101a0d041ac88ff0dc635546348c9f2ae2093c53580a5164e3caa64fcd55075607240e08a09049e0a9453589651d7e01cc2a68c1b161d31a680e8b3d854a39aa371c6e304562cf41d58fb32ae214441528c67a41a47944b24b3d988231a4b3a8c6691ff2f0c6aa8eb710ce) (ReplayFast.packedGroup 6 0x44c43518b1b068654921b4ca2f046a531c4478823112a1f0c1b18b150796224c4368b2513be1a443518b1b080a115c4248b170e0a0da2424c857145e21243818b1d2586108494d8b1890931e6c299884893bf2c9422a8a970f420dac5178235298e223c41188950f860d8c58a85f101121bfc1b48f7f163a4e9c61a865b20790da622a8a970f42528c11d83cb0f3614cc1e3836916361a6c424c89f0917187c58c436388aa2a5c51782350be205041b19233056a122c11d94a30f420e5c17e86ff1a022c5c1e38375060a082498e448b8d4a115454b83632be911564ef8b23145e01cc58c8b1f1642122c5928795046602fc30f8e0b230e212425c84bd0f7a4e9c58d885708ca1a8c22a83f5095d277e5908b1f046613044e7cc67163121be09b87e3898201cc1aa94e48a8f225410692988917122c5918355163e1e644e782330a9a224c4688b210b9a1b4c3b995b48917273c58f85f112a61e7433f89df09ae0bf458a8089026a0d2434886a31636122c40e8327049e151c0878b21003a1e6c03592d48a8f17c43ce89cf05fa2c541a481350cfe2c7c43785090a8e224c3eb87e3273d21be37c83cd2425151e4e78b1f0466151a245c1350466225c43787db080a05a422b80f9091614242a349cf963e17c44a984c1097a2c8c58d879d13be1a8c04445f1963e273c58c8a2f017e08d462e85f1019d273e5918b1918aa2a5c51780bf163e2c843cd861912a631a42848c4d18e6170c2d785d30c6223e445d80a310ba114c21091df139e112a639c4dd196131a662a8a9709ba2c7c5178619294a170c6584c4d98aa2a5c58f8789189a4e9c07d95f498ab2c7c6348b21164618644a984d7145e315458d86230c4232c450585c31a8e510ca5280fb189931a658f8b21098228bc9e3889516321f0c2f893c898cf1e6c949919698ab12f462a462f8976551a2f8c235014602fc31784c10be22a5a317c23518ba461c05f86192a8e223c42b845507ea18bc0398a968c5f01acaa38895116e1e6426c8619083e390459045f18f321e143bf86190f12254c25d8b1b23ae548c36a846507ea11547088857274e22c4922862f0be256ca62ec0bf0c321e243de87c310ae225422a954728620fd425d8a972a462c6a317c61919a217f43178b2098ab08cc9e388950f8601cc628d187163131363c2877f0a1251bc9d34c358e061e54a518a2f072e08d439c92772795309e096836c98370f8c57d43818702430a60cc9e5188d30568a19082981b3ce43978f24815700e40554c0b9dae0a547724c09a9a62ada44dc89b08da00aa603c77f225d25164a28633078d26164c28f84980704ac2444bfda22203325f3c089065a12725f1c5290ee1230e461831897871e647394b858f322e125dfc48108952ede5db8ee11f452ede7c58f27038a42f25c2c79b17612e0e3a787450c2633ca568cad121e12dfe194811a96bf0cac556808696af2514ae687cc827f0a0c09f808896a31ae41c6413d83863cda089c13d02251db63b686cc968735a41594b3ba47e0a3a582d2230da52bf6137826d1d75064e2ca819295d72e341a58bb495bf404c14a909e95a30a5481a4ac59d9a09c48784abf8ec248a48f748d391a639ea557c015133e484a04dc09b24e60e1465a4331855a0cc2556c09b070a51dc998465386be4894959877d0ca640cc1ec42cda2560b32550c2e305ee3a4254dc71113552a1633f8a1094eb2f8c0634a71899e050c0c64a6b9cf2096c75a4a47a67e59cc23e9218942b1474218844a942709847f549ff89fe1d14a2849fd85d2366a32ac6e90ca927863c1877b257925664ca89c1031920c64188948929f303459d850f180d199e2c286668e2f4f548f8828f0e2e13fa166c2cd0afd24ee7618bbe9103337c1528d8a90f737a481c46678d82199a418c2611fe920ae9d38a128e43189439047ed9bba2a32086c22b0219076e0ed925a8e170a54783437f854e0dfa372cf7f065a58b236dc82b10622daa353ca4514a21a5c3538a188db30a5480d46ad8ad609649e6828f23791a9e52687ff14a112ceac7896d053255c2238c75b11021b62234cb1f175e0e8c5c74433804211a42594275a1ce1a9a0e0cf331a3d06be25e8b5681ef005401580f7016d03ee07d8015035e1b7c3778d5d13ca1bbc3748274835f06bc0e080fb0dd61b6c372859b002a116c49d41c181f606bc36d86e51a8106be07d836b01f606bc0e0879d23da09d622183cd0eb9070626b80fa835f110c21c95cd239e06bc07d84d723da07043d095e8838328cc2488ee9255a228460f91e6835f0d9c07dc7ed06820f341e983d501f606bc2cd894f0e7a09d41af8365086605fc20f853b038110ce39e87510b3610cc0e0c677038110ce32d85fd002a48bc29d816d0866111c21c841f0d2237d403b8079197a08941538b8303f6031c238831f142a40745f88b330a1a2faa238c1fb1dfe2afc589427581f606bc39e83d5002a09d41b684710c2615f2238c6ad086509d607d868b035d070600a86130afd06be07d83d5079a1fb400a8025088618544d789930eba44c4385899f245e3ba207dc3d5079a1fb41a085fd2b9a111c6fe91cf088606bc32d859b26be527cae58d3f05ba0d641b2830f060655141c786910d621684244846504ea3bfc80e93a30f5e130450a8eb7181227fc62b8c65038203ea13ac2752286)))) (q (q (ReplayFast.packedGroup 6 0x25e49969545284d246648c907920e61cb483b4943846e250c0c641f3988a35a40f94875846e005464093971ff6474a350c36b02a5107611b801503ee07ec8e98091034601047f74153883a08dc26e965f002a06340c796470df2476c03c89950f421bec0a986a100ce282a20ec015046e137420e86e9031a063c03c89950ba2597ca3985d30ce626e220ec4dd135210742e885d3046e1374b2f928913ae005426e823700ee01e46da88750d3e26e24ebc01500f201dc4f3823715b910761b5841c93530dac0c74943802a26a44a147f1802a26a2111c0150446275a376d1070fe11b7637686dd1ab92c761378e169637135c00e4b198996107a09ec13d1f352c5e1328b1482370a0c08d4b15962a0a8414f8eec962b3f8c14e8ef496270a74171914295f718ec17486c123090e0eb23838295eb09947d74a9789e22422543c25f0ada13ea4dcc57f1372019a534c75524dd27ce64b8096865b1df419688f4918704b400a83d513de060c1958d370552346a08bc3c30a5a1e7c11c812d0d1627cc08b88c2922b1e841b08914945f476cb239256929f2b642574727842e08840c642878042004414387a48d270b841f1c0d90e4d0b0e17382c282ef05dc7e2826304ca3a4420d906882ef05dc83483e308363a421f1c17720d2253c11e82ad0b6a28bc83583e31e220a94802829520b610ec82f88b922b61a4a517c597183649824a7ca2f129e3a42517ca2f1e220a948028a6900822a1c83582952286416a517c2a5200a28bc748905b14d241ac486c90d17ed29a60bb9069251216d4930861112b928be0bb9069139f01ac4a943e382ee0f8c8344177939e0a9480282ab152e29a407b8a2f1e2103de02d823d00821394a508177030a252407b8f71010d2a1e82582ab21fa0bbc5438f76952f41ac07d8a68950f1394a0e82c494d309bc8254a2f806e28ba523d15b17ed28be2c48bf7100e20f48c6905a93bf04dc9b641118222478a4e7c2711d2125ae1f39142929f09b482543e387c641ac4a78807107a4fdc82d494f854a253a1f1c5b524c2165c136904b07c608f41568afa92a7105c00e494f97ee40124a4caf51405201660f8057001e013c0f1820a8f6f020c40287b722f2517c05783a30c8d24166b581eb113705ec0b9898a9113018cafe48838e0a0e8c95844338ece10cc6e24849802a306229fc2ab0a7d01863a4873f07da0182418c21d034615c2394c711292117c66228d6f03e915a6444918c8acb30143ac45639d1e3a1c3978e90813f03ec04f43639fca0ba47de411d9dfe0d8a04fc6150b36165c37c811d088e15a42fe84430872027c00e8563018e29a403b8079047615941ec88830ef632f43d74565818e0e5c1e386330f5e15942f8818b147e2d9c5b58db916c517c62f88a8d152a4d3454345f1845a02945d38bad25a62ed22b2cf1d05e23d1a2b1c59b0b2e1be400e806b0ad250bc0128c7b14060e5c1d983cf092203e49108223032a06d4a218b2728422a042b1891f035e2d8a2b1c22d014a4a021f5c94904de20c204fc01d07d6166c2cb86f90aca15a408e8443013e009463d8a03079e124402181310446121c232848b876606d204fc143003a104403b85ad21ce1df43c1823b031a0f6447f809e87d70fac21c8443088e166c2b48565003a01e403b8491146623fc774893511350fae221859b0b2e1be422385690ac6009424583cf003a31ec50185f10922088c6b786f907d651e42e682611c5d1c5614990148be3165c2cd84430df2009408e844709160f3c00e8a0318f61be42b4856307d651e42488a690b9a488411183b31fa635a44b543eb87d6508c910849089171be4a1083eb04de0d449814455869a253a08ec0fb0b36111c221801d0d9e15a42488239023a006402b805b0416037c0ec82b30efe2c0a08ec043023a01ea094c129008d101610e81a7168504760b8811c8237241408d41578aca15840ab436383f62edc0c5435b83fa4f549a8418b963e17c422a8a9706c61014591835b1626528c1b58a2f031644a433f964d076e1e0c35186f9162a2c5c58d85c306862c849de952483172c84245818a86b71e841b5823b15221a1c093811306b6040621f810083171c545928795145e08d40c5863111761f14628471588aa2a5c2028b2306c60dac00e87a1047617c44a985c30df236048ed868302a601e403b88c700ce2562202c18b145e2c8458f823507d22c620c5c18b1636115454b8715163e10141b58b228e2b0d8c231c06b00390d8e25c8363163d101625d836283172c842028b23145e2c640c583f518da215c458919683171014591818b0d5e2c542318455152e133c03593dd0b762c6430f85390286262c1e586910f2e3804b398b1d08f603ec58f8a4708962c949d384210e064cec451446388aa08ec54b418b88aa2a5c267814300d6118c11d818a88c7115454b84cf267e0fd45178143163231b442b888f08124d9c58e806b12a6270438a8b250476133c99f8409028616ec68c846301f6334238ac715145d101622a8a97099e050c51789d9080a1a8c1fa8b2526ce2c6458e8b2118da215c44787158e522c7a202c6a30be2254c3ce871501110d8e1b18b2086d31734aef436386c62c8c5178235139d0d8e22a8a97145e08d4a63888f104622543e18363162a224c40c85f129460e5c1b491cb076e2c4c58b9349163a) (q (ReplayFast.packedGroup 6 0x1c0499c46e78b321b9c2ea4cc7834e0ed40fb4c818242107243acc81034a21d2651cca3070133060318cfc9977198c8524cb9873644fa65ac605251d170697385c10ebd32c668388f4993f0a846054c9399261514173817699270ba471f4c7783320dd2634c3a5163b040c473496798d2259a509ce17163a284a639c26104de3fe2634c26104de3bca62ed05904ca3efa62dced504ca3b8a58fc2df05de3dca4f1c2ef1f31262617885448dcb311456942fd8dca0bf411d8141298248cc1558b1e85fb1e84a6082ad05f91bbe15580868dcb050411d926a827f08aca6240cb81d20c0419680cb0dde0aa415289e3021e262409f832b1a1d04fe3778301021e2624388830101d20cb464289890dca04fa065c30107a6032c5afc2a716bd032e0b0910880230a3c6b48011004203140654c57814a4f2262ac0971b69314626686a326cd1f6e3ed9112989b0a8c8da4c3781d2011418080ca91cf3e1c39bc8e70e6e3e4461b8295054a3d8a61bc8e7054a1cdc7c8858d007e463441a911f1ec630dc21d88b91f1130de7b187371f222fdc76e496b8b1a50b445c48e79ea6239c1328f8e91cf239c20d8e5291cf01ac473806b0e6e3e444e78c371ec60f4c1ea8295213616d415582ad22d625ac8a1828305ba2dfa61bc06b054a426a61ac295288d1cde39b8f8f04de03ec7bc4737883603ec4a940a9838a0bec3e887bb015201cc084432386461cda02fc41b00bd2ede5db87fa92eb25d47a84c1d853e0a447b346d98db240aa60dc3d30a81306625d8fd0982341540e18f0e981330240e381c51e55302667690c48d731ae42254bb7807220f41f946d9853e1b625d4c5290c412dbe203841e96cb2344260879925d21a5c7159398969331bc30287932371240e1df95428edb1e5c48143238eca1db215dc2bb06451d7e2bf899f08b61d7a523c58d148e0fba5a2d11f17ed236646288d896870ca407e4b27854a21ea4dcc30709e1008e01189b88ca708ec329404f843a013a196c789065918861db8e1e821b08bc08640678c42019a3c0c1e30f01275616e89d484bb551412e4b258e3e31da591c2dd16890036022800c96431cf494349658a4625921c8c01507210b061a782c0963f195c6894b13802a4c7a435c4ef10d64f0a588c12114e11de61e587910d2e1de22a3c547270d2b7e039932b270d2b460358190958b18544cf8cf289170efc2454a8381a249547064a778d06174c672402d805a02dc87c4985852a3d92480c52b182d230e2cd86168bcb031c1a58bbc8a8b15144618faa8a8b09947ae8f9d14ee15147d6858d12023b9c8c68835223e1792480c9011187106c4618e5c92033eac48085451f5a09c472e83cd04ca3d741528f690bbe09947ae84e502a215147d68f93053e3e744c28fa714ee16342088f9f231a450ca22883b05ba0f9c2e6887723d61e3c7d04a77807e3e72461c26304da3d744618f84930b106472e841704e23eaa4bfc6dd1bf915162a280fb1f0915162a2826d1cb9230e461836f06820a941568f6914ee05dc1b889849187230c7d68597055a2b1454148c38bfa106c72e82a5055a2a0c7b485df006225fc14a827f223e1fd412682dd158a055c4614ac58b6a08f42ea8d61021d2a0e1528f69055a29dc1e68f9306320f9c1488b6e94ef0ca4a3f9341003610fc377920e93bf1134087801c8a8b3e7420d8fab0a8a3eb407d890184de3e122a2c901053e3e4c14a8f69054a3d741e685449203106c7d5826f1f0a106c7d58901030a450c1328f5d05ba0aac15683cd07aa249608d83e692030d0420d8fab18f62614480800f00823b9c5898265228605dc7ae82dd1f71240620d8fab00f6016c1328f5c91870f341f345e5854a2fdc7b4454584c23e12237c2df02ed11560fe8ec5258611ba21ec7af08aa4e8a0bec1fb031505be26580450876120400a84770bca00647db961d082e0244047817d0126008426b84190972028c07c80b3088e04c42a28397120a0f041d988c3087a21c456f8ad102de2d846328c6318ae04346aa86c3124905be4338bbb0e2622448ca816f16d22d9c60e86c3267910f64808867298e2eec4488895115e1f0c21e94810c0a4df4b3a8b48887b10f430f93c9152a2a0c53b8a4115121a54936443d986e2d3c21e8c40920324045478b0b187a30946278c5b046202fc1e481a113bd2406302890116ca2b12480c901101a08b473449019696200461948c383162404461822b175e2eb45d18a4d17362e545d58b8f25fe355438180bf026e1a5430f83c924bd1516022843b0bca02cc0108091011e05f409884470996120400a847700323edc04984d70832120c05180f9142215141ac83d3089d151625c83150a8a2b7638e826d121521c643895bc8a8b15145d08bb5157a294cb3f8bb291872eeca40929d175115160c589190a8a4e9c649454595ba2eec4618209033615145254add856a302408682c726262e3a461cbbb11d5179626b93110242078c24085e525ea04b4461877d16060054022836d133624d40c148c388324c4400a90b103ae078c031841711860f5473648c389ae4c442f28b03002a4c4485881d703c6018c090812d0bca01141b688c319ed2b6e28893b28293052419b49d793ae304458849d786aa0d2c56d49a9808601ec3c58043140631ec910848513ae1b3c4d4828e93af2c0c3bf87a49353) (ReplayFast.packedGroup 6 0x14dc22f845d001603542ad8635085a07242078d768393102401985350a660c3c242950f24b206dc38f85171a31000e00180331bfe12149fb883510be038c53f8d6480ab000c0008055039210446eb41c98836015600180011956103c64c40098a6e14cca5493f6800b14dc29984c50a6a14dc439887710be20ec289845c8007000c2048033007e00240028311061e26a490a40098b0e14dc299815129524632002c00308120114402807a800700cc1388ca127ee20d442f80e30012321a000c0050002000c02a8731108220d40e48ca1234a37fa0e4c84700aa000c6838001122e1cc44208835231a161c7078d11039232aa02ac001000a00cc02a83fd1bfe11f468843fd8006581ca0740558006000448b80550ad2383a02ac0030ad20004204859527ee33b441a8151108201542728d30841f213c43040018002000e430884d10861d8a000c4090876083c0008841106a0ff4422884f0a7214d4001855108490ff6a588df28003102421d85390a6a14dc28c83ff07fa001c000854f231a20d489084270836327248bc0050eea36bc380c9171bc61c0420484471c05245e21d8408910f0f048dd48618812111c21d8dbf2c1e36aa3bac47500651a0e14f92e2800b1a0c4308843000a1d8ea0789171b751a0e002960901c633ec019848514fe355a2a9c26b19d50026883892118e9001629c85350a6e154c22f845d000a00222a9c5390a6e2184432884310760ff41ff854f2361144e2a9918c801300242a9943307fd10c62cd87470c2614ec2bf44098862102428985390a662d2c0528a78886314e42998b94881310c429a85330a7230cc0d48409086e221a218c5350a6614e461981a9127e1494b184409ac3e1024019848508fa120c27f85010f06086c9b3893e88131dd421c803308fa120c49f91490a7214d42998bff186627749ea87c9182610c4204894e886300cc2cc8682881314cc29c8775006611f4241893f0a6a30cc9ea8c1308621f244ee914917fe10242038763141615f46164683806614e4299949d0d061a24616cbd71876067461e4921806614d429b8533090a248253fc03318ea441c29a85370a66248623e848327aa45246214887847207d242ac29d05ea2152419c8871065245e28c8916910f221c48bc41b1929221e019826d04c635cc3e58d22906736ec6598dbb04ca348c13794a11ae51cc6a0785191955144e6668513196e00cc29a888719aa1cc41848cbf1bb24fda398c833110e335439884b90a2632dc01985390a6a14dc9fb883510be512c65f8c751bea4f548a48c2c910f144c65b884788fa00ca419c513196e1dd6242803281c71914071943e8e6333640198513090632da289c0330a7214d4666803d0e62338c21c8cd30a26336423a8cd52c12218c432884f107610942a8918c8a271cc46718ccd007a144c66e80f9006614d429b8533097212243268833107621dc44584c50986333c28a815f0d661c7c0e38cc526be0c346644731999a00f401985370a660fcc41a883b10be21dcb048cd508ea33642628033199a00f41f9883510be582466a847519b2144c66e87310e6633240af83cd19891cc629a8533007a1634ad3456999ce4b32289c443086e338c53f8cd2839314dc299815d108e1462019c77519de245c0198d09110e144c13681c88a2733bc48b8775006634241078d1b1c3907260e48591231a20ec445820f0a6a14cc2b485131b0a1cc44828d9c910f33bc48b8775006634240e4888719e6343c490843b081a3402490c20f0392374c2b48dda910f083c0e48d0d0ad234523baccef0eea083c0e48921199a36fc6db8887087636aa3c0c05900ae1e02490cd1319de083c4908e1d007e346e53f8d19887637aa490c921041e072401f8569195e10647094921841e072468c8caf007e248420d8e249a3307242c89611111620ec8cd4d1399de00fc68445698b2215a2687c51923324542684c1c90b221dd41078ce319ba15a62b496109a0f00cc01e8c7e99db14e429b8533098a21cc43b8841107633b2680c20f1c2634246f3803d14fd33ce29b85332b720574a544a7f94fe583a677c775041e0724222843719c63334669960f10a24484432883522a232dcb0a961880ab14e429b80548eeb1dd448bc917082e10646dd8cb384e232523baccb30eea072401c820f19de44e46ed4cef8b224bcc01c83f3106a20ec420888b281e371c21b96111ba532ce3ba8039041e245c20b84191bae389465583f32332146248bc5390a6a14cc6598c328eeb07242c892f30072083c207840d21d21dd441d8e251bde222cb0884371c311dd60e4859125e600e410790e9124220ec7098de71116584421b8e088ed7119449f420f8bfa1dd429c8535041e1dac2998439088630cc61c893f14f22e5492e89171695199e38f866699db46c41ff49218a6e14cc4904ce995b24e32673d199281d248649090e8999f14d42998512922f119461541c9839238b46e18ccf1bee111c673960b2242245a667c1c9087238b2659d443127d07260e48dc31966377cb03851899670724138840f1c51146629c85372c09072665981c9083638a20e4cdc3199e339c2c781c91c4210dc9798df68393333c67381c91b4609bc1e68d88839314d42998733039214644458cdb90764fda667cdc30e0210ec6fb47018a7214d42ee8425224220d49fb42b98572))) (q (ReplayFast.packedGroup 6 0xfb401746118a4636a222dc73d0e8d11261a090e5200e16d422d91c90892007430886dd0dce484a22dd0e504da0d0480386e108b63a949338eb28dc30a9448546d7a3921acc921871f12fe007222dc5b506822182224c26d200e472422488690b2e00541788eb30dae1b8422d88c690d3401c2cb8529293e233c8774413a1ca274c74940e381c6104a432c0991381218e0a093a0835708ec394872724e9037e03b80790355025e153809701be0aa46c340338cfe00ca231c86321324204231803f054a40444e88865087625ac846486590c6118c1529011213242042ca803f1e3650b45fb486388c6420421c82a5088e42348088f1b10d2201c41e931888c7118c74d841b22e1218658d85b8865f106c197895290a3106c00e41e583b20794043484f8286133c96f484da38a0ac2423c79d12ad21160af81089087327c60582931ecd20ce044837d0845201616e892512111fbe17a82f70a891f665dd854c8fab104400e47b1817e1022237c2f108dd14ee158853b083d1dfe0d391568ef3478c89987a48eef1cac2a24775881e12ba3b5c23515051d8e4b9896e8ea31d8c20d89751ef64fdc41a911f0ea23e0c3b58edb17ee0a947b0476b9ef6111c7c1803f0ec6106c4ba843b1efa0a947b0829512d51d8e728876304e23e023b1c9cf1ca11d467bd83830ea23d823aac74f0e8a33f419a82ad19051d1e3a380888ea3165421c84471efa3b6c04285e705260a04a2488068e9708e466343fd87fa386a2e4c63b007e17223a4cf412a4e330224bc551092d1cfe39f8749011103263ea87d9232a1f0c064462b89764f1a191c7930c56234419186cd11ca1dcc9d2462b8f2622d4471862a823f08ec1b5811f1a591cc64f590a48bdf3eec132904687070e0c152841909fb105c7364383855217bc11f809f0c2e10e422189650f3e0e0c3a98730870717bc04f86170f3e007415482a5047e106c8fc857b0706084c10a8c7b140613f4012828f13c247ec65891072b6d1cc65c187008e5308ec0a088ac8b5f1acc39492611bfa16c42d784c519060092394c5fd0b9a0054394874b013e18b445d87c5088e03ec00e806b140631ec20880cd08861cc411c89790a62527c30b821d03524bec4fb910d24420892398c73107d208d41168aa28e971ca42e6853506aa19e403982310bfa18b445a88bb0fae1f1496d80cd041a059422180f9172a03ec248829d20ea2b3438a47319562029454e47298b9a1ca4039835501f6106474f47298bfa12e43948ab70f2e2bb405f861f276249744588aa3088e03ec4bc844316161b3c2658ae12a262bda394cc59251a4f1a390c77f0f12345a38ecbfd2a8d1c0624383f11dd11926724829f1c75161e0bc8c54800729445228003149900c60188e548ad328e42a9cadb15121434547455185de2622205c40b292d153e1548423054e49ca29cc5750e3a14de04993688a6b08d43cc807309820d54ada938725ca1ddc106820726d514ce0638b3109762cb2167d17b059d14666fc8dbc86b70d6c1838755076e54e21adc75306b5061e19a818686b71d5428c844b0c9e0c1ca27874b0e8214cc9ff82d706b60de40108d4f086a128c2b584cb191114ce28c87550832105c225864f060e513c3a5874108ea14cc89a83b705b200846a78be71cd914661db85188a671d2c3a0824102da0cd42fa857c8a33193c183851323c60b62289c3c30a25145e19a85bd04be006c21f45138a5a193c11c879f07b2188418192f505b1139e88893c688631cf43a38431011200544e644318ea21d4c22380150c921cf421881fb1a5619fc090859b0c262b642418d7f01f626a420f417582e605c40ba801c898b1cf43a38d2685731ca446f400180020ae2261c0010ef1117e0008720885b00044da442780024492212c00127c51026000936c87ff00043f74211800208421fec0010f610b2600088be841f000445141c98002227a0aec74b0e82022202ac7111bd900ce6029212801b4284174904480131f2456c40038f322864260823316ca4f5a000c001081e0022000c0010006373c01981c90002000c6e78da700664fdc41a885f2c12083a004c0010012375c138815c8013000c0ae806b00121034164400980660154004848319f61dd46d7800d2c1101560ae800300aa09c470740558066120c02a8d1107fa11d46ff43fdac12038e4328cda80ab00cc241815d0eea1c04071805482bb000c019815d07fa32942418c7f27ee20d442f960908ea32821fec4110006000420c8dce841f120c67f41c988ea372a0aec001192a10446d340e3a4fa4692004cdb300070ff410781c90006103c65540038006038c0ae800887fb083c00180e3007a102427383fd107e05740af87fd1916111c1e68caf0d0632421fec00301c600f429b85332952139a107c4110393000400180e3081200249fb815f107e35dc3fe83cd088e363c3418dda81c700046d380e3082232520b1c23b27b9038e430800302ba14dc299960d10a1000e0018cfb000620ca006c20f10c5001600a800c8007587c3b58001000633fc2088003000233fc002840f1a2100160018c7f1a0e3414002805502c633d202ac0330a6a14dc8d2883510be117c07180d519e203f419485528007000c004805502c6054400085370a664fdc41a883b2242217c43b888b09861acc0e4840f1b95072600085390a6a) (q (ReplayFast.packedGroup 6 0x2e423a3cab9287221bca0884628d5312ec25e86a917610d0e1a88343069e2ec45c486a985fa2ae2193c27304d60c9a270cc9305e213820aec015139a057229fc209279d0e461e682b9847206a4013800503ed09ee26682b8832313640c8818d00ee21920f5cd6113bd078e3d0836b0b7d075e109821b1316482208cc433284100160b781e303ae048429e8119083e02cc0024119816605bc00a804502321b7c0f5840f0ecd07ae13d81190dd214fc0b781eb03da075c096848707222bc421d88c887231ba400a80fb0ba61744424843b0f9a34e4869427b83c6075c0f58015016642c403181190dd207b40b78487025a011436f853f081e1d9c07d88490ba2174c2e181210a7a028c1a0843b0722102c3e688c90d5233dc3a3827b05f24a940398aaa8e8f34e43a38b8f175e2e6c5d194e3170d1d1e3a384bd17311d1e5ce8a4911f22e4a08cc0b3002a075c0f180450e8e266c0438119008a24d23a3c121184d14fe0598045088e078c0eb81210a7a05bc0f580150a7e0e44153808713360db41878a008723060462281eb03ae032c1c8453f921614fc28cc2630a3103ae01080ea8e8b12ec9ce922318310ec639783b0867b3d5417a959c8417082c14a82a11e010906120833c82974ea40a584628e6f0aac031850683d307a40888d3500391cc6b2a8b508e2b0a7caac46e787361b9a0bec0a302f914d62e685348a2f1df428b46d78b1e30d22f4c21b0bd11ab633f884686b70d6c3d645138862144a018c03f0061026e10e809a8b3f08742cf404f808a013a354d381034e195c1c64667ab8e2afa238c01508e1195616e8d4c8c934b2c4ea46398de219522f8c613158907ce2f881f285330a643db450193fe140222fc62708bd17ce69e86508bd731cc6ea40618b3201822f4c1a5106115963ce85648bcf188c35645d7802a17aa2dfca77118d026e109809a8b3f084c556423f847e23fa2c8c8f5066a20ca2a9c73104de3852274c75104de09847ad44e18a8a05dc1708c92872b13ec18c437f9302363206fc01501be01e41bf839488bb26c49ab82091a522242214c0a525360dce94593c885ff037c8e642078e1e147c5f641cd912622443eb919502d2081c0e642cd875608bc2888605196a1dbc95842b98d462832149c64905420a74758409785261e7c1e18431132626bcb348c17012e0aca149c79f07864b9c60381fb182e0ae4159422385de0bb439b4111816626f411b81d70222088a148c0410a6e1e042df4267ab9a527c1664241a44a1aa4670420b9e8a0a4c81b41818be617dc087410b899a38d2006c46f0019039635289da81af0064007888d283a082a061c0c320ca363406b80c30152381c149901301ca24443b4847d0872175c807900d26324574a1d40e59b1a02a470380c301ae0a4c80985950072588c41a883b22422314133871501ca175c2b985ed201a0214a1d842b201e137c23b949708c6124c360961b0a16090c33440e5ac4620ec46282930216118c04f8afb01ca185c7ff82650e8a1d3c12091b31f5d042e149810b04e239d2085c1812442042a133c4170872403404296231076231441a885f08c6099c80784e10c72117424a840f2015099e21c900d22420bfc2eb857308560a4426f863b292e099c7ff42ff8b2e0dcc38f87450e9e19b415894fb1ffd0a4621c900d224216541ee842b113a137c2cf87e9230a0ba47ff949b04cf0c14207827481cb18d433391ce81531d446c680d70186381c13385950526404c962883f01ca244446580a91ffe39d4156805b08321d54155809f07a2573430b82bf25f503963a88293202607144f0859b0ed21d4c2f480e51ffe0364173878c81cb0c1c3d680e5094636046fa42678186099c085871484cf030c149841b04cd042e1498af481af110c6c640c39b1a110c6c68ef901863c7406b84391e2e02342f38491021620d441d88c5224210ac17f856f09be3c64a4d82911e260c143ea827485ff3c54791859107ba3c2431d889d0b3e391478a8f230b224fa4359926101cd042e9fb8f1481af363477c80c308723c7478a8ef91e2e035c3a893f7106a44842b784771e31035e20c8f151e460bec03286d71409030e2cd84391e2e179c04684431e3a278478a8cc30522165401f8f130ea6543417f8463231a20d4890842b085215bc26f84e91e3211f43a880c31e120c1c3d68df501ca3602061c03f0b2a463441f87d1106a0f7417380d90216493406b80c302b210242a942ff89461eb423a8f0905fe3c6239ecdcd29d51bd605a804689c72eac5d884e316f11b9e0cc93468dc356a4148829d1e0505f607c8509038a05f236ec0fb1fc1061619481848c23239c1778b588b7f0054908809303c600ac153808a830b01dc0c282ab15ca037c54345bd91ce0bbca9e44c5a60e0a7c98a446d88da22a20abc157241d089e113823d8af61e7c00a85970c2614a411e85d113ca24a4557423d898a0092113c61500360054309857b0f3e089c4e691f9042e0e0c1594227802a31f4012401b847a1e7c156801b0836016c30986150dba33e43a280fb243615ec012401b844e184c00d4227855a1e7c2df85b50b7a320c22d841f01f61bd4053401b855a0a9411e879f0c2a1b742bf899f050633e400c801b044e0f341e9875d2452184403142278f3e0ab41f886dd12f214a43b8875d079e089c21c946a8dbb) (ReplayFast.packedGroup 6 0x1c455c8bab012e2e743cc84bd046604dc9ec93d100a603e432d813880672ec40898bb300662e441db8a9a8067044c5d98bb100aa00cc5bc4055976201540c58097173a01c455c8bab097a08cc09b8103027e1f5c1a78168827f2ec402a818b073601c455c8103027e1d940898bb317561f84413885b0dce31dc5d28b89056a1c3c4ae413f82262ecc5d880550316025c5ce807115722eac25e8015027e2de40a3850d052e2e920a3c2330a92467465c413f9762044c5d9803387820d9c2948a85047a00ca089cbb100aa062c04b8b9d00e22ae45d584bd04661e544a68511111e22444119195115e044c65c83a30e0a480c342892703a22dec8af863b0cd622ac8c54113812e2e740388ab9097a253444987d7026e2e440898b7901a62e24527834900e64e7a089c097173a01c455c84bd069e248a02ac7a100aa2e44080899c80ab57bc5bc807115722eac02a834f00e22ae404b8b9d097a135c231405580aa2eccaf78b79012e2e741a083611712538c1e6852b05722e9202ac1132bde2de43d08097173a251c297867f12f2110402a8361174a2e449e08b88822757bc5bc87a1012e2e740388ab9175612f41198397265a149c1a08b8902262ecc297867f00aa26bc5c8849d2a4a1d3440e80f90fb5044e1ce8b91020314ac04ac74b000a1b3a038c23b012a2de41b280711762136c17e87a115221c843438113020101c604a8b7923962ecc1b2823b028e04fc5278bab046a025c5ce84bb0c5e223c44a88230f8601c41ec877d031e2e240a0818901a60cec0358b91056a14fc068407196f20efc038818a831f2eac04b8b9d097602545bc836509b20d2c2314095827e2eac5278097173a063c5d88b85097602541af8b8909b206740f1881c833b2eac04b8b9d0976293c0ce88d703c7225caa3419d86824ca415a939d079a0b9204acbab012e2e740c78bb109760b7409f84d90e520254231418f847604fc00a84db05fa0dac393818f031a078c03c92fb051626520a3c397027e2eac04b8b9d29462ec425d814716f20d9426c872908c60d2c5c44147872e08ec09f814723f22ecc1d4839d058e062a0a3cbab072e528c5c28bb1027e293c11a8097173a0d0426c814717660ea4331818b0e8a142420e4147872e136409f8147031614b420e41478736051c5c8413f8242049c0c58b79047604fc1cb83a907362ecc5c891f9028f14a407d8620827f08ec0938b790242062c08a80f9149e2eac11a8097173a005426c813f176614440ce81470d5212ec5c48bb12a661e84a5186ed03c62e4438c80df003906765278235012e2e741a0836b176212eca74413f824e2de45278235012e2e7409f834106d62ec425d819d0cb64f420cec5290ee20f3432a413f812e2e7400a813f176212ec0a3c34308c504fe0f190572251025e04b8baa823f0f344fd4097823e04fc55c81470a5a025a0a3c11f0a52062c0a3813f1572133c08f819d174a0adc8eb8457068e24bc07c835b0c2a1d841cb885b0fba21f4a7983b717210d6e09f8ab9099e050c15b84b5023e0054b1f80150ad6184c3cf8a62868f04fc55c84cf028612d436a811f002a1a240ae834708b60d6c38691ba86b7047c344813f15720054b1f4347a3fe56ca15bc11f002a1df43c187890d5e1a8c35585f1248a2e245d8951725ce1d645bc835b068e18845c882b7079a41120cec13f1572133c00a94eb08ca1aaca358487085e15f20a3c13f1572133c08f80150a12025c0c5850d174a53ac3e494430d5615f204bc4cf0286048411b818d06be23bc04b411f9766051c0c5813f1572067408f8bb0833b04fc55c84cf033a439c208911c833b04fc55c86d504762ecc527823517120f6c53885bb01f2049ca01807716f208fc0ce87e717221c6c5d243db827e2ae45c48bb306ca2de4331819d17221ed49708ba4828f04fc55c8121028e0dac1b2835f17622de45c4819d058f2e4413dc52b0e95051e09f8ab9046e2c4209fca4f027e2ec45d58233286222543e1835515bd04fe0a3841b028e293c039813f09a257bc5bc86b3003a1ba41e680fb081e212413a8bb303822a842b185c91d65051e26886a3027e1e842db86f3028e276443f821b042a11f423c94be828f1a8c26887a10de616dcae08bb3027e0054208840722fa360488583cd0a5624c209fc13f1766062c0a88bab0f2a051c13d8bb1235e243c44987d710322344163835907b50b1e09f8bb31756062c0a3827b1762243c44788231126234440c87d702a246bc3ca82c707b7258c5c442c7858e458213dc6a30d0e1e841b38976828f2eac0c5813f176614440a88b790752040caa08bb10d4613340a3834f04f60d841e688e7183e22844788fdf2ae211ec3ba427b8ea2228400e413f84f62de409f879d0d020d9c085413f97562ec413d8b79031604fc5c49431111e21f4069820717222e940cc87090a1a13bc22b9520827f1a2c4b0834d09821f5c40c813f299603e415a83c1063109ee1a782dd0316054413d839707362e4438889ab07b61abc27143db869e2eac3cf818b04f60e5c1cd8b910e2226ac2658bb1020600545068ba50a1a0f6c09992172a2a14a4922875e84f7293c5d5810305ba09ec5d2828d131e2e143f084cd0d464f4c3eb836112f62e2213dc15104f61194a9084e28e9f47cc0028968858f0ad41639203172101c65bc80710766))))) (q (q (q (ReplayFast.packedGroup 6 0xad46429343027a18640ca94ab0eea2e6c5268b8712262e520b9c10d14862db45558b77026a01cc9c58bfa828b1acc00a8af102e62124207887f02f62b9c0a28b1282f7098c1b1417395423a1c4428eb280230d9c20d80fb002a337c0c08011028b0aa40f54051a94601441b3809d0de228cc08580fb0dbe1e8422585f5028a08e415c95d6828b1e8402886df29460d9c04e86f11466042c07d844b0bea121c00a86bd1df6358c2358d4e82170014a8740518ba61e841ec8213013a005420b810b0af2351c37b8051090e1c04158869f085e102a09ec0e9280623d432b82a907250496a10848508fa441425841158e1e58d2060cb4115d1027620d806080eb04f48574061882e007402fc07506ca1ba42cc95050dd2492402f86e9002a2634030405f8dd2067c92480750b32175491785b12a0a2634907801501f6105c20d814502e6045409280c1043a017c2b8809d0122112a060c125022a05ec0f189350181051695a823b0289067e1b28074828b44c411240758dd216642ea82f907aa051418782dd033e0f3407d841700ea147442688c106de42a422291431f2a0eb479840758dd216642ea82f907aa05142d985b1131a5414907830f06060b740cf83cd04ae03ec1a084170b8601d4b16938d0dca074c85490d3031611a45dd83a280eb0f4c07d884d00ea485c10d838d0d7214f419f8395274615a4039959b053e3b221cad0bd053e43aa19fc82b21a501d62448225054e01d217cc68b028909762c78608833f05141ac841b082e1ba42dc83cd028a26343e5819f061e0c0c12b80fb0682170cb1687310d160cfc222825d274615a43d78871098219e46198b4b0a1e30f212ec2dd1fbe0be4353825d0756285c51d84c1147d097612e8a2c85f33f7c1ca8ecd053e0be21cac07304c63f047ac872b1fd10cfe22584790dc65084186c29304c62c5212eca8f09822a520cfc6e9131a051420b819f061e0b741e680150dd203ec2cc85c30cf61a2c2bf825d150251e403983d50562213428e848909f2112c20d80a3019a1f1445d862d00621b9448590ef05f2450c39994151d69097600a85990cf615fc2d985b10d16105c9c683d51099067e0cf856b22d5067e1e983d5028a0d6420b830f002a095c37480fb0b32170c33d868b0afe356c2d9884d033e14749328ce915021224a3c891f045a13e422580a304ba021c05c80cf0f8a22ec3ab8aed072a2c2212ec499029d05163749249079a005412b86e901f6105c2cc85290cee1e7c60392e7237618843af91312a7216cc2da836d067e439c10a8221028a089435e950f1641095e12b830d0dd214b49244257879a1ba42cc85d504720c3437485b506da095c97a84f1279a09740029668861b0c3c374859908361bd418684450baa17a4a59430d861a0c3ca8543fb983a239a1f1c8b7072b187c1ca43db8c3e460c95543b9979a2f2c52b862b178d0e8e11781c70a222ed455e942917410e563cb863086770d641ca432f865e0cea10fc421235102f60cc83c906aa01cc3c8822d0d2a04dc25f92af07f6533c10f83fd0fa6171c2e5865d017a02fc41184250596178c5bd439d824221d21cdc70f110d0d6e3b2876f0c610d3e12691430fea3ad49fd8e78869b001444d8c60868f0ee43a74343886226ba15dc06d05750c9e564834917790bf61d48b1c85cb04344338d7885a347c45df42c78242257a160c27104ca398215bc3030f1d0a5e1e9811a8517087410b87270a8109ae05f861f0ed5095e11c874b000a47ca11ec0052421054e09081528407144422e41e389b2048429683c308390746007801904ae276a064c073074a0b0408180c881a303443e183fe833b187c3cd934e81bf01e403b8015132a080c0c6401789ba007403c819d09ba007403b807905fa005494480171a8e078a00bc5d109ba007417e8015002e048c97d8674802f063c2e985d109ba007417e9289002a07440108067004654bc00b864b0476528c06f83c683a3063c2e884dd003a0bf4944807700f2005401581d11ac6005c16883c7294507460e889f6833b137400e82fd0f4201dc0ce80152c8e078e3d282b30042074610b8958833b4a24517418f82421a820c2c04300f63e9460f414785421c2a09fd4212926056a09cc41b21c243dc09f90a7027205fc0a880150eee05dc13281851ff904fe20d826f21ed04e609c84e51ffa106c13290f68273106c87b813904ca3ff209cc41b21ee3d34a50854521c24fdc41f87fd10aa0f3486741138b1e55e204bc30d12ce0a94183831105ba025c06191431e29025e038841904de3b8c7868f3507c63cf2038c26f04da391a02ac6f9018d00ce02a8bb3175600cc3cc8097173a1a540388ab9097a08cc08985090a5614747e8818b174a224c44795410e06066c43587d710da2064468887d16f2129c5e081391712034c5c88685124e10942d4858a827312f41a69651275a09ac4f6411380aa2ecc04b8b9d00661a545d58071157204dc0898139027e0d645c481470316243c28888930ffe1f5c40c83272ca1051e09c813f06b22e2402a8bb3175600cc3cc8097173a01c455c84bd0466455c1df81a909562e94449850b183104fe089805517662eac0198097173a1a540388ab9097a08cca298b78827300cc0388bab022601545d98747149d044e019807106aa2ae202ac03300e22ae41aa85290066) (q (ReplayFast.packedGroup 6 0x9bc837404d81e238ec026900701f63ac4ab8835d054a39da078cea501fe05ec11188e71d260bec1738eb31d0e08f407891e307a624ca11ec04d168655c20bdc0ff05ba0134016834d04de3a4a07fc0ff009b0b0c1ef84171d4a103c02f8eb302f6450c16e82e91d0e10ec13a8445009905ee75284171d56017c75993f7106a210407d8eb107be16541ee840f1d4e3794121809302f608f473288e70b02443c12984931d523a1c07a844887bf0b0c0078e3b1d4a03ec02f8eb105263acc8ea9485228620d447382e902c2447c1ef8e8688933aac8878ea907e719642ac43df860233841b7945f019639da129c80b01b21e1c31d82530b4d0d764868ea485e30f742ae40ffa00e55c407d8eb101fe05ec1528e770bbe15dc01f8ea482f70a946f240ffa00e03ec758802d0b1255c42e285cd054a242c73b82f1055a03fc06383df07e60d740bd83dd1d490fce07d8eb10c4e18942c48c8f03921bfc64d8eb3188e18dc22f89bb02f50f7e3de83bd819a290a1aec63f0c7a3a1c3c78ea881ff401c016826f2ae2162407d8eb10c4a189c2e285cd054a39dc48580ff06ba442c75383df077a05ee2ef889d0fe61fd4404911b02f50ef61f983bd1d0d0fce180830311ce3acca428ea4877b18ec3438eb281ff03ec75882a505e239dc2ef8c8f06b20d94528899717162aec06681350f821ef43eb881901fe23743f9803b2b150bc64668e768587112474942bba6ba119a0a3c1471ed906fe03981be8523485400e426b8b3a11c20dfc547286105f69bc83bd0a261d82092c29f053a3cda07fc1350d320724321832481c30c74161406d81f60072016d0ad052200b483a80fb2196475441c9179107e1eec41a912101461c548a181251d5e038401c83dd02fa42d4042948b28c2502ca3392a10c3e08b403691150f4622ec3f280fe82fb038421b90c4824b0a44051802d20ea03ec865871501c24314856806b024a239c20c90bf228606fc8ea883f0f7620d4890803929165184a05946704d608b408183e912710496016907502fe03848628291014603ec8658715215a0f5c0ed40e1824a55c407082a520410386092817d11ce0a44051802d20ea03ec8658715215a55c475780390b1a0f740418543176e43348b980e120a647544079169057620d2092c17d11ce0494856417d805a41d407d90cb0522028c38a817c85233cac21d90ad005a41d407d90cb216a0a4422284a3047a239c24e84a68523111414888e7005a41d407d840b09450a46810802d20ea03ec86590b5007a0fcc41a8dfb27f500b601688e705de0bc485683410522450a178d0ad005a239c17890bf02be432c22184471e5630242558ec7107e4c62255c02d044642b2178c3410832401a016d0c105e20d0485681f9098a00b2178d0ad08860494862402d805a450a148c4ab1bf506fe21b90b480ab0c5463c8054824b010c14882dd27ee20d488f8509048607e4795802d01f605fc20c90cb037e280c03d8c1f217e2fdc02e86cf024a2cec810402d85ba41d432f82f1219a15ec0164291a28607e437084c501f612aa0fcc0430f1601ec090817102f2262a0dfd0cd0086142407d90cb29621cb401f883b059e2314810866d20a60a4418081bf0b3e0f4c0fc44a7854a55c224ec0f9008214dc255849d094e450a255c2a51fc1127629b81b708221272253c2dd2356167c2d58c1a893b01049fb883f0fa220d4890803f0b1a090c20c849d249a580c06c80db09be414c85c949b060609d2251d0cb218a4334396803f059e408425182a52ae2106424844a3a4220a440028eaf04da41d224ec00b00fa464c05b42cf859e0fca235c4e10946509a234ca97067d119ea108462848f091c927445d9e1a0a8483344319dc60a847d4442f86f2153a212c0430b0d10761ea836506be23d2205c30f0699101e00a8cbd255a126212ec84b04ba1fe42ad88d887ff04840c243fd81b64c2c92643ad83523144993821524a10e8e0748590872b298468e8032869f299452f850b14b90cfe2de82ed05ea1d4219cc0150afd0cbe07d83828227164c08942f9888a18ca12ec29f0e5e0972158c2611ce10abe74584d4850b590c25a42578cfe15920f5c677239d078e44193571122465428894c9053645b20e9c671276a332a0dac09d0df5067e07d822683032504567417b8b1e09320b9c94926d105161e6800e827b4cb4a519214821f0cbc19c40f3824226a2077c36f050901c617782df1ee901960388064818b0c6c18b83b3280900b6090817902e2262c0bf8015005a06443d4402da94634ca007c00f0023135c428400f8dbe1bc4008809d0f420054246800f03020aa477d400f81e60044378809d092212341b08367164603ec0c994a3002a0f4c444840f027a003c04382af018a043c31c84f311da31ec29591e3005a0512007c015091a04f42488193044203bca8d8c9713ee0acc0a78d63001e14ac23580b7005a353c0a2ccdf04a20d3a09ec46713b226b46b140f3813a0044378836106ce2c8c07d88492946124424681fd027a03cc27a81450a5606d4501809119be094489e90ee828b06046b4413d802a2c4c6b082a9021d0146018824c80230144008848110a10046028844500a20274240847b10b2014404e8481122a528c20d92270dbe0d9c07d834108f6142407c87a10b86307cafe80110066062c0868173028a) (ReplayFast.packedGroup 6 0x1eba070c4cb0045037e22389030035008e011801a81832c3c1d08ae2804b103400e40238046037c07d80e109ae009424084d90832105c07388d2804b037c01280c1293625f2070c3bf2aa1037e01184190b36025ca8695cd00461364a4f848308fe1a1c07080fb01c6039c1df82391606551406f89010bae0c4c3be80b30566141c0e884fa81cf025c01280ea81c7008c23f809d01cd02862738566804701b407080972b9a008c16e80fb0bfa03c409680ed013a166c3438311090a0c24a4f8267088e0754a1080e30dc2028436486da81db038401280ec81ff280c245854081e3025c01280e12b9a008c63d8228804703ec09387270476007439482831be247f403c82bf0b36008a076c4431dd1038604b91ce81bf02d409440a78a1a4a7a04bc01b01f6025a012c0fb004a006c04bc3c1044d009600d851d01c2185cb10802507a234fca8683b3293e17b4267821d0566145c07695cb264a0f3c07d801d01be4884248841b25f636041df936905ba025c0539479150250842d780a523c206bc8f240a781e2029c71340f18066062c98190d30b9a08f2076c47708ea0302070c51d004a0efc1d980fb0bfa165c53b809f0972106426c844711a601940538033031608f46aa8c590b5e22ec52688970e25029e197844701f617f406180a723c247941728e9d014a1fb2053c355014e2a942d78a16814f043405284f91442319c513402581f6147421c80a7003a01ac31995cd0bfa111c197809f0836009ca8695cb099e12749928213043a037c53382b3004a488408e94791502508407085af0db5029e07d897f01da339405340ed88ea03c2060c0fb062e006a02ac3d1033d006e076801b00aa1d4c060405580aa006c07f80e90832105c07683d101da006c07d8e6d033f0ab42c840ff8872110c00d8055091e132c46440ed8036067c06091cf00aa03ec1c180a7082e301435a82d48183015426b9548814303ec017c3830185006e02a84430832105c060801b005e135c05384cb09b203ec05084e1091e031c22b8c8d0b5e342a050c2ab054a110c21c805508ee140422383cf01da0764050806307bd03b607380eb90e21ebc2d7856881cf03ec469402f80aa135c0f5802f1a65030602a841901f613f402ac055015303ec428405580da03ec1c18439088e110c07f804300aa061405495cd0c46006c8264055818203ec37c80ed21fa00944aa819f00aa031c1ce913d053a039a054c0fb088603fc021841101da02a48b085a1030a03ac3d28789267d03fe060849081530f3c223809f0886030407d86f901da03fc28084cf0362086c10e94510352037c30984730576335c40b80a881ff0f442238443018203ec37c80ed1dd21c0431a91cf055a1c7c07f82d301860c7c2a982e90bdd0b4e4b38553142600e43628d9281ff03ec47e40c181f602740608769159a0f4428d89e11a8a17b46c086a300da4bec00b821d030a31ec07f822988860fe2060c0fb003a01ac4f0809d0b36196c07680fb0bfa067ca4f88c31a660e3c2f694a30f4216dc99683d90452084c07f8443088e0754169833f01c2060494880c110260aba169c0fb033e34cca51932d24b5075608e922111f903b60ea80ed05ae0b4ca978be3239d03b607480ed01f60a0c63d801c850703ec8bb41d58506473c327865903a90a0e17f80fb003a31ec16c8283076e067a141c283013a36049af428385fe03ec00e828329262454012818510490a0e17f80fb003a31ec20d82ad1b020a0c16c850f2a9200941e885908a1f14a401787708507473c3cf828285ff03ec88e81410476063403c80e9126a021c32982ff0036473c16c40e781ce270c69044ff8a162f92104c8eb04120f9227cc5fd164a2a4a27bc3cd009913d69888488836b1e840da446da50a11b2279c04100f5138e60384e286630cc467e44ef85c63dba00ac0151ff50eb600a83ac884b00542124433802a10ca17fc01505fd03ae00a80ea8233005408c4191802a06420f4c01503d1044600a811084cf005413344e3802a1702004c0150011135600a875e89a300544ac44cf802a2d5a262c0150b7d12c600a8906895700542be44a7802a36d2251c0151b91127600a89a088e300544de4467802a14c2230c015140d117e00a89f488b700544f74449802a279a207c015138d0f7e00a89be86bb00549934335802a267a161c01513350afe00a89948057005401542b78a420ae2158c63b09ee1e1a12cc26d270908f689d8bac844739b404e958305623a8a0bdcb17098901c60388ca681ff4eac28240f193c210e427f40ef88424bc2071c0e30dba56ba071d4a1005a038c1379413054a07e479f40e3a94203fc01640e1809a038447380e3005a03bc07880ff84de41b2078c8e7007600b42c4826f231a20fc3fe86dd054a03c419f903f16b61cac3038f3e81e303d4152805b0c9a03c416e8b5b1e7e278402084e50e52268a078c2ad0b3611e40fe833504b2116c15f87a12a3d03be137907681c700b407d85892b5e03ec857803f231a20fc3fe82b720aa0b9c06c872b16b649340a881b7242a2b52070c8e7005a03c406d80ff01f61624857803f231a20d488f88411016217c0bd80e121661694071849520aa100c23083030c9e0a94003855b18be03bc811417b81f656ba070c0fb2346442c070905481ff00b4137907708861222078d0bb01f6))) (q (ReplayFast.packedGroup 6 0x10642318d3b201640640058103038a47ac8098479201d01b601f875100d600bc8a182e705ba4fdc41f87fd113220d488f81791e463c24152864f1df201ec63d82d906de01b203dc06b005e450c16e803f083206aa030c06b054a00dc061400b807a16348c6883f0f761f4403580ab015a002c040807f020e05640aa80d0806b45e42c6803d0bbe45a48c5803509420a6c14c94250c1e189c0dd80bb045100fe01f8419003601ec035802f27ee20fc3fe806122e607e4146407b808601ec02e8a032442118c16e925b03b6061407980eb21fa246424381fd04ea03940e9428d807e488420d896682f309947754061803600fc910841b0bd500fe021806b005e106400d807702e205e4030803f27ee450c41a911f051a429c17490490aae0644172807d211e467c80b428d80d600bc00d803f27ee20d4890817102f211f4849819105ca121484790170ade427a030c17902e2048429c8d7500c2363201fc06b005e16340bc8171024201dc0a880430832118c00d803f27ee20ec43b84d103220b941fb8d8d2b2e450ca4488f305fe106c37c83090992112c03e80f900d6142418583a90f2614741468ba6861728fc05589b68613173465d42ff82f205c403b8419008613441fb801b03221ea217cca2b069229b2175d15b23a90b9603b823e85ab035492640e384720f0c220843701c61c3421d95d685a700cc55d8ab70b9a08d40e8406980d21122167c2cf17f1048e010812323c50b3e5328bf511f62f72161caa90c0a2a9215fca2d0c0a28a215ecacb15322b2456095d9158d0aee86b8a5e85631734a66429d8d4604e605a80b3027103be07787d284b7105c12d42838d160c62140c2c3066d02ee05d911882ef0b8c0bb425584aa563a133c82b1cd5096e23f88d284ab1cbc129ce331c95091e241893c844f2a8402642099af60cea0f6c43f06b2108a0dcc3310565060e185810a815f013404cc2710059023621d82f8810b326ca13406d8bbe09fa01bc039008200dc501841900da07a49b4406d807200dc22284f300ae016463d841914064da40c18239160614f43be81a90b5a0fe201bc039006e10640884037888a10ec01c803708324da400d802f007201f40498091011e0b143a88247106a44840429017211e01b4a064085805e00e416287510036091c41a911f2b2e0214806829505010216017801b00720b143a88247106a4484b01806d89be0b1411d8821044900be0178037883600e2017c039011a021483e80371e2a00bc6548a1303f21394152841920121d4401d88b9235a447c84487f5049a0b740d54037811a006c843802f195200dc50982a5201201b44664085811a0214804801b210e10ec78a8037005e32a44668a1300db177c0418281223e229c40387b905ba02bc32381b70e3e0ea483683c707a20f3c1be837b00da1d22046c039011a089c21d8f150036421c820809900861d4417391730ff61ee40dc409988763c5400d908701321fd488f8a13037b0a945fb9008837300d40f64099a082006c843917314260b9c02d81bd0ea210640bc80990556129a046d041007200bc654907d04123c540429009011a095401d8252811b023478a801b210e00bc65487f50fee44840dc9179088a062c84194372c05095612682e704a707e43a841b9a10a00e400d9087005e00cc3128627037217741f08ca91ae2447c44e825b195a190c31f82bd20da07243de83bf0779082683e8209044f02148044209a08200e400d9087005e32a4842820922e60b9c228875108fa06e483f8645231108265a287f483db10dc84141b98b4a104483d402f8372111c01741b98e7602161528a1280c30a9c212404b85f61d4201cc0391d2900d60e2803504a900e601c801b1d4100e602582271c7200e42c685fd1b2e0824111935b2c4627f48a188391d0a0bdc8bc804d225a0de48f88e96809701840b7801c807301842fe84371d2e00e40f689cb007e3a8c9fb8835107e447c3fe884b009a06e473a89c5059e096c8a1871f06de0b741e34039886e3a5c2ee806104a612147518e3923aa20e48bc8c4d1d32021441a9121085613aca30883f0f7600e428480f90bfa365c495940b017e012a129c47b00c317f413389c5054a17f41338d97138a0a7c02689370552024c00e87511d2a16341ee8e631cda01842268ea3092e454441a8253131a51b474242679d2a1d44133914305ba0bd4173804d1d0a0aac02a83cf24e5099e73680611d463a54a42875084531c148a242279cea3a544868e38841338e474a80390b1a463441a911f17ee0a9473a41eb91ce496c02641d984e23faa0eac3f522c507466a494c70ee62c120e6c37318d906c6052879b041106be07d8980830f0bac158417d899a0eb209cc4cb0865044605a8110825f001461b41298242250a091c12108e104761a18c0681e3048444d40ed8f12145a075c01b2b8d039e00d8a8481c7006c4f440e1803651d206fc1391da502a600d817c813f054417240018d32000204bc22b039901b61998186804712fca14401b81c2008c04b806d11861f2407384430b36527c07d801b015228dcae680df003a104487385a125f60faca11812301c610f2036c01b012e110c197809f14661244a17950d025e1e94910806c81cf037c04b801b05ba03ec223832f018620ac07d8443088e0cbc0618c1481c7037c04b93a30982) (q (ReplayFast.packedGroup 6 0x6a403f94c703fe08cc9e78a1b00c20ad4918869b14a901fe32d869109721adc37b80c680f700d411a807b00fe2ccc595861f018a14242918cb5166d031601a80c5166608d41e8801b01a2035459b83c70c0a087c31940d58cfe255a068cb33079e0f3401a80c718ce031c01a801b0a66130454c844b02860642062cb33046a02fc05188f9101a073405085c3166e0fd425c811526d2107a03fc03507a20f3c1e68397003625e41da81a900fe03145ee8be50a1249448fb80d1014607a425c80a1098a136410680c70fc62b0a068c1a924a24a8c5618541089601cc8f889b2818b01fc06280a3017e00d43cd81a9079a25e41e8801b0a4a4a8c2258421033a46a41ed85c30c0a00d45678181098216dc06340c580fe0f344bc8035046a4f2447c880d059e1ef43e285c30972215c45d929b084253848ed9197018d01fe0d483cd12f200d411a83cf17b22fe43ca925100fe028c9e487c3112a153425c81e880ff0f341da8525035245648fb83d1079e006c95181f519c213143728a1501860f7c1a28063029101ee01a8235079a0e5c03d807f12f202045e68bd917d62fe438281a1017e1e549e5850b25a6223c1f2829b26f5020601a808117ba13fc5ea40818c3e02ec45d808118de2fba05dc0350f3608d400d88970f8a21742a593c925361424056c0a30842112a040c0bf0c3e00d43cd8235105222ec63793b10c6226ec5e886030c020f240d0870925764254107829b0c7e168c16781cd0812157c35d849b06421a7203fc035046a01ec1e783cd00360f1c5998b2b165e2ca43cd861f03421c241e4807f1176083c31891970d22170c0638a6904ad01fe05f8b330f3608d444b87c50422153496d9187026612e45688a9880f70e5c1da83b716662cbc5ae8b3680e358ac52e8c5717a9018650d884f14b500fe1ca8b330c822faa01dc139089500d65bb803506822fc452f803b17ea018403894a3265a2b24598803f24d101c6063806116ee2fc401d8bf50c0a00d41a08a5f0bca25c462c8ac9116208ec0a0882307b21df4959923105560a9415a8087032a01b45e58459291e2cc44008be880db0e849e74061806a018403685e512e22b24090818908321ca2036cb7717e200ec5fa8a5f16620aec116880d17ad01865bb8bf100762fd401a8a5f00e22f2c1da82bb00c201b2038cb7717e200ec5fa86050f2601ec03887c511764ec45eb407b80760dbc1e38035068201ec19386a5036a245203dc0350682054a038ca5f00c213745648231230e2f5a036c03f0199018601a834114be01ac039801d09ba2b2201fc7c5117609bc9b2403b96ee00d41a08a5f003625e43cf8b31057608b401d83970b06066401f84d70cfe00742bc875900d61424941403f8076160c5bb83cf072e297c01a834112f22cc411682bb17e2006c06385e512e217341a58ac9007e033c06680b900d6194c3f5911d054a075c20b887a807f17343cb81990f821ef43df87c511a2208c8ca88bb252e072c3b68c5906b603e43b98c770e52061c25c86ca807700d41a0857b01ce25c4564403597e2297c01d801b16ee0f541e6803f15920dac1af80c7177a1e5c2e683cb0d2e2f5c30f80bf232e0f6c21388b51166108437f88d1115e1b3432d875b17ea181499087250e464d54598803517d100fe5bb803b079a297c0398bd714be08c45f8861f0cf2461c06387c501ce22ec6378bf48077001c01c8a5f007601cc564403b89b2001c00e4037800e00e201acbbd08aa00d45e58705006e031c26188b718de2dda01bc455006a2f2c3828793177a0f2c0be8b7717c2181434d842c806b0ed4b16402b800e106400d802b0296154401a86c50d92437c8a182950aa60a9481d403584de154401a90d48057001c2a88419003600ac13790d521da00d68a1829528460a94818402b8056001c2a8801b04de3e647d49143052a13a41528f648057001c20c801b02be154437c80c7062e0c6c01a803704de00aa01bc15f0aa2031c9fb883f0f660d5c18e80c5091900ae01d8113260a437c86e804101ae500414a90d1205203d4049802a806b057c01d85510df2031c18b8113049a450c3fd87cf10f2350c95f84c701aa124c13783f321a1001e01a8007007e106400d841b1e4201ac01793f7107e1ff441a911f0ea2428c42a907700c20bec01b80de80c301ac01791431b1a0a942f5403785ba01c403081ab006d018679083d1079e10bc80b8d8d04f900de1b78c7b09e1001e003803500d600bc9fb883f0ffa00fc3a88683106a447c20d8f1f005a45cc5fb83d1079e0b74964842f202900d60358036800f01ac00385c3006e00d44b382a1006500d6035802f083216549fb88370f4e001c01b883922f21b5c41f87fd007e1d44341846300c22264306860b00da15542ec85db0b9e1aec3638035054a34ea01ac00b03920714a83400780d617342e28411006e001c150806102f1001e13285c300d600bc9fb803f0ea220ec43b88351082165420c846322860b9c03680350102001c03d807f054a17ba03fc06b005e450c16e803f0ea24fdc41f87fd11321a0c3d5807f20f102061528fca80ff01ac017914305ba4fdc41f87fd007e1d44341841908c61eac23c86111ada002a003d1eb092a040c2018007015501ee1528fcc806b01ac017803f0ea24fdc41c8835223e20fc3dd87fd113200d48a1883b10ee) (ReplayFast.packedGroup 6 0x1424004803b007e34e41e18026807f00fc01d8009002a290c00f8035141e200c39e80a3063e028405c807a807f00ec0c780088077002411c81b70a1200d400a8a43046a007c555803f007634e40d4817d16e612f409b93c7112622543eb87c304a203340b380a3252900fe00a8aab006a290c03e801e8013005401a818b16fa14345ba80150012006c3cf80d5018e255c32d8a43003e00d401f95de8013005400d879f12ae1a2406a84b9063e0024506403f8b9a007a01dc0e70786062a00fc033002b005401a8a61046a00fc5ec801f0076031c3cc80611596134c03888950f86461c9e4806b058e0e52038c035002a298411a803f0036152c2848c811666080cb158bf9117a2faa030c23512e206fa01dca61017e08d407394a317f22b2c101918116661f0c996889527960adc5f5401f802a298401f8035003e039ca518bf915964a440f3401f94c2031c53a87992a8e382c44a806b00e61f0c56593c9081e0e5200ac03f006a005407380c70076018401d803f002a039c0638035003e260c0388035007e0054073807d8a6a031a00fc03b007e005407380c7006a007c29a80c700e32b0c11a8c66803f007c035803f002a006c25c8529142219dc34492e7013a2dbc3cf84d4803f00ec01f801501ce031c01a801b003e12e468184c10a52284450d92e7046a283403e8df500e212d4257821b042a11f422b893323f60af2038c071143501f650d90e700e30754561401f803e00fc00a80e7018e00d401d8061943650c444a88b7232e296200fc03f002a039c063801f006a006c38e82a326ea1064026403b80c200d403884b9007e005407380c7046a173401d407180c200fc00a80e7018e00d400d807126ea1c7403582350b9a00741a081d080e301fc030803f002a039c0638035003612ec03880a500fa2cb2038c035007e005407380c7097601840388bd30b9a23e2038d22f002a00fc00d807080ff00fc00a852f01d6196c01a806101ce031c64084b906d1018600a803f00c228c4297802680c300fc00a80e7006a006c030891b00fb48bc038c52914221a2419a91ba80c3039c063879b1cfa224c468857b06be0d0452a85cd016100ee0e883410af5005600a8a6500c214ac01f803500362f7403880a3007607ec2258a0f035204ac210819d030212e41ae4071802a299405f80610a5600fc01a801b279202843de84b910ae320494d8acf03021084260844b053a031a01dc01514ca007c03080a305461b3c040402789b2320200fc01f002a00d43cd802711764ec45ee402794ca02ec5ee401f803e142401f80350036039c97380c700fa18b445d8897286201c425c80271a062834563850d1532038c01d407180fa18b445d8897116a234400d803f003e14243b0865b01ce031c01a879b2bbe1b4473e89471461009e03e862d11761f1444b803f003e142400d8761013a00b407380c725ce00d43cd84b9097632040138a5b0a660294b15839f1e922f7c04683b8804f1e6ca918a0d004e0fd4038881b146101f601f80e709d9009e3cd8a0d00e22caa00fc035004e007c30f8015007e01f406380e717b901f601a8fe7004f005401f80350036299407380c7004e12e4260891b1436050c2948a1125ce475c2d6847d02c5009e01a80dd0c3e296200ac605006a0b3438f801514b228c403e861f02a208cc65a92d7069e4a94260817d018d0056302871f007e00d411a8061004e08dc09089330436068c0d381a9034a020400a83a11abe04145e2407d806a0b3438f803f14b228c450d861f046e048463789331166069c0d488af14ae0d3c2f040278c0a018401f803500fe4d946cc88bb004e225ca1880c7001e01f41d0802c80ff00fc01a807f17ca14242e680c7265a025415c8080804f142401a8235007e2b0c9f8880d0146009a03fc035007e0e842768605046a4cb4293834100fa474465a82af11261dcc30f861d0c3616143eb8819134a2b0c5dc8073026a0c940b5816480fb4cb4284850b057202545e44061806a08d400d8061166e181403e85091656203405691a880fb2cdc11a8cb50c3e2caa030c035247a26ec052879b007e006c5ee82cf0c3e10a405f8bf3279223e40e684b908420f9430186010f7a1f1c2e183f50a12143442b8bef08da112c20f863300824da429b8bd1080e01f41e4839f0dfe214c59a863f059100fe01a839700c206dc01f82cd00fe29941e3929f0a1214345f7863317ba1084214407f807e01841e68397006a01fc053861f018a297428694ad0b86173406384d711ed031605280bf11f202842e184b911ee13b2053ca59014e2f5203fc06100fe0294062407f80fe031652c801b07a200d4030803f01aa031c4ab822f18ce031448d407f8e1e00d401f806107a20e5c00d929f0a121d64356865b018e01fc44a87c3279203145e984bb06d101fe01a8061072e00fc94f801b0d5a1c3c1e885090eb208bc9e384b9018e18ac1e6801d00fe2f4c062c15d0d12002203fc06b07d2031a01fc03500c208bc0db83d1072e006c530839517b2080c9e48bf90f7e1f0c1db9195112a2f3401f92970e1e142403f815d0eb101fe3878035045e006c35692450012031c53a94da80f71fc496e406187a20f341cb803500f6298452c8a310f36187c4bc83b514ca295c63783c90e0a22ec45888b31692072444b8823115e14241a7869104f2)))) (q (q (ReplayFast.packedGroup 6 0x2cf4b32406d80c60ed420c806d07660edc20b83cd0012478c03882a500aa1c6c22288d3048620aa038c65b044501b61da83b300120f348f183d109c2067c03682590ea101b617d822280c7018c0d3809126d200741e68063034e02449b4801d0426086c4c581b300da0e2cad6807106ce00241548c9b07cd01c603181b3034e01b4ad6803501224da400e82130436262c8e98499043a01c416e83e706da0f54154805f248e36448f340718012018c0d3809126d200740d9806d2b5a084c10d898b0632017c1c5849900360f5415482890a760fb403e91e680db018c10e81a70426086c4c5849901224da400e803500e21e141c4806d056601ec8e981b3003623c40698009100a31c402f8445235601fc1fd890b1ba2599203fc0090066062c4158811075217345da407b86c223c2038c06303660244109806d043a069c24c9369003a06e4156821b1316006c2228081013a2722036c063034e02449b483d50039018e038801d00c601b411c81290a7901b60318071003a0a4429b823b12a20e4a031c071003a01b41da83b3242a51c48f185370476023c04382c5104201ec0d5871b00c501ee00484e1005605844314071879a01c403d8173006a006c15382ab291e01fc02f8445010312cc133407f80f601c410b82211316272203dc07123c601ec03f9211030604bc1c6407f80f601c40b9849900da00d400d89c900be0f341e9808700fe034c0a6924723cd01fe02f81730932478c1b680fd029e388c8f4807d96de527419c407b80e205cc8f1836504760d7c078800900f60f341f3893b0552107203dc36500da00d402f924701e201c40b981630932479a038c445012901b6036810100da0d9c1a6800906d60d843d080a323c601c41e983cd0552051415380e70be61924b1691ab0cb6090c0c5882b00f62adc55a92e1157901ee01982fd14a62ebc13889b680e30d9c00483610f420f340a2838d01fa1922036c7a1133a00741488537002d018e22283f8807f4e8c01f406192120c6c004403f802a0e9494f8b0b10022bfa01ac01b1751009e1a0818b045600cc4158027006a00241ac803b0f2600fc5d68b8700e60ac201fc03300e626da01dc033176a14d45d740358066040c17e809723a22eba013c003004e034c00440279496294c6928a50803f00cc0138b01003e2a942958015160e08d401a8b0f0f2a1c0c28593cb111e224441188af0076018439c803f06824cb458686c50d8642f420b802c80c32c3c1d380c10efe002201fc033004e2c0400f8aa5006a2c3c58387950a16005411a93cb111e208c44888af007608e4295801b20e600fc95d8ae30e961b3c1a3834c807f09dcb32403b8e060e5c1da83cd077e1ce457180090cb6198c0d0806d13222c3415a8ad70d4a043c35a40358066009c580801f154a0f0c019801b004e2c0400f8aa50a56251c00a8b07046a03ac07392e70cb62c349e88af901c604e4668401f960e006c00a80a50336143457780bf26ee100400f8b0e804f147400a8b07046a006c0198027006a112c50a8aef084202fc01d8aa5014a080c0678b0f0f7a1efc387839b003e18844118857232a46ec0048ae323e2114c1e6819901861dbc1ba82e1039500ee28e81a907221b3c220823922ae0f7c997800926a6018c0a48d50806b1474583801b006a0052013c51d160e006c0198015004e00d635687a1161e080c55291f707221312013c43b014600545838b0d004e551c44a87c327922bba013c51d097251e42328815185613d200fc3a5073e0024571868b0d7d005650c8015142e007c512819b1452006c513810d0f361434b1582cd111e22445168823232a14a43108a1f0e120e7c94b8377014609dc105401f944e286400a8a171452007c1668a2c803f081c5148a27002a285c086801b003e28b43568a2b1442009c25c8c66804f007c516851f1432005450b801b022a00241d280272c92122438b81ad2a1e04c402181af1b61009e00f8a2d002a28a450b810d144e006c3568a2b144211945408c66803f286400a8a17144e0b345144015804e005411c81a909ae14841c8801d0a7a31ec5018466802b009c00a8a2d0786039a00ac71f002a0afc50c4015944e289428580271452005432d87a1006a57a400f85c32aa900d651280150cb6009c26b8703144e245450e83cb0f4228a43cd8a230d3600d42958700806b1864216401f804e007c0048a25002a1994513850b0d66006c24984c710ee20ec295919b21b50056513850b0e0628a43cd873511ca22dc00a4027804e28b45138a2b14521e6c295803514462a0434a803b144a06a450c8a21057e187cb3a8c6f0402081445a88b1039221b437f84a508ae140a01dca2b006a2a0400f8009004e28b43318a2714521c0c2858a19074e3f3a01ac01f0012289c515852b004e28b4331801b099600d4512850b14320e9c15f90eb21ea431c04e83cd21e21b2484f40358a5606a42328c0306b9009e5158a290b9a0f0c075809d0a5a02a450f801f001200b41cc8a18803f045c50c82bf145a0efc11c801b144e04b4295915712d206a450f93b9144900569d88a208013005401380351486007c00491d1112a1f0c11a82510075009e00a8a43006a009c26d836b003e00248e888950f8608d400e806b0077461c5b84027818e00d400a8a43003e00248e88895116e465c5b84009802a) (q (ReplayFast.packedGroup 6 0xa60118013000a136443384d7099612e43029675005248f454e8b472cfe2d32014c013000a136443384b900461814b3a8a6f124e28d2011c01309ae2eec00284d910ce132c25c802900462a546338a7a8047004c26b84b9000a132c26c8bbb0052008c05280a1017e310429a8af280532da45498c53003e30a41e4819912b630fa011c005097229045b5823518ce2d3a009c0130046135c63140238052004c0298419009e008a029c22d021a137454640238026008c26b84d91611008e009802900361064011806300e6014c01a829280c72a340738a8e80a701cc026839f09ae308a011c0130052132c25c8053019200241d9802280a7135c5464023814a032400483c1189e309461e8137079206643d84013804600a400984190102013e1d586050036001c73783cd25f9008e00980810026132c00d84b90b9a136457b8b0b0d2a014c00483510da62bb41f188d4802700a42658005083212e4009804f0f2e027c00d85cd06aa018c53e8a8f0046040c036406386aa17343cb80c900e659fc0048037299a0d64600404f8036319454580c900d9004e1d5804f151601cc1aa8012809f1e441d586050b9a0d54009832300e601bc330865d14fa1c1c314861f0c3618741654029800a00a426c8aa28053001451d8b6109962d4cb3f84d716c5004e27b8036800b0014009823900520874a9a4029802600141238013000a006c66f82a9009e04b426c8028809f09ec04740298026001400d8cdf05520a9c11c802907aa046c00980050036337c00482392a6a091c0d382d107cd00a600980050036337c11c80070aea4cb440b83c50b3e54d2002c3bf076a00a415483d10472153c00483cd000a013c2fb846b07a200a4003804f00ce0e042b9856b077e0ed415382390a9e0f340f284a909ae04ac14086b0809f0ed41df802907a208e41e6801b009e07bc372404f8a9e0024270847f03e500a620c83cd0026006c6d84013800e10640348029079a004c0318039013a55f2014c0690052002401a8045047200140278099054e0aa4049828f100a17dc04240998832006c0038417096501a601a8045036e006c16e95ef077e01a404e898d02c20c640308193188a0d6436c83fb05aa0b6a034c3bf0832006c003809909660efc20c80450472001c153852b03ee59a420680688133106402286f480530f441ea804e800b038c00d8007047225e41e1852f0052038408e80050e1a101449940978036014a04ac0071cd9023600d812480f70c5487e800880db0024029c68b1a9500fe17788e68043154402590a6800f0a9400d8007004209bc136887b083626ca01ec2ab24e90096634803f003d001e01e8445012a0f441e78447006a0a941e6800700da0ab423a802500a607744bc80b3016a30ac8db873680a700d41e3874102da17ec2554025807a00d41528095088e001c1df8419004a0f041838475088a0f34051806d00a601ea012c007007a10641e6802480f712e404e84d71632136412d807b102a127404b85e713ae023417c83550029014e3468094800f025404e803d088e011401a83cd054a007402084e5000e048c0a889b900a60a5404c826f1309026613790290e56400a029c05304de3ea2029c26f21ba1cac833403d812a027405380b106b2442c15583d307aa0ab41f680ad01ee0b7415280fb1216102c1fd86d92af6111401e81b7249a036c06c8b191c9a09c4830403d814e03ec15286d9012a102c1fd83d305560f5415683ed015a027407b80b105ba0d6488584452cca242cabd83ef107e1f4405b883b11160d9c01a84990372097c58c82dd007a027434591c509be02640e386db07fa14545e18053167102de084849f038e036459a40b184860022056c30316fd029e15280a700362b72054c313067e0022053c035008a025402d84e5027a15ec11d8419055606343948a872a060c4c9234097938a09c446d4095854a011401a82ad0556023c1e683d1079e0244076808924e6067c21f833304320fdc04a84b7091502560f0941c81230c5c2708008811f01841ea83d300fd0236046808f040630bc5768c3b2cfe30e2047ca9d06aa2d32046c08d011e219cb3887d8811f2a8c1aa8b62811b0434101880d1896007c61080bd18c501b621c806c8103136400f406d887601b203fc80504120022009c341077e004a036c2a500420d0403689b3003a09cc20b8b2680db0a94010841b04de21ea010ccdf072e0dfa009c4d700da08e4031804f006a26e40108013082e07744bc924708321cdc736406d809e018c26b8979248e136405a80b303ba08e439b8281102d018e02781f10012011401a8e5f09c1013e11c8045006a0024030846908fe4bd2022c16f008a0d34031804f18c208e429e801c80c7048411d8175131501160228905025a05bc0938290808b04b40b7801b00c60c3c6a5836706b203c402280b7011e31ac0b9913309320f4c4c5844f06ba01b42e195fd0ef2186403e8033000620aca528ab70e862eb203ec519121501b622289f1083d018e0b781f9003900d6031816f004f09ec0318419006a11140468417004e135c26c84cb00f6234a013c06300da023422280270996123c624949b00e30f9c004402780c601b401a8417011a111400d84190972028c37584d9099601ec0388341004e0b4c00a407b90e215a49d187af0cf214d4b3f8c2e80e3) (ReplayFast.packedGroup 6 0xa9482c92632051016e02d8007049e00ac00b800b0832004c035826f006e0f541b3835906060f4c67e86ff006617345c58283176a1e4c037847926e62e7c48e861f172d01be02d80071f92062c76f823d215500ae00b800b05ba006c009802b013a0124033c007228501260bd91428057005c00582dd003631ec009831b06320f541ac914307a6337c54f809b054e2f3c2568086802f002c20c801b002601ac1e680370056005c13782dd013a0c1c8a1930908621a4c22e402b80d60f3401b826f00160b7400d8013002e02745098029a1ba3cd4152800c802f106c015400b802601ac004800b0052005c3f785511dee0f3401b4017830a488400b80418836284a014cc7b002600a40c288a1002e03ca014c09d001600240358029006e09bc4f14029813a002c0048c7b079a0cf45a1802905ea4c6a014c4ef11cd002e00482430492092c63d8a03002601ac005839705da0bd4171803707aa005c3f7809d008200a4024832d01fa0d842788067291e062c1d4806f0bea10d2037c01b089614a400f4067870e430a024cb81235500a600d8c7b16863b647ba91d510720a64014404180160024009839700d60bb401b80170fde027417182f50486092c63d81b70cfa13c48d58ed904ca02ac7a7808300530a947af4017803631ec5019221008622840ed82b708961ae46a787a480170024124824b083231ec009800b030a488445081db231a20fc3dd801707a6106c0db8243049200b4037826527fa502c7d88fdb0bf24e2200bc0671fc1002e004824300d6002c00b82ef05f60b9c01b83cd005200b4132804108220f3402482a51f7901261e6841918f62d0c07e82751fba0d84a104041854a567a014c419079a002463d809d082a05140b083e704ea156200bc06b11ce0f34152803709d202742a8400b8012092c124918d106a447c63d801300d6005c00588e7079a00dc13782df0aa2027433e89b91ee5002e004824b0492463441a911f002e06dc121801300d60bbc17d82e7006e0f3433e80090832006c63d80291e5e2384b2b8da1001500a6004801b09e23c2c6388d530016415200bc0090486106400d8c7b002601ac00b82ef05ce00dc1ea83cd0066062c0818ab7083600b42e68abb1b02039c324867305ae2af47858c1120021f7ca2f4017801231ec03581eb079a00dc13782df0aa202741e884e9033e3dca009c01300d600dc20c804103f205cc0db801718f613cc60d84e5009201740d481df0052045c248836705ba0f3407d809d060655ec03d8245010a0a7c040849307f1021601688e72b3a099492680d91f790206abd8035231a20d442080811ff245047f8408184ca1604871407ba286007cace95910e6600d67cb90dc8053004c035803702e6010420c81f9002e306c0ef81a909e6017402c8c7b050a0fe200bc3cd0a563202009c41b04c209bc1a084190036004c27984e500b2015c2f58ff3032e00b414f82ed001228dc1a0813e802701041a08419022208ec00b80770036106c13781f902464da4635803505161ca42308821002611142088225022a251428282dd293a1e14014800703164364575823d0a220d2c5c34017868201040a99133002d00460088a66808f011c2514071800a0072037c11f12cd01b60a2801080d33d6c1318e5880cf0274095801100ce01ec1ff801c80cf04840b08ce1034e08e42a0801c80c72e3455e8baf17862ed2030c07305a5014e12a9570809f09049a1401589b2001426b935d09ae132c002801b02de00cc25c80f9002a2adc5268b9b172a04dc1188bbf0c3e02fc0778168802b05bc25c80f9170a00542108bbe802b00cc02788a50029013e0198a49033a2e4a00acab1033a0052009c01300c100ee5d6823514a100a63c1877b0961009657e866e8047294c0398abc803f2af401d8a528027573c054400d919a40a2002c4d9004600d400980050036135c0068029003e120c23f84750c424f54029802500c6019c004401f8052003400984d7004600d4002801b0d7e013c07c848108ee4f54029801f00c625c4033c0d313ad018e00d83ab0a221ae4794401f802a007c9d181b080a7014c00a801f27462a9c1618fe680a725c40698355167d013e0148341001a0182014c00d004600d400d802908fe11d466f803527aa006c35c4029804600a4240847727aa003401a805280530034014831900e100a6011803509ae003400d8029099610641c2804f0012034c711857500360f541e989f3054e011c54f808709462202027c035005200d416e801b054e0aa42ba83d5052d00a600d8cde801b008c01a83b3005200341bc804f079a002400d814710860bcc6c6404f804600341bc83b300120edc1e684d7006a001400d848108ee4f54027820a801b00a401183b300120edc1e684d7006a0014031848108ee4f54006804f8036013a031c02900460ecc00483cd09c1013e3d793a306a61ae40614029879a106404e80948047135c02780230f3e001400d8957005205bc8f18529091e2f6c61883f08053008c04b804f0046018c1e6802880c71364011804f0a52006c90c8c3115a6001c06182b3261e205a027c0230d1211fc33b809d0cb6001c20c804f0f3e006c003840d09c5014e00d86b919bd013e1e682228053006c50840238026132c00284d909ae008c014801f009e080c0f18a72809f2d9c51e886f16a9))) (q (ReplayFast.packedGroup 6 0x9348a187f5007e447c152800c803f000491383cd001e0024125801f00be00840e0822722064634131883506c6447c152802705d240945fb90ce804f003c82a890d2001007e004824b079a003c000803700420b8c01386eb103e107c00f910b0581009e004803705c6090c019824b0002009c00a801f04e2173420f8a5100760fd48b18b96803f0004913800f20b23a347869067231a098c41c8fc305320a948014017832609343fa911f2286005a008c00100ca007c0088038805b000413782710071009e00791ab04e2008a012c00f00024fdc7448a6b06e239e2005c00f09c202740054023801e000402682f505c6393a010c00f05ee05da00fc00104de09b473f88cd1d9d0046000806504e2428c4669014801f008c004824300460044000800f003e055c4a9401f8022003c0b0898d0046002404e8021004a009c07480cb22123384195835f291e0024012802707a6006c08586bf003e116c134401f8012009c00a801b00021af40c584350896007c23d83a92292261cacd402780021fbc47382fb13f10096000841305ee088a007c021001e0042011c011013a0084000803d01f60c04011800706ce0d641e983d50082058415382a901362a7c19d8087050e009c02340238022027401e830100420b74024802d054a483c9a0836506de450c00080fb032601443fa911f0ff61afc013827b004a062c0118075181a020439789990a8900b6008809d00020b7401e8301004200bc8a18c0f006203ec0c980510ff200d43978043105a00b2024c3670079010e1ac803d80020074017c41700230084008802b8036001c0008d8a802300840008011005600241e983d5006e010c0179107190a0ab471b402f80120bd43f7803d005d010e0158009004200dc17a82f700220f4c07d800106522d7cac7803f005e094c4b6834d18ea177c504836f05d609fa01bc001015d00be00080368057004407d957b0042000416e8303060201443fa911f07a60f541ac802f054a0aac156807f004e450c006c001005209c400640118042000400e802b002a0042020c00100f900fe01f826303b100fe0008d66806f01a41388e30805b00b41d7403580023af41318fec806300046cf402f8002064c02887f9105a231401880212ae2563c0298253075e0dbca02914304ba19a4ab98ab2805b0dbc8a7401180020024008875105ea401a015c3d7002500861e68021060a0054000801c804b38f40128ebc80430f3401083070c9e513c32d800104460f3c1e8874906661bba010c02b13920082015c3cd00020f3c0158005082e39b4155927322860b7402a402b8042009c1e883cf005600b400482a505560ab407692730ca20224199821907ee50740f0848b11d2123a016c001205e469c0e74021879a006c0168001004201c48a140218002125c2a8802104c61d4417d8f231fae291c1529018805b000400e8417002500ae2a8804b2cb100a671e8ebd17ee39e2012d45f1cf1005e00b826d234e3c540de9086802f000401c8e3d1d7a09845fb8e67054a39e2009c00100490046176803e80172c7c964400180220b74005806b0832000401b826f05be0bbc0098551013a06ac7b940138026002c00882dd000201ac01b826f04c20bb400b82df00ee006c0b880290056013c11f841b06de284c7fc8ef322d23ed2015c2df08de02747e1402987a20b7400d82ad054a106c1d1900320b23c344869066802f106c016400188320044005817f06be0f340008017005a02745914017801608ec008835f079a0dac1ea8017000205fc16e801b00260bd43f7809d23560cf462d8fa927fe49d41b79169054e3d92000c00b079a0d7c0bf841900222c8c005836b0022090c1af80330b9a2e2c1e5823b079a0f5400b8419002609940bf839d03163d5c2e285c3067a0d04124824b003605440148bb50f260ea4ad789fb125a18942ff813b00020bc2014c6890cee14a420884e2802f05fc03b841900f20b7415683bb23fa23bc15585610ada2b94402868f08be1cfc11240118022002c00483650036004c0358017005e09bc20d8028801b43740068f34802f019c008c00b00120d9400d80130082106c2f589670542450a005c00b0832006c63d8a03002601ac00b92210086487c02c805d00560f3418280370022052413083d1079e0ecc07f815b1c02328c3b1402b802e488400582dd0036004c015841b009100ae00b922100f6015c00b9221003600ac20d803480af005c910801308363bba015c013011a00ac154800b002e487c02e92210036106c50983d506ce0d64187826b21e61cbc031402b802e487c02b80432442002c16e841914060acc46687891c0a409c0368118802f002c16e801b18f6004c8fa80170056016c18d831903260f541ac83d300de001c15682a525ee35ec0f687f90fee3a041b7882d031601d404083af0e5e303414c902c81033c94466901a80df005c015806f00f7106cace406f8026106400d800b05ba005c015805b00de106c0c9808d25ee1fe441690df105e0ec401a406f8b8643ccace93171eaa3bbc01a86c10e5e3704a3e405b8056005c00991f500160b7400d809d00b6284c4178f55006a0c0c62e809d1dde45cc3fd87cf0df9016e20c801b013a55ec01580170026002c16e806b000e4bdc3fd87cf00b600b47cc90dd21aa3cd40e1806f108a00da037c09d0606) (q (ReplayFast.packedGroup 3 0x88c009800b00cd00160008003003a489c016800705ba0014004809d002d002600089a70021001e00480150015000e007800106820f340038045001a00241b3836506b20c6402f957b005600dc02891430fea1fec01f911f107a0a94885841f097210ec00180610049003600783e70046017c13891aa800f0f4c1e68341001e0004913801f05ba0d9c1b28359001a170c02f83190326008400382a5055657f444480332286093404580190fea199c88f84170052000c03982d3156e2ac4a10894b1402510c9d140218002489c1868193001e00048a1824d1afa00d40188c0f0ff218ec46c400d85ba0004913957b0056) (ReplayFast.packedGroup 0 0x1b0002000c0078005008a024432d809d005a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40598 : (runProg 6 (evenMask 217) (s40598,get4 s40598 0) p40598).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 27] [30] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6449 := (m.poolC false [27, 29] [30] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6529 := (m.poolC false [29, 57] [30] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 51] [30] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h82 h84 h86 h88 h96 h100 h102 h104 h106
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u98 := (R u106 (R u102 (R u100 Z1749 100) 102) 106)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u104 (R u102 (R u100 Z2057 100) 102) 104)
  have u112 := (R u104 (R u102 (R u100 Z2067 100) 102) 104)
  have u120 := (R u104 (R u102 (R u100 Z2068 100) 102) 104)
  have u72 := (R u104 (R u102 (R u100 Z2069 100) 102) 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u87 := (R (R u88 (R (R (R Z1231 u72 72) u84 84) u86 86) 88) u120 120)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u23 := (R u87 Z1129 87)
  have good : Claims4 f s40598 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3512,Z7412,(R u1 Z3 1)⟩,⟨(R u15 Z727 15),(R (R Z4712 u112 112) u120 120),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1788 u36 36),(R Z5639 u112 112),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2757,Z6664,Z2757,Z2757⟩⟩,⟨⟨(R u1 Z199 1),Z3737,(R Z7647 u98 98),(R u1 Z199 1)⟩,⟨(R (R Z1046 u17 17) u23 23),(R Z4892 u72 72),(R (R Z1046 u17 17) u23 23),(R (R Z1046 u17 17) u23 23)⟩,⟨(R u106 Z2175 106),Z5960,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z3004,Z6791,Z3004,Z3004⟩⟩,⟨⟨Z470,(R (R Z3988 u72 72) u86 86),Z470,Z470⟩,⟨Z1317,(R Z5048 u120 120),Z1317,Z1317⟩,⟨Z2343,Z6136,Z2343,Z2343⟩,⟨(R u63 Z3125 63),Z6942,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z606,(R (R Z4284 u86 86) u103 103),Z606,Z606⟩,⟨Z1482,(R (R Z5344 u86 86) u103 103),Z1482,Z1482⟩,⟨Z2541,Z6480,Z2541,Z2541⟩,⟨(R u127 Z3251 127),Z7115,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3587,Z7441,(R u65 Z28 65)⟩,⟨(R u79 Z751 79),(R (R Z4743 u72 72) u103 103),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1871,(R (R Z5702 u112 112) u120 120),Z1871,Z1871⟩,⟨(R u127 (R u87 Z2847 87) 127),Z6699,(R u127 (R u87 Z2847 87) 127),(R u127 (R u87 Z2847 87) 127)⟩⟩,⟨⟨Z244,Z3773,Z7684,Z244⟩,⟨(R u18 Z1095 18),Z4916,(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨Z2204,Z6007,Z2204,Z2204⟩,⟨(R u127 Z3049 127),Z6827,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u106 Z498 106),(R Z4044 u72 72),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1357,(R (R Z5085 u86 86) u120 120),Z1357,Z1357⟩,⟨(R u106 Z2381 106),Z6252,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3182,Z6980,Z3182,Z3182⟩⟩,⟨⟨(R u15 Z634 15),Z4374,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1509,(R Z5407 u86 86),Z1509,Z1509⟩,⟨(R u49 Z2595 49),Z6529,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 (R u96 Z3297 96) 127),Z7162,(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3642,(R Z7568 u98 98),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4767 u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1960 102),(R Z5837 u103 103),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u49 Z2929 49),Z6725,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3842,Z7725,(R u15 Z315 15)⟩,⟨Z1248,Z4967,Z1248,Z1248⟩,⟨Z2261,Z6052,Z2261,Z2261⟩,⟨Z3085,Z6859,Z3085,Z3085⟩⟩,⟨⟨(R u79 Z544 79),(R Z4106 u112 112),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1394,(R Z5134 u112 112),Z1394,Z1394⟩,⟨Z2467,Z6316,Z2467,Z2467⟩,⟨Z3210,Z7030,Z3210,Z3210⟩⟩,⟨⟨Z687,(R Z4458 u120 120),Z687,Z687⟩,⟨(R u96 Z1539 96),Z5519,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2645,(R Z6564 u98 98),Z2645,Z2645⟩,⟨Z3394,Z7328,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3699,Z7620,(R u65 Z127 65)⟩,⟨(R u20 (R u18 Z972 18) 20),(R (R Z4823 u72 72) u120 120),(R u20 (R u18 Z972 18) 20),(R u20 (R u18 Z972 18) 20)⟩,⟨(R Z2107 u42 42),Z5868,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2976,Z6766,Z2976,Z2976⟩⟩,⟨⟨(R u1 Z424 1),Z3875,(R Z7768 u98 98),(R u1 Z424 1)⟩,⟨Z1291,(R Z4998 u112 112),Z1291,Z1291⟩,⟨Z2300,Z6092,Z2300,Z2300⟩,⟨Z3108,Z6896,Z3108,Z3108⟩⟩,⟨⟨Z583,(R Z4160 u103 103),Z583,Z583⟩,⟨(R u96 Z1427 96),(R (R Z5187 u112 112) u120 120),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u113 Z2525 113),Z6432,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3228,Z7070,Z3228,Z3228⟩⟩,⟨⟨Z707,(R (R Z4638 u103 103) u120 120),Z707,Z707⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5573 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2712 49),Z6600,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3454,Z7350,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3525,(R Z7424 u98 98),(R u1 Z9 1)⟩,⟨(R u15 Z732 15),(R Z4720 u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u100 Z1800 100),(R (R Z5647 u112 112) u120 120),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2775,Z6675,Z2775,Z2775⟩⟩,⟨⟨(R u1 Z207 1),Z3745,(R Z7651 u98 98),(R u1 Z207 1)⟩,⟨(R u87 Z1064 87),(R Z4897 u72 72),(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨(R u106 (R Z2184 u98 98) 106),Z5980,(R u106 (R Z2184 u98 98) 106),(R u106 (R Z2184 u98 98) 106)⟩,⟨(R u106 Z3008 106),(R Z6808 u98 98),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R Z482 u42 42),(R Z4000 u72 72),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1324,(R Z5052 u112 112),Z1324,Z1324⟩,⟨Z2348,Z6151,Z2348,Z2348⟩,⟨(R u63 Z3140 63),Z6959,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z612,(R Z4296 u86 86),Z612,Z612⟩,⟨Z1492,(R (R Z5349 u86 86) u120 120),Z1492,Z1492⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6491,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨(R u127 Z3257 127),Z7120,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3595,(R Z7450 u98 98),(R u65 Z32 65)⟩,⟨Z758,(R (R Z4748 u72 72) u120 120),Z758,Z758⟩,⟨(R Z1894 u38 38),(R Z5706 u120 120),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2880 u40 40),Z6707,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R Z269 u38 38),Z3813,(R Z7692 u98 98),(R Z269 u38 38)⟩,⟨(R u88 (R u87 Z1159 87) 88),Z4920,(R u88 (R u87 Z1159 87) 88),(R u88 (R u87 Z1159 87) 88)⟩,⟨Z2225,Z6016,Z2225,Z2225⟩,⟨(R u127 Z3057 127),Z6833,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z502,Z4052,Z502,Z502⟩,⟨Z1369,Z5103,Z1369,Z1369⟩,⟨(R u106 (R u102 Z2391 102) 106),Z6264,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨Z3189,Z6988,Z3189,Z3189⟩⟩,⟨⟨(R u79 Z648 79),Z4398,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1519,(R Z5411 u86 86),Z1519,Z1519⟩,⟨(R u49 Z2606 49),(R Z6536 u98 98),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3322,Z7170,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z88,Z3649,Z7576,Z88⟩,⟨(R u20 (R u18 Z878 18) 20),(R (R Z4793 u72 72) u86 86),(R u20 (R u18 Z878 18) 20),(R u20 (R u18 Z878 18) 20)⟩,⟨(R u102 Z1970 102),Z5856,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u113 Z2940 113),Z6729,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z374 u24 24),Z3849,Z7729,(R Z374 u24 24)⟩,⟨Z1264,(R Z4975 u112 112),Z1264,Z1264⟩,⟨(R (R Z2268 u36 36) u42 42),Z6059,(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨Z3091,Z6876,Z3091,Z3091⟩⟩,⟨⟨(R u79 Z555 79),Z4114,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u20 Z1402 20),(R Z5167 u103 103),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2477,Z6336,Z2477,Z2477⟩,⟨Z3215,Z7034,Z3215,Z3215⟩⟩,⟨⟨Z691,(R Z4484 u103 103),Z691,Z691⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5527,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u20 Z2660 20),Z6572,(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3412,(R Z7333 u98 98),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z139,Z3716,Z7631,Z139⟩,⟨(R u20 Z979 20),(R (R Z4834 u72 72) u112 112),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R u106 Z2113 106),(R Z5872 u120 120),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R Z2988 u42 42),Z6774,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u65 Z440 65),Z3879,Z7843,(R u65 Z440 65)⟩,⟨(R u18 Z1297 18),(R Z5030 u103 103),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2304,Z6100,Z2304,Z2304⟩,⟨Z3112,Z6917,Z3112,Z3112⟩⟩,⟨⟨Z588,(R Z4176 u112 112),Z588,Z588⟩,⟨Z1436,(R Z5191 u120 120),Z1436,Z1436⟩,⟨(R u113 Z2529 113),Z6444,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3234 63),Z7081,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z711,(R Z4648 u103 103),Z711,Z711⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5577 u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2727 113),Z6612,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3460,(R Z7358 u98 98),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3561,Z7429,(R u65 Z20 65)⟩,⟨(R u15 Z741 15),(R Z4728 u120 120),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z5652,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R Z2779 u38 38),Z6680,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u65 Z225 65),Z3759,Z7673,(R u65 Z225 65)⟩,⟨(R u18 Z1081 18),(R (R Z4901 u72 72) u120 120),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R u106 (R Z2188 u98 98) 106),Z5987,(R u106 (R Z2188 u98 98) 106),(R u106 (R Z2188 u98 98) 106)⟩,⟨Z3018,Z6817,Z3018,Z3018⟩⟩,⟨⟨Z486,(R (R Z4020 u72 72) u103 103),Z486,Z486⟩,⟨Z1333,Z5056,Z1333,Z1333⟩,⟨Z2364,Z6159,Z2364,Z2364⟩,⟨(R u127 Z3154 127),Z6970,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z616,(R (R Z4302 u86 86) u120 120),Z616,Z616⟩,⟨(R Z1496 u95 95),(R (R Z5360 u86 86) u120 120),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u49 Z2549 49),Z6500,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3265 63),Z7126,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3613,Z7480,(R u18 (R u1 Z38 1) 18)⟩,⟨(R u15 Z763 15),(R Z4754 u72 72),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1906 102),(R Z5826 u103 103),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6713,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R Z273 u38 38),Z3826,(R Z7696 u98 98),(R Z273 u38 38)⟩,⟨(R u87 Z1174 87),(R (R Z4944 u86 86) u103 103),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2237,Z6024,Z2237,Z2237⟩,⟨Z3068,Z6837,Z3068,Z3068⟩⟩,⟨⟨Z506,Z4068,Z506,Z506⟩,⟨Z1376,(R Z5111 u112 112),Z1376,Z1376⟩,⟨Z2401,Z6283,Z2401,Z2401⟩,⟨Z3196,(R Z6996 u98 98),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z659 79),(R Z4410 u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1526 u32 32),(R (R Z5415 u86 86) u120 120),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R u113 Z2622 113),(R Z6548 u98 98),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3327,Z7296,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3666,Z7584,(R u1 Z101 1)⟩,⟨(R u20 Z925 20),(R (R Z4797 u72 72) u86 86),(R u20 Z925 20),(R u20 Z925 20)⟩,⟨Z1993,(R Z5860 u120 120),Z1993,Z1993⟩,⟨(R u113 Z2952 113),Z6736,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3860,(R Z7756 u98 98),(R (R Z378 u24 24) u40 40)⟩,⟨Z1280,Z4985,Z1280,Z1280⟩,⟨(R u100 Z2276 100),Z6068,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3095,Z6882,Z3095,Z3095⟩⟩,⟨⟨Z565,Z4120,Z565,Z565⟩,⟨(R u20 Z1409 20),Z5178,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u49 Z2510 49),Z6404,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3220,Z7056,Z3220,Z3220⟩⟩,⟨⟨Z695,(R Z4504 u120 120),Z695,Z695⟩,⟨(R u96 (R u88 Z1647 88) 96),Z5531,(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨(R u100 Z2681 100),Z6584,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3420,Z7339,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3724,Z7638,(R u20 Z155 20)⟩,⟨(R u20 (R u18 Z986 18) 20),(R (R Z4845 u72 72) u112 112),(R u20 (R u18 Z986 18) 20),(R u20 (R u18 Z986 18) 20)⟩,⟨Z2135,Z5902,Z2135,Z2135⟩,⟨Z2992,Z6778,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z449 65),Z3884,Z7849,(R u65 Z449 65)⟩,⟨(R u18 Z1303 18),(R Z5034 u103 103),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2319,Z6119,Z2319,Z2319⟩,⟨Z3117,Z6927,Z3117,Z3117⟩⟩,⟨⟨Z593,Z4184,Z593,Z593⟩,⟨Z1452,(R (R Z5332 u86 86) u103 103),Z1452,Z1452⟩,⟨(R u113 Z2533 113),(R Z6453 u98 98),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3240 63),Z7102,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨Z717,Z4686,Z717,Z717⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z5581 u112 112) u120 120),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u113 Z2738 113),Z6620,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3465,Z7368,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3575,Z7433,(R u65 Z24 65)⟩,⟨(R u79 Z746 79),(R (R Z4735 u72 72) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 (R u100 Z1862 100) 104),Z5696,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨Z2806,Z6691,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z233 65),Z3763,Z7680,(R u65 Z233 65)⟩,⟨Z1085,Z4907,Z1085,Z1085⟩,⟨Z2193,Z5995,Z2193,Z2193⟩,⟨(R u63 Z3031 63),Z6823,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u106 Z492 106),(R (R Z4034 u72 72) u112 112),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R Z1339 u82 82),(R (R Z5080 u86 86) u103 103),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R Z2372 u38 38),Z6168,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3165 127),Z6976,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4308 u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1505,(R Z5403 u86 86),Z1505,Z1505⟩,⟨(R u113 Z2569 113),Z6520,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3270 63),(R Z7134 u98 98),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3635,Z7486,(R u1 Z42 1)⟩,⟨(R u96 (R u79 Z787 79) 96),(R Z4763 u72 72),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R (R (R Z5832 u103 103) u112 112) u120 120),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u49 Z2920 49),Z6719,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z300,Z3830,Z7720,Z300⟩,⟨Z1239,(R (R Z4949 u86 86) u120 120),Z1239,Z1239⟩,⟨Z2242,Z6032,Z2242,Z2242⟩,⟨Z3075,(R Z6844 u98 98),Z3075,Z3075⟩⟩,⟨⟨(R u15 Z525 15),(R Z4092 u103 103),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R Z1389 u95 95),Z5121,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6300,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3200,(R Z7000 u98 98),Z3200,Z3200⟩⟩,⟨⟨Z678,Z4418,Z678,Z678⟩,⟨Z1532,(R Z5513 u103 103),Z1532,Z1532⟩,⟨(R u113 Z2633 113),(R Z6556 u98 98),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3378,Z7306,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3682,(R Z7594 u98 98),(R u65 Z116 65)⟩,⟨(R u87 Z961 87),(R (R Z4818 u72 72) u103 103),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z2095,(R Z5864 u112 112),Z2095,Z2095⟩,⟨(R u113 Z2958 113),Z6745,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3866,(R Z7763 u98 98),(R u1 Z414 1)⟩,⟨Z1286,Z4989,Z1286,Z1286⟩,⟨(R u106 (R u100 Z2283 100) 106),Z6083,(R u106 (R u100 Z2283 100) 106),(R u106 (R u100 Z2283 100) 106)⟩,⟨Z3100,Z6888,Z3100,Z3100⟩⟩,⟨⟨Z578,Z4136,Z578,Z578⟩,⟨(R u96 Z1421 96),Z5182,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u49 Z2516 49),(R Z6412 u98 98),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3224,Z7064,Z3224,Z3224⟩⟩,⟨⟨Z703,(R Z4628 u103 103),Z703,Z703⟩,⟨(R u96 (R Z1655 u95 95) 96),(R (R Z5563 u103 103) u120 120),(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨(R u49 Z2701 49),Z6592,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3436,(R Z7343 u98 98),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3730,Z7642,(R u100 Z182 100)⟩,⟨Z1031,(R (R (R Z4879 u72 72) u103 103) u112 112),Z1031,Z1031⟩,⟨(R u106 Z2168 106),Z5934,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z2998,(R Z6783 u98 98),Z2998,Z2998⟩⟩,⟨⟨Z459,(R Z3974 u72 72),Z459,Z459⟩,⟨Z1307,(R Z5044 u120 120),Z1307,Z1307⟩,⟨Z2338,Z6128,Z2338,Z2338⟩,⟨Z3121,Z6934,Z3121,Z3121⟩⟩,⟨⟨Z602,(R Z4264 u86 86),Z602,Z602⟩,⟨Z1478,(R (R Z5337 u86 86) u120 120),Z1478,Z1478⟩,⟨(R u113 Z2537 113),Z6460,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3247 63),Z7107,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z721,Z4704,Z721,Z721⟩,⟨Z1783,(R Z5585 u120 120),Z1783,Z1783⟩,⟨(R u113 Z2745 113),Z6628,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3493,Z7395,Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3517,Z7420,(R u1 Z4 1)⟩,⟨(R u15 Z728 15),(R Z4714 u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1789 u36 36),(R Z5640 u120 120),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2766,Z6667,Z2766,Z2766⟩⟩,⟨⟨(R u1 Z200 1),Z3739,(R Z7648 u98 98),(R u1 Z200 1)⟩,⟨(R Z1048 u17 17),(R Z4893 u72 72),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R u106 Z2178 106),Z5968,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u106 Z3005 106),Z6792,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z471,(R Z3994 u72 72),Z471,Z471⟩,⟨Z1318,Z5049,Z1318,Z1318⟩,⟨Z2344,Z6140,Z2344,Z2344⟩,⟨(R u63 Z3127 63),Z6943,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z607,(R Z4290 u86 86),Z607,Z607⟩,⟨Z1483,(R Z5346 u86 86),Z1483,Z1483⟩,⟨(R u49 Z2542 49),Z6484,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3253 127),Z7116,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3589,Z7442,(R u65 Z29 65)⟩,⟨(R u79 Z753 79),(R Z4745 u72 72),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1885,(R Z5703 u112 112),Z1885,Z1885⟩,⟨(R u127 (R u87 Z2850 87) 127),Z6700,(R u127 (R u87 Z2850 87) 127),(R u127 (R u87 Z2850 87) 127)⟩⟩,⟨⟨Z247,Z3774,Z7685,Z247⟩,⟨Z1096,(R Z4917 u112 112),Z1096,Z1096⟩,⟨Z2210,Z6008,Z2210,Z2210⟩,⟨(R u127 Z3050 127),Z6828,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z499,(R Z4046 u72 72),Z499,Z499⟩,⟨Z1363,(R Z5086 u86 86),Z1363,Z1363⟩,⟨(R u102 Z2382 102),(R Z6255 u98 98),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3183,Z6981,Z3183,Z3183⟩⟩,⟨⟨(R u79 Z645 79),(R Z4390 u103 103),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1510,(R (R Z5408 u86 86) u112 112),Z1510,Z1510⟩,⟨(R u49 Z2596 49),Z6531,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3317,Z7163,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3644,Z7573,(R u65 Z63 65)⟩,⟨(R u20 (R u18 Z875 18) 20),(R (R Z4785 u72 72) u86 86),(R u20 (R u18 Z875 18) 20),(R u20 (R u18 Z875 18) 20)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z5853 u112 112),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u49 Z2930 49),Z6726,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3843,Z7726,(R u15 Z318 15)⟩,⟨(R Z1259 u17 17),(R Z4971 u103 103),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R (R Z2263 u36 36) u42 42),Z6053,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z3086,Z6870,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z545 79),(R Z4108 u112 112),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u20 Z1396 20),Z5136,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2470,Z6320,Z2470,Z2470⟩,⟨Z3211,Z7031,Z3211,Z3211⟩⟩,⟨⟨Z688,(R Z4460 u120 120),Z688,Z688⟩,⟨(R u96 Z1542 96),Z5520,(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨Z2647,(R Z6567 u98 98),Z2647,Z2647⟩,⟨Z3395,Z7329,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3701,Z7626,(R u65 Z128 65)⟩,⟨(R u20 (R u18 Z973 18) 20),(R Z4824 u72 72),(R u20 (R u18 Z973 18) 20),(R u20 (R u18 Z973 18) 20)⟩,⟨(R Z2108 u42 42),(R (R Z5869 u112 112) u120 120),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z2978,Z6767,Z2978,Z2978⟩⟩,⟨⟨(R u1 Z426 1),Z3876,Z7794,(R u1 Z426 1)⟩,⟨(R u18 Z1293 18),(R Z4999 u120 120),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2301,Z6095,Z2301,Z2301⟩,⟨Z3109,Z6898,Z3109,Z3109⟩⟩,⟨⟨Z585,Z4168,Z585,Z585⟩,⟨Z1430,(R Z5188 u112 112),Z1430,Z1430⟩,⟨(R u113 Z2526 113),Z6436,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3229,Z7071,Z3229,Z3229⟩⟩,⟨⟨Z708,(R (R Z4640 u103 103) u120 120),Z708,Z708⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5574 u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2713 49),Z6607,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3455,Z7351,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3553,Z7425,(R u1 Z12 1)⟩,⟨(R u15 Z734 15),(R Z4722 u120 120),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1817 u103 103),(R Z5648 u112 112),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2776 u38 38),Z6676,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u1 Z212 1),Z3746,Z7655,(R u1 Z212 1)⟩,⟨(R u87 Z1065 87),(R (R (R Z4898 u72 72) u112 112) u120 120),(R u87 Z1065 87),(R u87 Z1065 87)⟩,⟨(R u106 Z2185 106),Z5983,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u106 Z3010 106),Z6814,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4002 u72 72),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1326,(R Z5053 u112 112),Z1326,Z1326⟩,⟨Z2351,Z6152,Z2351,Z2351⟩,⟨(R u127 Z3151 127),Z6960,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z613,(R (R Z4298 u86 86) u112 112),Z613,Z613⟩,⟨Z1493,(R Z5350 u86 86),Z1493,Z1493⟩,⟨(R u49 Z2546 49),Z6492,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3258 127),Z7123,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3596,(R Z7451 u98 98),(R u65 Z34 65)⟩,⟨(R u15 Z759 15),(R Z4749 u72 72),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1896 u38 38),Z5707,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2881 u24 24),Z6708,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R Z270 u38 38),Z3814,(R Z7693 u98 98),(R Z270 u38 38)⟩,⟨(R u88 (R u87 Z1161 87) 88),(R Z4938 u86 86),(R u88 (R u87 Z1161 87) 88),(R u88 (R u87 Z1161 87) 88)⟩,⟨Z2230,Z6019,Z2230,Z2230⟩,⟨(R u127 Z3061 127),Z6834,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4058 u86 86),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1370,(R Z5107 u103 103),Z1370,Z1370⟩,⟨(R u106 (R u102 Z2392 102) 106),Z6272,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨Z3191,Z6989,Z3191,Z3191⟩⟩,⟨⟨(R u79 Z656 79),Z4400,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1520,(R (R (R Z5412 u86 86) u112 112) u120 120),Z1520,Z1520⟩,⟨(R u49 Z2609 49),(R Z6539 u98 98),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3324,Z7171,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3661,Z7577,(R u1 Z91 1)⟩,⟨(R u20 (R u18 Z879 18) 20),(R (R Z4794 u72 72) u86 86),(R u20 (R u18 Z879 18) 20),(R u20 (R u18 Z879 18) 20)⟩,⟨(R u102 (R Z1975 u98 98) 102),(R (R Z5857 u112 112) u120 120),(R u102 (R Z1975 u98 98) 102),(R u102 (R Z1975 u98 98) 102)⟩,⟨(R u113 Z2943 113),Z6730,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z375 u40 40),Z3854,Z7730,(R Z375 u40 40)⟩,⟨Z1265,(R Z4976 u120 120),Z1265,Z1265⟩,⟨(R u106 (R u100 Z2270 100) 106),Z6060,(R u106 (R u100 Z2270 100) 106),(R u106 (R u100 Z2270 100) 106)⟩,⟨Z3092,Z6878,Z3092,Z3092⟩⟩,⟨⟨(R u79 Z556 79),Z4116,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u20 Z1403 20),(R (R Z5168 u103 103) u112 112),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R Z2478 u40 40),Z6340,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3216,Z7035,Z3216,Z3216⟩⟩,⟨⟨Z692,(R Z4498 u112 112),Z692,Z692⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5528 u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u20 Z2662 20),Z6579,(R u20 Z2662 20),(R u20 Z2662 20)⟩,⟨Z3415,Z7334,Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z141,Z3718,Z7632,Z141⟩,⟨(R u20 Z980 20),(R (R Z4835 u72 72) u120 120),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u106 Z2115 106),Z5874,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R Z2989 u42 42),Z6775,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u65 Z441 65),Z3880,Z7844,(R u65 Z441 65)⟩,⟨Z1298,(R Z5031 u103 103),Z1298,Z1298⟩,⟨Z2313,Z6107,Z2313,Z2313⟩,⟨Z3113,Z6920,Z3113,Z3113⟩⟩,⟨⟨Z589,(R Z4178 u120 120),Z589,Z589⟩,⟨(R u96 Z1439 96),Z5192,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u113 Z2530 113),Z6448,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3235 63),Z7095,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z714,(R Z4678 u112 112),Z714,Z714⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z5578 u120 120),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2731 113),Z6615,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3462,(R Z7359 u98 98),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3563,Z7430,(R u65 Z21 65)⟩,⟨(R u79 Z742 79),Z4730,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u100 Z1853 100),(R (R Z5683 u103 103) u112 112),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u102 Z2787 102),Z6683,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u65 Z226 65),Z3760,Z7676,(R u65 Z226 65)⟩,⟨(R u18 Z1082 18),(R (R Z4902 u72 72) u120 120),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z2189,Z5988,Z2189,Z2189⟩,⟨(R u63 Z3023 63),Z6818,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z488,(R Z4026 u72 72),Z488,Z488⟩,⟨(R Z1335 u82 82),(R Z5074 u86 86),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨(R (R Z2369 u38 38) u42 42),Z6160,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u127 Z3162 127),Z6971,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z617,(R (R Z4304 u86 86) u120 120),Z617,Z617⟩,⟨(R Z1497 u95 95),(R (R Z5391 u86 86) u103 103),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6504,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨(R u63 Z3266 63),Z7127,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3620,Z7481,(R u1 Z39 1)⟩,⟨(R u15 Z765 15),(R Z4755 u72 72),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1907 102),(R (R Z5828 u103 103) u112 112),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6715,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u102 Z282 102),Z3827,Z7703,(R u102 Z282 102)⟩,⟨(R (R u87 Z1181 87) u95 95),(R Z4946 u86 86),(R (R u87 Z1181 87) u95 95),(R (R u87 Z1181 87) u95 95)⟩,⟨Z2238,Z6027,Z2238,Z2238⟩,⟨Z3071,Z6838,Z3071,Z3071⟩⟩,⟨⟨Z512,Z4070,Z512,Z512⟩,⟨Z1381,(R Z5112 u120 120),Z1381,Z1381⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6284,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3197,(R Z6997 u98 98),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z660 79),(R Z4412 u120 120),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u96 Z1527 96),(R (R Z5416 u86 86) u120 120),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u113 Z2623 113),(R Z6551 u98 98),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3328,(R Z7297 u98 98),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3668,Z7585,(R u1 Z103 1)⟩,⟨(R u20 Z926 20),(R (R Z4798 u72 72) u86 86),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z2001 u40 40),(R Z5861 u120 120),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2953 113),Z6737,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3861,(R Z7759 u98 98),(R (R Z379 u24 24) u40 40)⟩,⟨Z1282,Z4986,Z1282,Z1282⟩,⟨(R u100 Z2277 100),Z6071,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3096,Z6883,Z3096,Z3096⟩⟩,⟨⟨Z567,(R Z4126 u86 86),Z567,Z567⟩,⟨Z1410,(R Z5179 u112 112),Z1410,Z1410⟩,⟨(R u49 Z2511 49),Z6405,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3221,Z7057,Z3221,Z3221⟩⟩,⟨⟨Z696,Z4510,Z696,Z696⟩,⟨(R u96 (R u88 Z1649 88) 96),(R Z5560 u103 103),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R u100 Z2687 100),Z6587,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3432,Z7340,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3725,Z7639,(R u20 Z158 20)⟩,⟨(R u20 Z990 20),(R (R Z4846 u72 72) u120 120),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u106 Z2163 106),Z5906,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u106 Z2994 106),Z6780,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u65 Z450 65),Z3885,Z7850,(R u65 Z450 65)⟩,⟨Z1304,(R Z5035 u103 103),Z1304,Z1304⟩,⟨Z2327,Z6120,Z2327,Z2327⟩,⟨Z3118,Z6929,Z3118,Z3118⟩⟩,⟨⟨Z594,Z4186,Z594,Z594⟩,⟨Z1469,(R Z5334 u86 86),Z1469,Z1469⟩,⟨(R u113 Z2534 113),(R Z6455 u98 98),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3241 63),Z7104,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z718,(R Z4696 u112 112),Z718,Z718⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5582 u112 112),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2739 113),Z6623,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3467,Z7389,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3577,(R Z7434 u98 98),(R u65 Z25 65)⟩,⟨(R u79 Z747 79),(R Z4737 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 (R u100 Z1863 100) 104),Z5697,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u63 Z2808 63),Z6692,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z237 65),Z3764,Z7681,(R u65 Z237 65)⟩,⟨Z1086,Z4908,Z1086,Z1086⟩,⟨Z2197,Z5996,Z2197,Z2197⟩,⟨(R u63 Z3037 63),Z6824,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u106 Z495 106),(R (R Z4036 u72 72) u112 112),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R Z1340 u82 82),(R Z5082 u86 86),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨(R (R Z2374 u38 38) u42 42),Z6236,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u127 Z3166 127),Z6977,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4310 u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1506,(R (R Z5404 u86 86) u112 112),Z1506,Z1506⟩,⟨(R u113 Z2572 113),Z6524,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3272 63),(R Z7135 u98 98),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3637,Z7487,(R u18 (R u1 Z43 1) 18)⟩,⟨(R u96 (R u79 Z790 79) 96),(R (R Z4764 u72 72) u112 112),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R (R Z5833 u103 103) u112 112),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u49 Z2921 49),Z6720,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z302 15),Z3831,Z7721,(R u15 Z302 15)⟩,⟨Z1241,(R Z4950 u86 86),Z1241,Z1241⟩,⟨Z2248,Z6040,Z2248,Z2248⟩,⟨Z3079,(R Z6845 u98 98),Z3079,Z3079⟩⟩,⟨⟨(R u15 Z531 15),Z4098,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1390 u95 95),(R Z5123 u112 112),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6301,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3201,Z7027,Z3201,Z3201⟩⟩,⟨⟨Z682,Z4419,Z682,Z682⟩,⟨Z1533,Z5515,Z1533,Z1533⟩,⟨(R u113 Z2634 113),(R Z6559 u98 98),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3380,Z7320,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3684,(R Z7596 u98 98),(R u65 Z117 65)⟩,⟨(R u87 Z962 87),(R Z4820 u72 72),(R u87 Z962 87),(R u87 Z962 87)⟩,⟨Z2096,(R Z5865 u112 112),Z2096,Z2096⟩,⟨Z2965,Z6746,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z415 1),Z3868,(R Z7764 u98 98),(R u1 Z415 1)⟩,⟨Z1287,Z4990,Z1287,Z1287⟩,⟨(R u106 Z2284 106),Z6084,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3101,Z6889,Z3101,Z3101⟩⟩,⟨⟨Z579,Z4140,Z579,Z579⟩,⟨Z1423,(R Z5183 u112 112),Z1423,Z1423⟩,⟨(R u49 Z2518 49),Z6416,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3225,Z7065,Z3225,Z3225⟩⟩,⟨⟨Z704,(R Z4630 u103 103),Z704,Z704⟩,⟨Z1659,(R Z5564 u103 103),Z1659,Z1659⟩,⟨(R u49 Z2705 49),Z6595,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3437,Z7345,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z3732,(R Z7643 u98 98),(R (R Z188 u72 72) u84 84)⟩,⟨Z1032,(R (R Z4882 u72 72) u103 103),Z1032,Z1032⟩,⟨(R u106 Z2169 106),Z5942,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u106 Z3001 106),Z6788,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨Z460,(R Z3976 u72 72),Z460,Z460⟩,⟨(R u18 Z1308 18),Z5045,(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2339,(R Z6131 u98 98),Z2339,Z2339⟩,⟨Z3122,Z6935,Z3122,Z3122⟩⟩,⟨⟨Z603,(R Z4266 u86 86),Z603,Z603⟩,⟨Z1479,(R Z5338 u86 86),Z1479,Z1479⟩,⟨(R u113 Z2538 113),Z6464,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3248 127),(R Z7108 u98 98),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z722,Z4708,Z722,Z722⟩,⟨Z1785,Z5586,Z1785,Z1785⟩,⟨Z2750,Z6656,Z2750,Z2750⟩,⟨Z3495,Z7396,Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3521,Z7422,(R u1 Z5 1)⟩,⟨(R u15 Z729 15),(R Z4716 u112 112),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1791,Z5641,Z1791,Z1791⟩,⟨Z2768,Z6668,Z2768,Z2768⟩⟩,⟨⟨(R u1 Z201 1),Z3741,(R Z7649 u98 98),(R u1 Z201 1)⟩,⟨(R (R Z1049 u17 17) u23 23),(R (R Z4894 u72 72) u112 112),(R (R Z1049 u17 17) u23 23),(R (R Z1049 u17 17) u23 23)⟩,⟨(R u106 Z2181 106),Z5972,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3006,Z6806,Z3006,Z3006⟩⟩,⟨⟨Z476,(R Z3996 u72 72),Z476,Z476⟩,⟨Z1320,Z5050,Z1320,Z1320⟩,⟨Z2345,Z6147,Z2345,Z2345⟩,⟨(R u63 Z3128 63),Z6944,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z608,(R Z4292 u86 86),Z608,Z608⟩,⟨Z1490,(R Z5347 u86 86),Z1490,Z1490⟩,⟨(R u49 Z2543 49),Z6487,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3254 127),Z7117,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3591,Z7443,(R u65 Z30 65)⟩,⟨(R u79 Z755 79),(R Z4746 u72 72),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1892 u38 38),(R Z5704 u112 112),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2860,Z6703,Z2860,Z2860⟩⟩,⟨⟨Z261,Z3794,Z7686,Z261⟩,⟨(R u88 (R u87 Z1156 87) 88),(R Z4918 u120 120),(R u88 (R u87 Z1156 87) 88),(R u88 (R u87 Z1156 87) 88)⟩,⟨Z2212,Z6011,Z2212,Z2212⟩,⟨(R u127 Z3051 127),(R Z6829 u98 98),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u106 Z500 106),(R Z4048 u72 72),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1364,(R Z5087 u86 86),Z1364,Z1364⟩,⟨(R u102 Z2383 102),(R Z6256 u98 98),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3184,(R Z6982 u98 98),Z3184,Z3184⟩⟩,⟨⟨(R u79 Z646 79),(R Z4391 u103 103),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1517,(R (R Z5409 u86 86) u120 120),Z1517,Z1517⟩,⟨(R u49 Z2597 49),Z6532,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3318,Z7165,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3645,Z7574,(R u65 Z66 65)⟩,⟨(R u20 (R u18 Z876 18) 20),(R (R Z4786 u72 72) u86 86),(R u20 (R u18 Z876 18) 20),(R u20 (R u18 Z876 18) 20)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5854 u120 120),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u49 Z2932 49),Z6727,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),Z3847,Z7727,(R u87 (R u79 Z340 79) 87)⟩,⟨(R Z1260 u17 17),Z4973,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R (R Z2264 u36 36) u42 42),Z6055,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨Z3087,Z6872,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z550 79),(R Z4110 u120 120),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1397,Z5137,Z1397,Z1397⟩,⟨(R Z2475 u40 40),Z6328,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3212,Z7032,Z3212,Z3212⟩⟩,⟨⟨Z689,Z4468,Z689,Z689⟩,⟨Z1545,(R Z5524 u103 103),Z1545,Z1545⟩,⟨(R u20 Z2654 20),(R Z6568 u98 98),(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3397,Z7331,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3703,Z7629,(R u65 Z129 65)⟩,⟨(R u20 (R u18 Z974 18) 20),(R Z4825 u72 72),(R u20 (R u18 Z974 18) 20),(R u20 (R u18 Z974 18) 20)⟩,⟨(R u106 Z2110 106),(R (R Z5870 u112 112) u120 120),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z2983,Z6768,Z2983,Z2983⟩⟩,⟨⟨(R u65 Z434 65),Z3877,Z7809,(R u65 Z434 65)⟩,⟨Z1295,Z5000,Z1295,Z1295⟩,⟨Z2302,Z6096,Z2302,Z2302⟩,⟨Z3110,Z6899,Z3110,Z3110⟩⟩,⟨⟨Z586,Z4172,Z586,Z586⟩,⟨(R u96 Z1432 96),(R Z5189 u112 112),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u113 Z2527 113),Z6439,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3232 63),Z7079,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z709,(R Z4642 u103 103),Z709,Z709⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5575,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2717 49),Z6608,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3456,Z7352,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3557,Z7426,(R (R u1 Z18 1) u17 17)⟩,⟨(R u15 Z735 15),(R Z4724 u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 (R u100 Z1849 100) 104),(R Z5649 u112 112),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R Z2777 u38 38),Z6677,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u1 Z213 1),Z3756,Z7662,(R u1 Z213 1)⟩,⟨Z1069,(R (R Z4899 u72 72) u112 112),Z1069,Z1069⟩,⟨(R u106 (R Z2186 u98 98) 106),Z5984,(R u106 (R Z2186 u98 98) 106),(R u106 (R Z2186 u98 98) 106)⟩,⟨(R u106 Z3011 106),Z6815,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4004 u72 72),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1327,(R Z5054 u120 120),Z1327,Z1327⟩,⟨Z2352,Z6155,Z2352,Z2352⟩,⟨(R u127 Z3152 127),Z6968,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z614,(R (R Z4299 u86 86) u112 112),Z614,Z614⟩,⟨(R Z1494 u95 95),(R Z5351 u86 86),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u49 Z2547 49),(R Z6496 u98 98),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3260 127),Z7124,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨Z35,Z3602,(R Z7452 u98 98),Z35⟩,⟨(R u15 Z760 15),(R Z4750 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1897,(R Z5823 u103 103),Z1897,Z1897⟩,⟨(R (R Z2882 u24 24) u40 40),Z6711,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R Z271 u38 38),Z3817,(R Z7694 u98 98),(R Z271 u38 38)⟩,⟨(R u88 (R u87 Z1162 87) 88),(R Z4939 u86 86),(R u88 (R u87 Z1162 87) 88),(R u88 (R u87 Z1162 87) 88)⟩,⟨Z2231,Z6020,Z2231,Z2231⟩,⟨(R u127 Z3062 127),Z6835,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u106 Z504 106),(R Z4060 u86 86),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1371,Z5109,Z1371,Z1371⟩,⟨(R u106 Z2393 106),Z6276,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3194,Z6990,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z657 79),(R Z4406 u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1521 u32 32),(R (R Z5413 u86 86) u112 112),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R u49 Z2610 49),(R Z6540 u98 98),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3325,Z7172,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3663,(R Z7578 u98 98),(R u1 Z92 1)⟩,⟨(R u18 (R Z889 u17 17) 18),(R (R (R Z4795 u72 72) u86 86) u112 112),(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨Z1989,(R Z5858 u112 112),Z1989,Z1989⟩,⟨(R u113 Z2946 113),Z6732,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3855,Z7731,(R (R Z376 u24 24) u40 40)⟩,⟨Z1268,Z4977,Z1268,Z1268⟩,⟨(R u106 Z2271 106),(R Z6063 u98 98),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3093,Z6879,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z557 79),Z4118,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1404,(R Z5170 u103 103),Z1404,Z1404⟩,⟨(R Z2479 u40 40),Z6344,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3217,Z7036,Z3217,Z3217⟩⟩,⟨⟨Z693,(R Z4500 u112 112),Z693,Z693⟩,⟨(R u96 (R u88 Z1643 88) 96),(R Z5529 u120 120),(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨(R u20 Z2665 20),Z6580,(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3417,Z7337,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3719,(R Z7633 u98 98),(R u20 Z147 20)⟩,⟨(R u20 (R u18 Z984 18) 20),(R Z4836 u72 72),(R u20 (R u18 Z984 18) 20),(R u20 (R u18 Z984 18) 20)⟩,⟨(R u106 Z2116 106),Z5882,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R Z2990 u42 42),Z6776,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u65 Z446 65),Z3881,Z7846,(R u65 Z446 65)⟩,⟨(R u18 Z1299 18),(R (R Z5032 u103 103) u112 112),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2317,Z6108,Z2317,Z2317⟩,⟨Z3114,Z6921,Z3114,Z3114⟩⟩,⟨⟨Z590,(R Z4180 u120 120),Z590,Z590⟩,⟨(R Z1444 u84 84),(R Z5327 u86 86),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u113 Z2531 113),Z6449,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3237 63),Z7096,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z715,(R Z4680 u112 112),Z715,Z715⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z5579,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2732 113),Z6616,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3463,(R Z7360 u98 98),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3564,Z7431,(R u65 Z22 65)⟩,⟨(R u79 Z743 79),Z4732,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u100 Z1854 100),(R Z5685 u103 103),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u102 Z2796 102),Z6684,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u65 Z227 65),Z3761,Z7678,(R u65 Z227 65)⟩,⟨(R u18 Z1083 18),(R Z4903 u72 72),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z2191,(R Z5991 u98 98),Z2191,Z2191⟩,⟨(R u63 Z3024 63),(R Z6819 u98 98),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u106 Z489 106),(R Z4028 u72 72),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R Z1336 u82 82),(R Z5075 u86 86),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨(R (R Z2370 u38 38) u42 42),Z6163,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u127 Z3163 127),(R Z6972 u98 98),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z618,(R Z4306 u86 86),Z618,Z618⟩,⟨(R Z1499 u95 95),(R (R (R Z5393 u86 86) u103 103) u112 112),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6512,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨(R u63 Z3267 63),(R Z7132 u98 98),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3632,Z7483,(R u1 Z40 1)⟩,⟨(R u15 Z767 15),(R (R Z4760 u72 72) u103 103),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1923 u103 103),(R Z5830 u103 103),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨Z2912,Z6716,Z2912,Z2912⟩⟩,⟨⟨(R u102 Z291 102),Z3828,Z7709,(R u102 Z291 102)⟩,⟨Z1235,(R Z4947 u86 86),Z1235,Z1235⟩,⟨Z2240,Z6028,Z2240,Z2240⟩,⟨Z3073,(R Z6840 u98 98),Z3073,Z3073⟩⟩,⟨⟨(R u15 Z518 15),Z4074,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1382,Z5113,Z1382,Z1382⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6288,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3198,(R Z6998 u98 98),Z3198,Z3198⟩⟩,⟨⟨Z669,Z4414,Z669,Z669⟩,⟨(R u96 Z1529 96),(R Z5417 u86 86),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u113 Z2624 113),(R Z6552 u98 98),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3357,Z7304,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3670,Z7586,(R u1 Z104 1)⟩,⟨(R (R Z943 u17 17) u23 23),(R Z4813 u72 72),(R (R Z943 u17 17) u23 23),(R (R Z943 u17 17) u23 23)⟩,⟨(R Z2002 u40 40),Z5862,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2955 113),(R Z6738 u98 98),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z406,Z3862,(R Z7760 u98 98),Z406⟩,⟨Z1283,(R Z4987 u112 112),Z1283,Z1283⟩,⟨Z2278,Z6079,Z2278,Z2278⟩,⟨Z3097,Z6885,Z3097,Z3097⟩⟩,⟨⟨Z569,(R Z4128 u86 86),Z569,Z569⟩,⟨(R u20 Z1414 20),(R Z5180 u120 120),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u49 Z2514 49),Z6408,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3222,(R Z7058 u98 98),Z3222,Z3222⟩⟩,⟨⟨Z697,Z4512,Z697,Z697⟩,⟨(R u96 (R u88 Z1650 88) 96),(R Z5561 u103 103),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R (R Z2695 u84 84) u120 120),Z6588,(R (R Z2695 u84 84) u120 120),(R (R Z2695 u84 84) u120 120)⟩,⟨Z3433,Z7341,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3726,Z7640,(R Z163 u36 36)⟩,⟨(R (R u20 Z995 20) u24 24),(R Z4847 u72 72),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨(R u106 Z2165 106),Z5910,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z2995,Z6781,Z2995,Z2995⟩⟩,⟨⟨(R u65 Z452 65),Z3886,Z7851,(R u65 Z452 65)⟩,⟨(R u18 Z1305 18),Z5042,(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2328,Z6123,Z2328,Z2328⟩,⟨Z3119,Z6930,Z3119,Z3119⟩⟩,⟨⟨Z595,(R Z4258 u86 86),Z595,Z595⟩,⟨Z1470,(R Z5335 u86 86),Z1470,Z1470⟩,⟨(R u113 Z2535 113),(R Z6456 u98 98),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3244 63),Z7105,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z719,(R Z4698 u120 120),Z719,Z719⟩,⟨Z1765,(R Z5583 u112 112),Z1765,Z1765⟩,⟨(R u113 Z2743 113),Z6624,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3488,Z7392,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3578,Z7439,(R u65 Z26 65)⟩,⟨(R u79 Z748 79),(R Z4738 u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u100 Z1864 100),(R Z5699 u120 120),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u63 Z2811 63),Z6695,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z238 65),Z3765,Z7682,(R u65 Z238 65)⟩,⟨(R u18 Z1093 18),(R Z4913 u103 103),(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨Z2198,Z5999,Z2198,Z2198⟩,⟨Z3042,Z6825,Z3042,Z3042⟩⟩,⟨⟨Z496,(R (R Z4038 u72 72) u120 120),Z496,Z496⟩,⟨Z1341,(R Z5083 u86 86),Z1341,Z1341⟩,⟨(R u106 (R u102 Z2379 102) 106),Z6244,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3175,Z6978,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z630 15),(R Z4312 u86 86),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1507,(R (R Z5405 u86 86) u120 120),Z1507,Z1507⟩,⟨(R (R Z2593 u82 82) u98 98),Z6527,(R (R Z2593 u82 82) u98 98),(R (R Z2593 u82 82) u98 98)⟩,⟨(R u127 Z3291 127),(R Z7136 u98 98),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3639,Z7488,(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4765 u72 72) u120 120),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1958 102),(R (R Z5834 u103 103) u112 112),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u49 Z2926 49),(R Z6721 u98 98),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3832,Z7723,(R u15 Z305 15)⟩,⟨Z1242,(R Z4951 u86 86),Z1242,Z1242⟩,⟨Z2249,Z6044,Z2249,Z2249⟩,⟨Z3082,(R Z6846 u98 98),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z539 79),Z4100,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1392 u95 95),(R Z5124 u120 120),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6304,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3208,Z7028,Z3208,Z3208⟩⟩,⟨⟨Z684,(R Z4438 u103 103),Z684,Z684⟩,⟨Z1536,(R Z5517 u112 112),Z1536,Z1536⟩,⟨(R u113 Z2635 113),(R Z6560 u98 98),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3392,Z7321,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3686,Z7601,(R u65 Z118 65)⟩,⟨Z963,(R Z4821 u72 72),Z963,Z963⟩,⟨(R Z2104 u42 42),(R Z5866 u120 120),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z2966,Z6747,Z2966,Z2966⟩⟩,⟨⟨(R u1 Z421 1),Z3873,(R Z7766 u98 98),(R u1 Z421 1)⟩,⟨Z1288,Z4996,Z1288,Z1288⟩,⟨(R u100 Z2288 100),Z6087,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3105,Z6890,Z3105,Z3105⟩⟩,⟨⟨Z580,Z4142,Z580,Z580⟩,⟨Z1424,(R Z5184 u120 120),Z1424,Z1424⟩,⟨(R u49 Z2521 49),Z6420,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3226,Z7067,Z3226,Z3226⟩⟩,⟨⟨Z705,(R (R Z4634 u103 103) u112 112),Z705,Z705⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5565 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2706 49),Z6596,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3451,Z7348,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z194,Z3733,(R Z7644 u98 98),Z194⟩,⟨(R (R Z1044 u17 17) u23 23),(R (R Z4890 u72 72) u112 112),(R (R Z1044 u17 17) u23 23),(R (R Z1044 u17 17) u23 23)⟩,⟨(R u106 Z2172 106),Z5956,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3002,Z6789,Z3002,Z3002⟩⟩,⟨⟨Z462,(R Z3980 u72 72),Z462,Z462⟩,⟨Z1311,Z5046,Z1311,Z1311⟩,⟨Z2340,(R Z6132 u98 98),Z2340,Z2340⟩,⟨Z3123,(R Z6936 u98 98),Z3123,Z3123⟩⟩,⟨⟨Z604,(R Z4268 u86 86),Z604,Z604⟩,⟨Z1480,(R Z5339 u86 86),Z1480,Z1480⟩,⟨(R u113 Z2539 113),Z6472,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3249 127),Z7110,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z723,(R (R Z4710 u112 112) u120 120),Z723,Z723⟩,⟨(R Z1786 u36 36),(R Z5594 u112 112),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2753,Z6660,Z2753,Z2753⟩,⟨Z3496,Z7397,Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3524,Z7423,(R u1 Z8 1)⟩,⟨(R u15 Z731 15),(R Z4718 u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u100 Z1799 100),(R Z5643 u112 112),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2774 u38 38),Z6672,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u1 Z206 1),Z3742,(R Z7650 u98 98),(R u1 Z206 1)⟩,⟨(R u87 Z1063 87),(R Z4896 u72 72),(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨(R u106 (R Z2183 u98 98) 106),Z5979,(R u106 (R Z2183 u98 98) 106),(R u106 (R Z2183 u98 98) 106)⟩,⟨(R u106 Z3007 106),Z6807,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R Z481 u42 42),(R Z3998 u72 72),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1321,(R (R Z5051 u112 112) u120 120),Z1321,Z1321⟩,⟨Z2347,Z6148,Z2347,Z2347⟩,⟨(R u63 Z3136 63),Z6945,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z611,(R Z4294 u86 86),Z611,Z611⟩,⟨Z1491,(R (R Z5348 u86 86) u112 112),Z1491,Z1491⟩,⟨(R u49 Z2544 49),Z6488,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3255 127),(R Z7118 u98 98),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3593,(R Z7448 u98 98),(R u65 Z31 65)⟩,⟨(R (R u79 Z757 79) u95 95),(R (R Z4747 u72 72) u112 112),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R Z1893 u38 38),(R Z5705 u120 120),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2870,Z6704,Z2870,Z2870⟩⟩,⟨⟨Z264,Z3810,Z7687,Z264⟩,⟨(R u88 (R u87 Z1158 87) 88),Z4919,(R u88 (R u87 Z1158 87) 88),(R u88 (R u87 Z1158 87) 88)⟩,⟨Z2214,Z6012,Z2214,Z2214⟩,⟨(R u127 Z3056 127),Z6830,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u106 Z501 106),Z4050,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1366,Z5102,Z1366,Z1366⟩,⟨Z2384,Z6260,Z2384,Z2384⟩,⟨Z3188,Z6987,Z3188,Z3188⟩⟩,⟨⟨(R u79 Z647 79),(R Z4392 u103 103),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1518,(R Z5410 u86 86),Z1518,Z1518⟩,⟨(R u49 Z2598 49),(R Z6535 u98 98),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3320,Z7166,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),Z3647,Z7575,(R (R Z87 u82 82) u98 98)⟩,⟨(R u20 (R u18 Z877 18) 20),(R (R Z4787 u72 72) u86 86),(R u20 (R u18 Z877 18) 20),(R u20 (R u18 Z877 18) 20)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5855,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z2935,Z6728,Z2935,Z2935⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),Z3848,Z7728,(R u87 (R u79 Z343 79) 87)⟩,⟨Z1262,Z4974,Z1262,Z1262⟩,⟨(R (R Z2266 u36 36) u42 42),Z6056,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨Z3088,Z6875,Z3088,Z3088⟩⟩,⟨⟨(R u79 Z551 79),(R Z4112 u120 120),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1398,(R Z5166 u103 103),Z1398,Z1398⟩,⟨(R Z2476 u40 40),Z6332,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3214,Z7033,Z3214,Z3214⟩⟩,⟨⟨Z690,(R Z4482 u103 103),Z690,Z690⟩,⟨(R Z1551 u86 86),Z5526,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u20 Z2656 20),Z6571,(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3399,Z7332,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3706,Z7630,(R u65 Z130 65)⟩,⟨(R u20 Z978 20),(R Z4832 u72 72),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R u106 Z2112 106),(R Z5871 u112 112),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R Z2986 u42 42),(R Z6769 u98 98),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u65 Z437 65),Z3878,Z7834,(R u65 Z437 65)⟩,⟨(R u18 Z1296 18),Z5001,(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2303,Z6099,Z2303,Z2303⟩,⟨Z3111,Z6900,Z3111,Z3111⟩⟩,⟨⟨Z587,(R Z4174 u112 112),Z587,Z587⟩,⟨(R u96 Z1433 96),(R Z5190 u120 120),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u113 Z2528 113),Z6440,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3233 63),Z7080,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z710,(R Z4646 u103 103),Z710,Z710⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5576,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2719 49),Z6611,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3458,(R Z7357 u98 98),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3560,Z7428,(R u65 Z19 65)⟩,⟨(R u15 Z739 15),(R Z4726 u120 120),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z5650 u120 120),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R Z2778 u38 38),Z6679,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u65 Z221 65),Z3758,Z7665,(R u65 Z221 65)⟩,⟨(R Z1074 u86 86),(R (R Z4900 u72 72) u112 112),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u106 (R Z2187 u98 98) 106),Z5985,(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨Z3013,Z6816,Z3013,Z3013⟩⟩,⟨⟨(R Z485 u42 42),(R (R Z4018 u72 72) u103 103),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1330,(R Z5055 u120 120),Z1330,Z1330⟩,⟨Z2358,Z6156,Z2358,Z2358⟩,⟨(R u127 Z3153 127),Z6969,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z615,(R (R Z4300 u86 86) u112 112),Z615,Z615⟩,⟨(R Z1495 u95 95),(R (R Z5359 u86 86) u112 112),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6499,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨(R u127 (R Z3263 u95 95) 127),Z7125,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3603,Z7479,(R u1 Z37 1)⟩,⟨(R u15 Z762 15),(R (R Z4752 u72 72) u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1905 102),(R (R Z5824 u103 103) u112 112),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6712,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R Z272 u38 38),Z3823,(R Z7695 u98 98),(R Z272 u38 38)⟩,⟨(R u88 (R u87 Z1165 87) 88),(R Z4940 u86 86),(R u88 (R u87 Z1165 87) 88),(R u88 (R u87 Z1165 87) 88)⟩,⟨Z2236,Z6023,Z2236,Z2236⟩,⟨(R u127 Z3063 127),Z6836,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u106 Z505 106),Z4066,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1375,Z5110,Z1375,Z1375⟩,⟨(R u102 Z2394 102),Z6280,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3195,Z6991,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z658 79),(R Z4408 u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1522 u32 32),(R (R Z5414 u86 86) u112 112),(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨(R u113 Z2621 113),(R Z6547 u98 98),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3326,Z7295,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3665,Z7583,(R u1 Z100 1)⟩,⟨Z917,(R (R (R Z4796 u72 72) u86 86) u120 120),Z917,Z917⟩,⟨Z1990,(R Z5859 u112 112),Z1990,Z1990⟩,⟨(R u113 Z2947 113),Z6735,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3858,Z7732,(R (R Z377 u24 24) u40 40)⟩,⟨Z1273,Z4978,Z1273,Z1273⟩,⟨(R u106 Z2272 106),(R Z6064 u98 98),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3094,Z6881,Z3094,Z3094⟩⟩,⟨⟨Z562,Z4119,Z562,Z562⟩,⟨(R u20 Z1408 20),(R Z5171 u103 103),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u49 Z2509 49),Z6348,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3218,Z7055,Z3218,Z3218⟩⟩,⟨⟨Z694,(R Z4502 u120 120),Z694,Z694⟩,⟨(R u96 (R u88 Z1646 88) 96),Z5530,(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,⟨(R Z2668 u36 36),Z6583,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3418,Z7338,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3722,Z7637,(R u20 Z149 20)⟩,⟨(R u20 (R u18 Z985 18) 20),(R (R Z4841 u72 72) u103 103),(R u20 (R u18 Z985 18) 20),(R u20 (R u18 Z985 18) 20)⟩,⟨Z2128,Z5890,Z2128,Z2128⟩,⟨(R Z2991 u42 42),Z6777,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u65 Z447 65),Z3883,Z7848,(R u65 Z447 65)⟩,⟨(R u18 Z1302 18),(R (R Z5033 u103 103) u120 120),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2318,Z6112,Z2318,Z2318⟩,⟨Z3115,(R Z6922 u98 98),Z3115,Z3115⟩⟩,⟨⟨Z591,Z4182,Z591,Z591⟩,⟨Z1447,(R Z5328 u86 86),Z1447,Z1447⟩,⟨(R u113 Z2532 113),Z6452,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3238 63),(R Z7097 u98 98),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z716,(R Z4682 u120 120),Z716,Z716⟩,⟨(R (R Z1735 u36 36) u38 38),Z5580,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2733 113),Z6619,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3464,(R Z7361 u98 98),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3572,Z7432,(R u65 Z23 65)⟩,⟨(R u79 Z744 79),(R Z4733 u72 72),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 (R u100 Z1861 100) 104),(R Z5694 u112 112),(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨(R (R Z2801 u86 86) u120 120),Z6688,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩⟩,⟨⟨(R u65 Z232 65),Z3762,Z7679,(R u65 Z232 65)⟩,⟨Z1084,(R Z4905 u86 86),Z1084,Z1084⟩,⟨Z2192,(R Z5992 u98 98),Z2192,Z2192⟩,⟨(R u63 Z3025 63),Z6821,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z491,(R Z4032 u72 72),Z491,Z491⟩,⟨(R Z1338 u82 82),(R Z5076 u86 86),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R Z2371 u42 42),Z6164,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u127 Z3164 127),Z6974,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4307 u86 86),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1500,(R (R Z5395 u86 86) u103 103),Z1500,Z1500⟩,⟨(R u113 Z2568 113),Z6516,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3269 63),(R Z7133 u98 98),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3633,Z7484,(R u18 (R u1 Z41 1) 18)⟩,⟨(R u79 Z785 79),(R Z4762 u72 72),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5831 u103 103),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u49 Z2917 49),Z6718,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z3829,Z7710,(R (R Z294 u72 72) u86 86)⟩,⟨Z1236,(R (R Z4948 u86 86) u112 112),Z1236,Z1236⟩,⟨Z2241,Z6031,Z2241,Z2241⟩,⟨Z3074,(R Z6843 u98 98),Z3074,Z3074⟩⟩,⟨⟨(R u15 Z519 15),(R Z4090 u103 103),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1388 u95 95),Z5114,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6292,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3199,(R Z6999 u98 98),Z3199,Z3199⟩⟩,⟨⟨Z671,Z4416,Z671,Z671⟩,⟨(R u96 Z1530 96),Z5509,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u113 Z2632 113),(R Z6555 u98 98),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3375,Z7305,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3680,Z7587,(R u65 Z115 65)⟩,⟨(R u87 Z960 87),(R Z4814 u72 72),(R u87 Z960 87),(R u87 Z960 87)⟩,⟨Z2083,(R (R Z5863 u112 112) u120 120),Z2083,Z2083⟩,⟨(R u113 Z2956 113),Z6744,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3863,(R Z7762 u98 98),(R u1 Z408 1)⟩,⟨Z1285,(R Z4988 u120 120),Z1285,Z1285⟩,⟨(R u106 (R u100 Z2282 100) 106),Z6080,(R u106 (R u100 Z2282 100) 106),(R u106 (R u100 Z2282 100) 106)⟩,⟨Z3099,Z6886,Z3099,Z3099⟩⟩,⟨⟨Z576,Z4134,Z576,Z576⟩,⟨(R Z1417 u32 32),Z5181,(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨(R u49 Z2515 49),(R Z6411 u98 98),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3223,Z7063,Z3223,Z3223⟩⟩,⟨⟨Z702,(R Z4626 u103 103),Z702,Z702⟩,⟨(R u96 (R u88 Z1652 88) 96),(R (R Z5562 u103 103) u112 112),(R u96 (R u88 Z1652 88) 96),(R u96 (R u88 Z1652 88) 96)⟩,⟨Z2700,Z6591,Z2700,Z2700⟩,⟨Z3434,Z7342,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3729,Z7641,(R u100 Z176 100)⟩,⟨Z1023,(R Z4848 u72 72),Z1023,Z1023⟩,⟨(R u106 Z2166 106),Z5918,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u106 Z2997 106),Z6782,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z455,(R Z3895 u72 72),Z7852,Z455⟩,⟨(R u18 Z1306 18),(R Z5043 u112 112),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2331,Z6124,Z2331,Z2331⟩,⟨Z3120,Z6931,Z3120,Z3120⟩⟩,⟨⟨Z599,(R Z4262 u86 86),Z599,Z599⟩,⟨Z1471,(R (R Z5336 u86 86) u112 112),Z1471,Z1471⟩,⟨(R u113 Z2536 113),Z6459,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3245 63),Z7106,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨Z720,(R Z4700 u120 120),Z720,Z720⟩,⟨Z1782,(R Z5584 u120 120),Z1782,Z1782⟩,⟨(R u113 Z2744 113),Z6627,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3491,Z7394,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3579,Z7440,(R u65 Z27 65)⟩,⟨(R u79 Z750 79),(R Z4739 u72 72),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u100 (R Z1868 u98 98) 100),Z5701,(R u100 (R Z1868 u98 98) 100),(R u100 (R Z1868 u98 98) 100)⟩,⟨(R u63 Z2814 63),Z6696,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z239 65),Z3771,Z7683,(R u65 Z239 65)⟩,⟨(R u18 Z1094 18),Z4915,(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨Z2203,Z6000,Z2203,Z2203⟩,⟨(R u127 Z3045 127),Z6826,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z497,(R (R Z4040 u72 72) u120 120),Z497,Z497⟩,⟨Z1343,(R (R Z5084 u86 86) u112 112),Z1343,Z1343⟩,⟨(R u106 Z2380 106),Z6248,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3177,Z6979,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z632 15),Z4370,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1508,(R Z5406 u86 86),Z1508,Z1508⟩,⟨Z2594,Z6528,Z2594,Z2594⟩,⟨(R u127 (R u96 Z3294 96) 127),Z7144,(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3641,Z7567,(R u18 (R u1 Z45 1) 18)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4766 u72 72),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1959 102),(R (R Z5836 u103 103) u120 120),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u49 Z2927 49),Z6723,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3841,Z7724,(R u15 Z309 15)⟩,⟨Z1247,Z4966,Z1247,Z1247⟩,⟨Z2252,Z6051,Z2252,Z2252⟩,⟨Z3083,(R Z6847 u98 98),Z3083,Z3083⟩⟩,⟨⟨(R u79 Z543 79),Z4102,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1393 u95 95),Z5125,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2466,(R Z6312 u98 98),Z2466,Z2466⟩,⟨Z3209,Z7029,Z3209,Z3209⟩⟩,⟨⟨Z686,(R Z4456 u112 112),Z686,Z686⟩,⟨(R u96 Z1538 96),(R Z5518 u120 120),(R u96 Z1538 96),(R u96 Z1538 96)⟩,⟨(R u113 Z2636 113),(R Z6563 u98 98),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3393,(R Z7322 u98 98),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3697,Z7611,(R u65 Z126 65)⟩,⟨(R Z967 u84 84),(R (R Z4822 u72 72) u112 112),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2105 u42 42),(R Z5867 u120 120),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z2972,Z6764,Z2972,Z2972⟩⟩,⟨⟨(R u1 Z423 1),Z3874,(R Z7767 u98 98),(R u1 Z423 1)⟩,⟨(R u18 Z1290 18),Z4997,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2295,Z6088,Z2295,Z2295⟩,⟨Z3106,(R Z6891 u98 98),Z3106,Z3106⟩⟩,⟨⟨Z581,(R Z4158 u103 103),Z581,Z581⟩,⟨(R u96 Z1426 96),Z5185,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6428,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3227,Z7069,Z3227,Z3227⟩⟩,⟨⟨Z706,(R (R Z4636 u103 103) u112 112),Z706,Z706⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5572,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2707 49),Z6599,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3452,Z7349,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3735,(R Z7646 u98 98),(R u1 Z195 1)⟩,⟨(R (R Z1045 u17 17) u23 23),(R (R Z4891 u72 72) u120 120),(R (R Z1045 u17 17) u23 23),(R (R Z1045 u17 17) u23 23)⟩,⟨(R u106 Z2174 106),Z5959,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u106 Z3003 106),Z6790,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z465,(R (R Z3986 u72 72) u86 86),Z465,Z465⟩,⟨Z1315,(R Z5047 u112 112),Z1315,Z1315⟩,⟨Z2342,Z6135,Z2342,Z2342⟩,⟨Z3124,Z6941,Z3124,Z3124⟩⟩,⟨⟨Z605,(R (R Z4282 u86 86) u103 103),Z605,Z605⟩,⟨Z1481,(R Z5340 u86 86),Z1481,Z1481⟩,⟨(R u113 Z2540 113),Z6476,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3250 127),Z7113,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4711 u112 112) u120 120),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1787 u36 36),(R (R Z5628 u103 103) u112 112),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2755,Z6663,Z2755,Z2755⟩,⟨Z3498,Z7411,Z3498,Z3498⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40598 ok40598)
