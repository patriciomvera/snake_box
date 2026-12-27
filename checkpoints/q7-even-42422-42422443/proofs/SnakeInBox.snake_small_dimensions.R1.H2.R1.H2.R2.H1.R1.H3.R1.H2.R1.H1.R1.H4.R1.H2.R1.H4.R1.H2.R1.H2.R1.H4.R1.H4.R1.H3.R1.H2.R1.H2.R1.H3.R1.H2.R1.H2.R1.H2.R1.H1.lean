import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s26471 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3219847) (lf 90117) (lf 90117)) (node (lf 96218610196615) (lf 756690504540028956) (lf 96218610196615) (lf 96218610196615)) (node (lf 1908953) (lf 1099000914557960212) (lf 1908953) (lf 1908953)) (node (lf 8121147479) (lf 13153894436) (lf 8121147479) (lf 8121147479))) (node (node (lf 2885902347) (lf 864783498371137576) (lf 2885902347) (lf 2885902347)) (node (lf 130303739125901) (lf 9150422822457658785832) (lf 130303739125901) (lf 130303739125901)) (node (lf 9076798001593970114710) (lf 16376127604) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329366109) (lf 9003056034351061729318) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 85771907383428) (lf 107214866595898) (lf 85771907383428) (lf 85771907383428)) (node (lf 93696104730989123407855654) (lf 11677859886) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1990851) (lf 1004423677678944344) (lf 1990851) (lf 1990851)) (node (lf 3178761) (lf 134156257230956) (lf 3178761) (lf 3178761))) (node (node (lf 121506572230797) (lf 756690501989793808) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723839311901) (lf 136347495825504) (lf 68723839311901) (lf 68723839311901)) (node (lf 9224444023324234301610) (lf 127552744914956) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3178821))) (node (node (node (lf 7158066364012550996100) (lf 92369915805712) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31338833158153) (lf 102265050841116) (lf 31338833158153) (lf 31338833158153)) (node (lf 1663117) (lf 122610311200804) (lf 1663117) (lf 1663117)) (node (lf 66528306077785) (lf 972878680487821348) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 9887652990688889487364) (lf 1135014319756378152) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 131403384938639) (lf 963862685677174824) (lf 131403384938639) (lf 131403384938639)) (node (lf 50033349713947) (lf 105015708975160) (lf 50033349713947) (lf 50033349713947)) (node (lf 1153060609606910172) (lf 118759201898546) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 14563860629) (lf 12886237248) (lf 14563860629) (lf 14563860629)) (node (lf 8120639543) (lf 9298023806540972556346) (lf 8120639543) (lf 8120639543)) (node (lf 16443613413) (lf 1044909887320260616) (lf 16443613413) (lf 16443613413)) (node (lf 3391773) (lf 9003001997752602951730) (lf 3391773) (lf 3391773))) (node (node (lf 778267) (lf 92364211552272) (lf 778267) (lf 778267)) (node (lf 96718788228421268288241696) (lf 122604673597448) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1957999) (lf 747678906030800916) (lf 1957999) (lf 1957999)) (lf 3539279))) (node (node (node (lf 1006706695) (lf 756690501989851164) (lf 1006706695) (lf 1006706695)) (node (lf 1400875) (lf 117658213859356) (lf 1400875) (lf 1400875)) (node (lf 12322848423038629232654) (lf 1099000915765919782) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 141303956283577) (lf 1044953867785797668) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 5301723143) (lf 981891932693938220) (lf 5301723143) (lf 5301723143)) (node (lf 1089973376418857106) (lf 864785691690139692) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 16980353181) (lf 122609103093820) (lf 16980353181) (lf 16980353181)) (node (lf 2056415) (lf 13556596796) (lf 2056415) (lf 2056415))) (node (node (lf 972878685320429704) (lf 14362632278) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 16711622825) (lf 136352327729216) (lf 16711622825) (lf 16711622825)) (node (lf 15503777959) (lf 134149546344456) (lf 15503777959) (lf 15503777959)) (node (lf 3309863) (lf 8117540271112959230008) (lf 3309863) (lf 3309863))) (node (node (lf 1318945) (lf 11677319184) (lf 1318945) (lf 1318945)) (node (lf 1728707) (lf 1004423672310235144) (lf 1728707) (lf 1728707)) (node (lf 1990771) (lf 7969822183543728963604) (lf 1990771) (lf 1990771)) (lf 3539297))) (node (node (node (lf 1122313) (lf 13087506460) (lf 1122313) (lf 1122313)) (node (lf 6862972516324592599178) (lf 774711501327269928) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 981902380672499858) (lf 14966898758) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8255332411) (lf 134151559610406) (lf 8255332411) (lf 8255332411))) (node (node (lf 5570224147) (lf 107214061568046) (lf 5570224147) (lf 5570224147)) (node (lf 7852204069) (lf 9298122878036193493036) (lf 7852204069) (lf 7852204069)) (node (lf 942183) (lf 1099000917779185732) (lf 942183) (lf 942183)) (node (lf 8658034753) (lf 127556637229126) (lf 8658034753) (lf 8658034753))) (node (node (lf 14698373275) (lf 1135024766928781398) (lf 14698373275) (lf 14698373275)) (node (lf 9224227823600260169882) (lf 14362083414) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1117020816129425576) (lf 828739301008506892) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3424567) (lf 9003074065242245660740) (lf 3424567) (lf 3424567))) (node (node (lf 1400995) (lf 14630469648) (lf 1400995) (lf 1400995)) (node (lf 14430036103) (lf 1004421473555382284) (lf 14430036103) (lf 14430036103)) (node (lf 16309182643) (lf 828753594659684388) (lf 16309182643) (lf 16309182643)) (lf 3285391)))) (node (node (node (node (lf 155659) (lf 3416479) (lf 155659) (lf 155659)) (node (lf 6715398561535624495238) (lf 9297915703657241051164) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1044953874094915720) (lf 105015306240036) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 16712130803) (lf 14496235556) (lf 16712130803) (lf 16712130803))) (node (node (lf 11476770955) (lf 13087604776) (lf 11476770955) (lf 11476770955)) (node (lf 129753983303820) (lf 864783493874843688) (lf 129753983303820) (lf 129753983303820)) (node (lf 189124053770326) (lf 105015306321970) (lf 189124053770326) (lf 189124053770326)) (node (lf 114852675792889672658419772) (lf 108863060230186) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 5838921751) (lf 102265520914490) (lf 5838921751) (lf 5838921751)) (node (lf 101717107957911) (lf 105565330604086) (lf 101717107957911) (lf 101717107957911)) (node (lf 7852597349) (lf 630578717038575624) (lf 7852597349) (lf 7852597349)) (node (lf 3326217) (lf 8117396152626348228658) (lf 3326217) (lf 3326217))) (node (node (lf 121506572181645) (lf 837755296490422288) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723570745373) (lf 14965792804) (lf 68723570745373) (lf 68723570745373)) (node (lf 68727060930661) (lf 9002839847275296391180) (lf 68727060930661) (lf 68727060930661)) (lf 3293509))) (node (node (node (lf 4630585349) (lf 102265520603152) (lf 4630585349) (lf 4630585349)) (node (lf 10920724715757726105608) (lf 9297996768450533867548) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 14832722061) (lf 12819152934) (lf 14832722061) (lf 14832722061)) (node (lf 66527500640313) (lf 1098979471933243428) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 95118293049477) (lf 837764099630121004) (lf 95118293049477) (lf 95118293049477)) (node (lf 1071961176664227982) (lf 1116985074618466344) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8191345281055680184474) (lf 1004411580903374904) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056879) (lf 12348522552) (lf 1056879) (lf 1056879))) (node (node (lf 12416458901) (lf 105564055797824) (lf 12416458901) (lf 12416458901)) (node (lf 8120705081) (lf 138550948364346) (lf 8120705081) (lf 8120705081)) (node (lf 7986815079) (lf 8117315064743311228936) (lf 7986815079) (lf 7986815079)) (node (lf 3359007) (lf 909828284765143096) (lf 3359007) (lf 3359007))) (node (node (lf 1319063) (lf 1116985074618007568) (lf 1319063) (lf 1319063)) (node (lf 106115624272032) (lf 14966390792) (lf 106115624272032) (lf 106115624272032)) (node (lf 7584210991) (lf 107762072190996) (lf 7584210991) (lf 7584210991)) (lf 3424599))) (node (node (node (lf 4764917767) (lf 774708756574732316) (lf 4764917767) (lf 4764917767)) (node (lf 32438747488267) (lf 136349911810076) (lf 32438747488267) (lf 32438747488267)) (node (lf 63228026216531) (lf 891817740988891178) (lf 63228026216531) (lf 63228026216531)) (node (lf 141303956185305) (lf 1099005860212703268) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 95667109314694) (lf 107213927350316) (lf 95667109314694) (lf 95667109314694)) (node (lf 3825623061) (lf 864785693971841068) (lf 3825623061) (lf 3825623061)) (node (lf 778331) (lf 127556167467068) (lf 778331) (lf 778331)) (node (lf 2023615) (lf 15570108476) (lf 2023615) (lf 2023615))) (node (node (lf 3959660571) (lf 786467) (lf 3959660571) (lf 3959660571)) (node (lf 67623924949035) (lf 105560633245760) (lf 67623924949035) (lf 67623924949035)) (node (lf 66528037642341) (lf 8560117987306438590472) (lf 66528037642341) (lf 66528037642341)) (node (lf 3309867) (lf 8707908139066776682552) (lf 3309867) (lf 3309867))) (node (node (lf 4362346513) (lf 100062001020944) (lf 4362346513) (lf 4362346513)) (node (lf 1459221259480481796) (lf 1099000913752653832) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 8255332435) (lf 1098959680723976212) (lf 8255332435) (lf 8255332435)) (lf 3309923))) (node (node (node (lf 9740061023700435124228) (lf 89620667564060) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8633913991695749628042) (lf 95668786282536) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1761367) (lf 14966997074) (lf 1761367) (lf 1761367)) (node (lf 114248065300118170422165562) (lf 7969822193439333613606) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 10403094675) (lf 13087719478) (lf 10403094675) (lf 10403094675)) (node (lf 7852236821) (lf 9298276000423524368428) (lf 7852236821) (lf 7852236821)) (node (lf 1892581) (lf 1004423676470984774) (lf 1892581) (lf 1892581)) (node (lf 17249050873) (lf 118761349382226) (lf 17249050873) (lf 17249050873))) (node (node (lf 33537050976269) (lf 1135026965952036954) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723839311931) (lf 14630518874) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315742763) (lf 1098955282677268492) (lf 7315742763) (lf 7315742763)) (lf 3391803)) (node (node (lf 3020201989) (lf 16912449552) (lf 3020201989) (lf 3020201989)) (node (lf 15637995717) (lf 1004393986301149204) (lf 15637995717) (lf 15637995717)) (node (lf 8389599349) (lf 990883183660941348) (lf 8389599349) (lf 8389599349)) (lf 3482023)))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 1204357) (lf 1204357)) (node (lf 8486322024707295297670) (lf 774704904257503260) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12175328513094792527882) (lf 12818284580) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16577880279) (lf 16375513124) (lf 16577880279) (lf 16577880279))) (node (node (lf 13624500363) (lf 92365419733032) (lf 13624500363) (lf 13624500363)) (node (lf 25841409253391) (lf 92365419823144) (lf 25841409253391) (lf 25841409253391)) (node (lf 2040025) (lf 1004411580500721714) (lf 2040025) (lf 2040025)) (node (lf 139105067245805) (lf 801734196187250730) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1761431) (lf 1116994973108994106) (lf 1761431) (lf 1761431)) (node (lf 7010591510958326464662) (lf 12214599734) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7315693637) (lf 7231790284410349322248) (lf 7315693637) (lf 7315693637)) (node (lf 3293453) (lf 882803388063383602) (lf 3293453) (lf 3293453))) (node (node (lf 990879889489084556) (lf 85768349646864) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 516143) (lf 122608834625599) (lf 516143) (lf 516143)) (node (lf 13429788191944845590572) (lf 9932406804) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3293511))) (node (node (node (lf 2483200005) (lf 1597456) (lf 2483200005) (lf 2483200005)) (node (lf 128104447402121) (lf 8043645193033766928412) (lf 128104447402121) (lf 128104447402121)) (node (lf 1613965) (lf 122606687060006) (lf 1613965) (lf 1613965)) (node (lf 113643749955258445145505848) (lf 127550328635428) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1171471) (lf 864785697394393132) (lf 1171471) (lf 1171471)) (node (lf 3691405331) (lf 7084369473998944649260) (lf 3691405331) (lf 3691405331)) (node (lf 1810525) (lf 1004423675531460664) (lf 1810525) (lf 1810525)) (node (lf 115457138689183988937637950) (lf 115461069619256) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14564139157) (lf 1597518) (lf 14564139157) (lf 14564139157)) (node (lf 12953526455) (lf 9298276008120105762874) (lf 12953526455) (lf 12953526455)) (node (lf 16040927463) (lf 97865662087176) (lf 16040927463) (lf 16040927463)) (node (lf 3522847) (lf 1044936275599523896) (lf 3522847) (lf 3522847))) (node (node (lf 1269911) (lf 864785690750451728) (lf 1269911) (lf 1269911)) (node (lf 1153027620231119008) (lf 1004403881100640264) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040911023) (lf 127553281785876) (lf 16040911023) (lf 16040911023)) (lf 3359067))) (node (node (node (lf 11208302727) (lf 878301993364799516) (lf 11208302727) (lf 11208302727)) (node (lf 102816082665643) (lf 1134992876326617116) (lf 102816082665643) (lf 102816082665643)) (node (lf 12470404365078690807826) (lf 12819300408) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 9445854497302812229816) (lf 8560054953404329705510) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10035172900632860393480) (lf 1135001672419401772) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 7852236851) (lf 1116987273641574444) (lf 7852236851) (lf 7852236851)) (node (lf 1827031) (lf 891820491177246788) (lf 1827031) (lf 1827031)) (node (lf 9445859000902036996286) (lf 118760409858116) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10537361555) (lf 16644595832) (lf 10537361555) (lf 10537361555)) (node (lf 94905178124558541550600218) (lf 14630469710) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 13282196222757368004648) (lf 9002893888271801679880) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3457327) (lf 1098986069003108412) (lf 3457327) (lf 3457327))) (node (node (lf 12953329821) (lf 105558351282192) (lf 12953329821) (lf 12953329821)) (node (lf 1613957) (lf 14966423564) (lf 1613957) (lf 1613957)) (node (lf 16577896691) (lf 7969939277134040809492) (lf 16577896691) (lf 16577896691)) (lf 3309929))) (node (node (node (lf 1122439) (lf 1134996726765027356) (lf 1122439) (lf 1122439)) (node (lf 59926403964965) (lf 7084369471799921393704) (lf 59926403964965) (lf 59926403964965)) (node (lf 65426915254343) (lf 14765514844) (lf 65426915254343) (lf 65426915254343)) (node (lf 16980598971) (lf 882796790993616934) (lf 16980598971) (lf 16980598971))) (node (node (lf 12013756563) (lf 100066497790006) (lf 12013756563) (lf 12013756563)) (node (lf 11363716799950966112276) (lf 105564793733166) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 1876131) (lf 1004421477716131914) (lf 1876131) (lf 1876131)) (node (lf 3162371) (lf 127557845188696) (lf 3162371) (lf 3162371))) (node (node (lf 85835946946058649289785356) (lf 136352529055840) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 33539064438813) (lf 917600) (lf 33539064438813) (lf 33539064438813)) (node (lf 109412288176133265261412394) (lf 8117333081340843999244) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3350935)) (node (node (lf 30239321546759) (lf 138546787385360) (lf 30239321546759) (lf 30239321546759)) (node (lf 1630345) (lf 1004400583371014164) (lf 1630345) (lf 1630345)) (node (lf 139104933028069) (lf 11408850980) (lf 139104933028069) (lf 139104933028069)) (lf 3277173)))) (node (node (node (node (lf 1597575) (lf 3539327) (lf 1597575) (lf 1597575)) (node (lf 57727112241189) (lf 95667980976156) (lf 57727112241189) (lf 57727112241189)) (node (lf 1053962173196812426) (lf 122608834625572) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16577650871) (lf 990889780730806308) (lf 16577650871) (lf 16577650871))) (node (node (lf 15944059559941) (lf 1116985077504344104) (lf 15944059559941) (lf 15944059559941)) (node (lf 11142328850567594819598) (lf 11275075624) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 51133398278171) (lf 1004423675128807474) (lf 51133398278171) (lf 51133398278171)) (node (lf 139104664527069) (lf 1098971775351881770) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14429642887) (lf 105558351282211) (lf 14429642887) (lf 14429642887)) (node (lf 9076653868811560468630) (lf 1135007169977909302) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6778560549) (lf 74770817515528) (lf 6778560549) (lf 6778560549)) (node (lf 3490065) (lf 9002893911361545863218) (lf 3490065) (lf 3490065))) (node (node (lf 270359) (lf 774711497837576208) (lf 270359) (lf 270359)) (node (lf 1564847) (lf 860264503768612872) (lf 1564847) (lf 1564847)) (node (lf 16980484325) (lf 972858889278357524) (lf 16980484325) (lf 16980484325)) (lf 3293515))) (node (node (node (lf 10000343173) (lf 13087014928) (lf 10000343173) (lf 10000343173)) (node (lf 127554691580040) (lf 9298023790048298139676) (lf 127554691580040) (lf 127554691580040)) (node (lf 15906611397) (lf 1004418176765280294) (lf 15906611397) (lf 15906611397)) (node (lf 136905775456473) (lf 1098986069003108388) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 5301739535) (lf 13087637548) (lf 5301739535) (lf 5301739535)) (node (lf 133603213598867) (lf 102266124582956) (lf 133603213598867) (lf 133603213598867)) (node (lf 68725987057693) (lf 107764957872188) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105567) (lf 129754720993336) (lf 2105567) (lf 2105567))) (node (node (lf 828750302433935496) (lf 13087146062) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 16711622839) (lf 117660629778496) (lf 16711622839) (lf 16711622839)) (node (lf 16040911047) (lf 118756383326216) (lf 16040911047) (lf 16040911047)) (node (lf 3309861) (lf 7969903268128231079992) (lf 3309861) (lf 3309861))) (node (node (lf 1237135) (lf 94564442800144) (lf 1237135) (lf 1237135)) (node (lf 680003) (lf 1004411577682149384) (lf 680003) (lf 680003)) (node (lf 1657386792662171752) (lf 7969795161945964691476) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3440993))) (node (node (node (lf 11208417415) (lf 89620667285532) (lf 11208417415) (lf 11208417415)) (node (lf 129205167038635) (lf 7084324435803647606824) (lf 129205167038635) (lf 129205167038635)) (node (lf 120410953375891) (lf 1826876) (lf 120410953375891) (lf 120410953375891)) (node (lf 2056315) (lf 118758396592166) (lf 2056315) (lf 2056315))) (node (node (lf 1204243) (lf 11678277678) (lf 1204243) (lf 1204243)) (node (lf 4094107685) (lf 11543511084) (lf 4094107685) (lf 4094107685)) (node (lf 12987084341976450695200) (lf 1004421477313478724) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067553) (lf 134153572876356) (lf 8658067553) (lf 8658067553))) (node (node (lf 12550627475) (lf 117660831187030) (lf 12550627475) (lf 12550627475)) (node (lf 855786745484361882) (lf 16912449614) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16712016101) (lf 81373255860236) (lf 16712016101) (lf 16712016101)) (node (lf 3391797) (lf 1098997064119550012) (lf 3391797) (lf 3391797))) (node (node (lf 319523) (lf 1135012667535654928) (lf 319523) (lf 319523)) (node (lf 12027664488512300269574) (lf 122604942229516) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16577880275) (lf 9003056024455457079316) (lf 16577880275) (lf 16577880275)) (lf 3195245))) (node (node (node (lf 1138699) (lf 819747502097350696) (lf 1138699) (lf 1138699)) (node (lf 33538124849165) (lf 9297978760649094119464) (lf 33538124849165) (lf 33538124849165)) (node (lf 9076798002144061571270) (lf 15570108511) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16846250171) (lf 9002893904764476096550) (lf 16846250171) (lf 16846250171))) (node (node (lf 1946329107) (lf 1135007172595253302) (lf 1946329107) (lf 1946329107)) (node (lf 30239992635415) (lf 95663954706478) (lf 30239992635415) (lf 30239992635415)) (node (lf 1892515) (lf 1004421478253002834) (lf 1892515) (lf 1892515)) (node (lf 3285391) (lf 129757136912476) (lf 3285391) (lf 3285391))) (node (node (lf 85837127663780156267462668) (lf 138549404860528) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362575901) (lf 16912449648) (lf 4362575901) (lf 4362575901)) (node (lf 15906726059) (lf 107761535320076) (lf 15906726059) (lf 15906726059)) (lf 3473729)) (node (node (lf 88859811084653856798556166) (lf 6420223628153316507676) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1613961) (lf 1004411578487455764) (lf 1613961) (lf 1613961)) (node (lf 136355885498596) (lf 1044928579017981988) (lf 136355885498596) (lf 136355885498596)) (lf 3449251))))) (node (node (node (node (node (lf 548869) (lf 3309947) (lf 548869) (lf 548869)) (node (lf 127005338443943) (lf 92369446043676) (lf 127005338443943) (lf 127005338443943)) (node (lf 1777801) (lf 122606686879780) (lf 1777801) (lf 1777801)) (node (lf 8121147447) (lf 13288128548) (lf 8121147447) (lf 8121147447))) (node (node (lf 5033517067) (lf 107213658636328) (lf 5033517067) (lf 5033517067)) (node (lf 11611226252) (lf 864783492666884136) (lf 11611226252) (lf 11611226252)) (node (lf 1777753) (lf 16376389748) (lf 1777753) (lf 1777753)) (node (lf 68727329366077) (lf 101166478721066) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1237015) (lf 13087752250) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 136351119769646) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1990819) (lf 1062972122102333528) (lf 1990819) (lf 1990819)) (node (lf 3211529) (lf 828760191998033970) (lf 3211529) (lf 3211529))) (node (node (lf 88521223348365) (lf 774704900767711248) (lf 88521223348365) (lf 88521223348365)) (node (lf 4094009373) (lf 138546787516512) (lf 4094009373) (lf 4094009373)) (node (lf 1941613) (lf 129751768203276) (lf 1941613) (lf 1941613)) (lf 3195205))) (node (node (node (lf 872488965) (lf 107213658325008) (lf 872488965) (lf 872488965)) (node (lf 57728185999397) (lf 837755299040804892) (lf 57728185999397) (lf 57728185999397)) (node (lf 15906463941) (lf 129757338239012) (lf 15906463941) (lf 15906463941)) (node (lf 66528306077753) (lf 990893079265738788) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 9887652997285959254020) (lf 819749701120606252) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 855780147877691534) (lf 9150548923247225389096) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 104576584825608357357961242) (lf 122607895019576) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1139548161054703836) (lf 127555295051826) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 12416376969) (lf 12885450816) (lf 12416376969) (lf 12416376969)) (node (lf 35737953558569) (lf 119859250413626) (lf 35737953558569) (lf 35737953558569)) (node (lf 15906676933) (lf 91268592222216) (lf 15906676933) (lf 15906676933)) (node (lf 3473693) (lf 9003056040948131495986) (lf 3473693) (lf 3473693))) (node (node (lf 778263) (lf 11274616848) (lf 778263) (lf 778263)) (node (lf 11806492703664705601568) (lf 1004393985495842824) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7584211051) (lf 97866467393556) (lf 7584211051) (lf 7584211051)) (lf 3162451))) (node (node (node (lf 1543577607) (lf 756694358065217564) (lf 1543577607) (lf 1543577607)) (node (lf 32438747504683) (lf 119857237147676) (lf 32438747504683) (lf 32438747504683)) (node (lf 12322920488879339945998) (lf 12819185706) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 136905641238745) (lf 1044956066809085988) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 5301985295) (lf 94568939520044) (lf 5301985295) (lf 5301985295)) (node (lf 8929061901273685835922) (lf 105564659515436) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138553297944732) (lf 122609640030268) (lf 138553297944732) (lf 138553297944732)) (node (lf 2056383) (lf 14093533244) (lf 2056383) (lf 2056383))) (node (node (lf 972878685320413320) (lf 14362894422) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 1116998273120780456) (lf 138551351017536) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1908841) (lf 7969795155348894924808) (lf 1908841) (lf 1908841)) (node (lf 3424553) (lf 8560262128882793775160) (lf 3424553) (lf 3424553))) (node (node (lf 2214830097) (lf 95663954444304) (lf 2214830097) (lf 2214830097)) (node (lf 1613893) (lf 1062954524547579912) (lf 1613893) (lf 1613893)) (node (lf 7852679251) (lf 882786895388966932) (lf 7852679251) (lf 7852679251)) (lf 3162467))) (node (node (node (lf 22541129293831) (lf 981891931620196380) (lf 22541129293831) (lf 22541129293831)) (node (lf 8633913991695816810658) (lf 774711502401011752) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1089988771729391762) (lf 13557555274) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8255266907) (lf 6789203551122010554406) (lf 8255266907) (lf 8255266907))) (node (node (lf 5570256915) (lf 837769597188259894) (lf 5570256915) (lf 5570256915)) (node (lf 7852204053) (lf 981879283209945132) (lf 7852204053) (lf 7852204053)) (node (lf 942187) (lf 1004413780866187334) (lf 942187) (lf 942187)) (node (lf 8657969249) (lf 129755660517446) (lf 8657969249) (lf 8657969249))) (node (node (lf 1286173) (lf 119859854442586) (lf 1286173) (lf 1286173)) (node (lf 4362575931) (lf 14362214486) (lf 4362575931) (lf 4362575931)) (node (lf 1925227) (lf 990868890009763852) (lf 1925227) (lf 1925227)) (lf 3506487)) (node (node (lf 1466531) (lf 786448) (lf 1466531) (lf 1466531)) (node (lf 1035945575395639430) (lf 1004423672578670604) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 2007157) (lf 91263491948580) (lf 2007157) (lf 2007157)) (lf 3375473)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441021) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486322024707362447522) (lf 6862963500321660567580) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1663051) (lf 122607492284452) (lf 1663051) (lf 1663051)) (node (lf 16712130791) (lf 14764703780) (lf 16712130791) (lf 16712130791))) (node (node (lf 13624254603) (lf 981877088682983464) (lf 13624254603) (lf 13624254603)) (node (lf 129753983303820) (lf 9150449844055423057960) (lf 129753983303820) (lf 129753983303820)) (node (lf 189124053827673) (lf 122607492366386) (lf 189124053827673) (lf 189124053827673)) (node (lf 114852675792889672658288700) (lf 118758665027626) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1237139) (lf 107214866743354) (lf 1237139) (lf 1237139)) (node (lf 135802102669491) (lf 9150449851752004452406) (lf 135802102669491) (lf 135802102669491)) (node (lf 7047258181) (lf 76974940848136) (lf 7047258181) (lf 7047258181)) (node (lf 3178765) (lf 8560118010396182773810) (lf 3178765) (lf 3178765))) (node (node (lf 720662262378037388) (lf 864776894657298448) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 532543) (lf 122606687084582) (lf 532543) (lf 532543)) (node (lf 62129722662957) (lf 972854491232043020) (lf 62129722662957) (lf 62129722662957)) (lf 3342661))) (node (node (node (lf 1409392645) (lf 105564055535632) (lf 1409392645) (lf 1409392645)) (node (lf 10920940896786378440712) (lf 864776895597117468) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 15906463885) (lf 14966636582) (lf 15906463885) (lf 15906463885)) (node (lf 113643749955258445950943320) (lf 107756703416356) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10537246853) (lf 837764093187670060) (lf 10537246853) (lf 10537246853)) (node (lf 8781505959233624260750) (lf 1134999473396383784) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9224371956933029675162) (lf 1004413779926663224) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1007735) (lf 107764488110136) (lf 1007735) (lf 1007735))) (node (node (lf 14563942549) (lf 105564055928896) (lf 14563942549) (lf 14563942549)) (node (lf 8120639529) (lf 9298122885732774887482) (lf 8120639529) (lf 8120639529)) (node (lf 7047274567) (lf 8560036922513145774088) (lf 7047274567) (lf 7047274567)) (node (lf 3408159) (lf 945857082320977976) (lf 3408159) (lf 3408159))) (node (node (lf 1319055) (lf 1134999473395925008) (lf 1319055) (lf 1319055)) (node (lf 140750441922744) (lf 860285394489851912) (lf 140750441922744) (lf 140750441922744)) (node (lf 7449960527) (lf 108861583835156) (lf 7449960527) (lf 7449960527)) (lf 3178841))) (node (node (node (lf 4765048839) (lf 878296495806578716) (lf 4765048839) (lf 4765048839)) (node (lf 58827831894059) (lf 138548935098396) (lf 58827831894059) (lf 58827831894059)) (node (lf 50033618214931) (lf 1062972119015325738) (lf 50033618214931) (lf 50033618214931)) (node (lf 141303956185273) (lf 1099008059235991588) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 9346855575561) (lf 1116999921515298860) (lf 9346855575561) (lf 9346855575561)) (node (lf 7852204083) (lf 9150449846254446313516) (lf 7852204083) (lf 7852204083)) (node (lf 778327) (lf 129755190755388) (lf 778327) (lf 778327)) (node (lf 1958111) (lf 15838576700) (lf 1958111) (lf 1958111))) (node (node (lf 6107144219) (lf 786499) (lf 6107144219) (lf 6107144219)) (node (lf 67623924883483) (lf 1116998268757999680) (lf 67623924883483) (lf 67623924883483)) (node (lf 62129454227497) (lf 972852292208787464) (lf 62129454227497) (lf 62129454227497)) (node (lf 3326251) (lf 9003056044246666379320) (lf 3326251) (lf 3326251))) (node (node (lf 6509830161) (lf 12482723856) (lf 6509830161) (lf 6509830161)) (node (lf 1459221259480481796) (lf 122604942032908) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 8255332403) (lf 9002893894868871446548) (lf 8255332403) (lf 8255332403)) (lf 3342691))) (node (node (node (lf 1188972292462395396) (lf 107212853608476) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1417261) (lf 783718700582027304) (lf 1417261) (lf 1417261)) (node (lf 48934106587207) (lf 14496235583) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980599027) (lf 8560118003799113007142) (lf 16980599027) (lf 16980599027))) (node (node (lf 12013707411) (lf 981884785264377910) (lf 12013707411) (lf 12013707411)) (node (lf 7852040213) (lf 100067235512366) (lf 7852040213) (lf 7852040213)) (node (lf 1925349) (lf 1062972120894373958) (lf 1925349) (lf 1925349)) (node (lf 17249050817) (lf 127557442535506) (lf 17249050817) (lf 17249050817))) (node (node (lf 51129237020685) (lf 10939662432) (lf 51129237020685) (lf 51129237020685)) (node (lf 4094124077) (lf 14630649946) (lf 4094124077) (lf 4094124077)) (node (lf 7449960523) (lf 6272640659568023879692) (lf 7449960523) (lf 7449960523)) (lf 3440955)) (node (node (lf 88255274378863047984037892) (lf 119853210615824) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13356277897) (lf 12819005460) (lf 13356277897) (lf 13356277897)) (node (lf 8121131109) (lf 1044926379994693668) (lf 8121131109) (lf 8121131109)) (lf 3506545)))) (node (node (node (node (lf 1597573) (lf 3408255) (lf 1597573) (lf 1597573)) (node (lf 1384489) (lf 774704905331245084) (lf 1384489) (lf 1384489)) (node (lf 12175328519691862294538) (lf 14965768228) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16577880247) (lf 828760191729549348) (lf 16577880247) (lf 16577880247))) (node (node (lf 7453250302387237781643) (lf 107213658783784) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 61026049810471) (lf 1134999473396236328) (lf 61026049810471) (lf 61026049810471)) (node (lf 1794139) (lf 1004413779524010034) (lf 1794139) (lf 1794139)) (node (lf 139105067245789) (lf 828755793951522858) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12282159251) (lf 1116999922454822970) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651925158) (lf 12214730806) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7315693605) (lf 747672307484622856) (lf 7315693605) (lf 7315693605)) (node (lf 3326221) (lf 972875381952970802) (lf 3326221) (lf 3326221))) (node (node (lf 990878240020267148) (lf 85769423388688) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1581247) (lf 122609103093823) (lf 1581247) (lf 1581247)) (node (lf 16980484331) (lf 801722100888141844) (lf 16980484331) (lf 16980484331)) (lf 3162443))) (node (node (node (lf 4630683653) (lf 117660831105040) (lf 4630683653) (lf 4630683653)) (node (lf 128105521160329) (lf 864776896805077020) (lf 128105521160329) (lf 128105521160329)) (node (lf 1941725) (lf 1004410480183771174) (lf 1941725) (lf 1941725)) (node (lf 136905775554793) (lf 134148203708452) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1140973579) (lf 864785690951942188) (lf 1140973579) (lf 1140973579)) (node (lf 63225878437907) (lf 819749696624312364) (lf 63225878437907) (lf 63225878437907)) (node (lf 68725987057755) (lf 1062972119954849848) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105595) (lf 118759604551736) (lf 2105595) (lf 2105595))) (node (node (lf 12416458889) (lf 10939531342) (lf 12416458889) (lf 12416458889)) (node (lf 136902151184567) (lf 12885540928) (lf 136902151184567) (lf 136902151184567)) (node (lf 16577798375) (lf 101164197019656) (lf 16577798375) (lf 16577798375)) (node (lf 3178789) (lf 1098979471933276216) (lf 3178789) (lf 3178789))) (node (node (lf 1269903) (lf 94563234840592) (lf 1269903) (lf 1269903)) (node (lf 565315) (lf 105012487749640) (lf 565315) (lf 565315)) (node (lf 131407344877742) (lf 129752305074196) (lf 131407344877742) (lf 131407344877742)) (lf 3318163))) (node (node (node (lf 13355786375) (lf 837759151358033948) (lf 13355786375) (lf 13355786375)) (node (lf 96218878664843) (lf 6420241649148895789096) (lf 96218878664843) (lf 96218878664843)) (node (lf 12470512451469747699730) (lf 14966784056) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 9187586568371679461560) (lf 101166210285606) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1224996691971784716) (lf 1135014320024813612) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 3422855189) (lf 1135001672419491884) (lf 3422855189) (lf 3422855189)) (node (lf 53332555800609) (lf 1004411581708681284) (lf 53332555800609) (lf 53332555800609)) (node (lf 2105473) (lf 120959433146436) (lf 2105473) (lf 2105473))) (node (node (lf 10537361547) (lf 16912449571) (lf 10537361547) (lf 10537361547)) (node (lf 102816351084699) (lf 786510) (lf 102816351084699) (lf 102816351084699)) (node (lf 16712016103) (lf 8560280116893024223240) (lf 16712016103) (lf 16712016103)) (node (lf 3506479) (lf 972888576092618812) (lf 3506479) (lf 3506479))) (node (node (lf 1581217) (lf 12885426192) (lf 1581217) (lf 1581217)) (node (lf 1630279) (lf 1004400582834143244) (lf 1630279) (lf 1630279)) (node (lf 16846332147) (lf 8117513229723985657876) (lf 16846332147) (lf 16846332147)) (lf 3342697))) (node (node (node (lf 11342520453) (lf 1135014318951071772) (lf 11342520453) (lf 11342520453)) (node (lf 33538124898317) (lf 100066832859176) (lf 33538124898317) (lf 33538124898317)) (node (lf 48934106488855) (lf 14967079004) (lf 48934106488855) (lf 48934106488855)) (node (lf 16846315739) (lf 990883183661121574) (lf 16846315739) (lf 16846315739))) (node (node (lf 14161436819) (lf 107214598438966) (lf 14161436819) (lf 14161436819)) (node (lf 11363716799950965997588) (lf 864786793483468846) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 1925351) (lf 1004423676739420234) (lf 1925351) (lf 1925351)) (node (lf 3187075) (lf 129756868477016) (lf 3187075) (lf 3187075))) (node (node (lf 85837127537679366701088780) (lf 138549404860512) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 68723570860077) (lf 16643981408) (lf 68723570860077) (lf 68723570860077)) (node (lf 16040960235) (lf 97865930522636) (lf 16040960235) (lf 16040960235)) (lf 3375425)) (node (node (lf 56628540153895) (lf 138546787516432) (lf 56628540153895) (lf 56628540153895)) (node (lf 15637995657) (lf 860288693830090772) (lf 15637995657) (lf 15637995657)) (node (lf 1135043461982863588) (lf 801734195516096548) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3252619)))) (node (node (node (node (lf 1204363) (lf 92369916026920) (lf 1204363) (lf 1204363)) (node (lf 31338833174537) (lf 100066027552796) (lf 31338833174537) (lf 31338833174537)) (node (lf 1663173) (lf 122609103093796) (lf 1663173) (lf 1663173)) (node (lf 2039929) (lf 1044932977064558628) (lf 2039929) (lf 2039929))) (node (node (lf 24740152582149) (lf 1134999473395925027) (lf 24740152582149) (lf 24740152582149)) (node (lf 96218744414351) (lf 11275206696) (lf 96218744414351) (lf 96218744414351)) (node (lf 67626206978123) (lf 1044940128856637490) (lf 67626206978123) (lf 67626206978123)) (node (lf 9445872513900345131228) (lf 101167015591986) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14429905047) (lf 105564055650368) (lf 14429905047) (lf 14429905047)) (node (lf 1515577) (lf 864793388271534138) (lf 1515577) (lf 1515577)) (node (lf 15906709733) (lf 882780298319003656) (lf 15906709733) (lf 15906709733)) (node (lf 3522833) (lf 8117459203021131530290) (lf 3522833) (lf 3522833))) (node (node (lf 270351) (lf 819747494782369808) (lf 270351) (lf 270351)) (node (lf 1581121) (lf 1004379691844468744) (lf 1581121) (lf 1581121)) (node (lf 15906676909) (lf 1044916484390027284) (lf 15906676909) (lf 15906676909)) (lf 3359055))) (node (node (node (lf 10000375941) (lf 10939662352) (lf 10000375941) (lf 10000375941)) (node (lf 1044936279962468488) (lf 10469621788) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 14832672909) (lf 1004421475300212774) (lf 14832672909) (lf 14832672909)) (node (lf 136905775456441) (lf 990900775847247908) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3154239499) (lf 963877534184423468) (lf 3154239499) (lf 3154239499)) (node (lf 837769598262853778) (lf 7896044227642150830124) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16980353243) (lf 122608700391484) (lf 16980353243) (lf 16980353243)) (node (lf 2105535) (lf 134152767569976) (lf 2105535) (lf 2105535))) (node (node (lf 972865490509791368) (lf 136352529055822) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 12953526441) (lf 119859653066816) (lf 12953526441) (lf 12953526441)) (node (lf 16040911015) (lf 120955406614536) (lf 16040911015) (lf 16040911015)) (node (lf 3326245) (lf 7969939296925250109496) (lf 3326245) (lf 3326245))) (node (node (lf 1564823) (lf 1116987273641295888) (lf 1564823) (lf 1564823)) (node (lf 1614019) (lf 1004413776705437704) (lf 1614019) (lf 1614019)) (node (lf 1657395039200723052) (lf 8560090972305744085012) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3473761))) (node (node (node (lf 13355901063) (lf 107212853329948) (lf 13355901063) (lf 13355901063)) (node (lf 102816082649227) (lf 774711500119310376) (lf 102816082649227) (lf 102816082649227)) (node (lf 133605092909203) (lf 13154902084) (lf 133605092909203) (lf 133605092909203)) (node (lf 8389615731) (lf 120957419880486) (lf 8389615731) (lf 8389615731))) (node (node (lf 1543675923) (lf 11677491246) (lf 1543675923) (lf 1543675923)) (node (lf 4094107669) (lf 11543642156) (lf 4094107669) (lf 4094107669)) (node (lf 12987084341976450662432) (lf 1004423676336767044) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 8658067521) (lf 111063962566726) (lf 8658067521) (lf 8658067521))) (node (node (lf 14698111123) (lf 117658683834454) (lf 14698111123) (lf 14698111123)) (node (lf 1126004372998078634) (lf 119853210615886) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 136904835899561) (lf 747674506507878412) (lf 136904835899561) (lf 136904835899561)) (node (lf 3424565) (lf 1098999263142838332) (lf 3424565) (lf 3424565))) (node (node (lf 352291) (lf 638992) (lf 352291) (lf 352291)) (node (lf 12027736546106338197510) (lf 1004411577950584844) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16577880243) (lf 765703198936973348) (lf 16577880243) (lf 16577880243)) (lf 3244397))) (node (node (node (lf 1812045835) (lf 878301994170105896) (lf 1812045835) (lf 1812045835)) (node (lf 59927477723173) (lf 7084387486198430908456) (lf 59927477723173) (lf 59927477723173)) (node (lf 8191327264458147414166) (lf 15571083368) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16846119099) (lf 8560262118987189125158) (lf 16846119099) (lf 16846119099))) (node (node (lf 1243008891726479364) (lf 1135014320695902262) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 65424633258023) (lf 117659421818926) (lf 65424633258023) (lf 65424633258023)) (node (lf 1990891) (lf 1004423677276291154) (lf 1990891) (lf 1990891)) (node (lf 3293443) (lf 134155183489116) (lf 3293443) (lf 3293443))) (node (node (lf 85837127663781805736230924) (lf 138551552344176) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8389140541) (lf 138555109113976) (lf 8389140541) (lf 8389140541)) (node (lf 16040943787) (lf 108861046964236) (lf 16040943787) (lf 16040943787)) (lf 3506497)) (node (node (lf 88859811120682653817520134) (lf 6715371533333206204444) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15638143173) (lf 1004418175557320724) (lf 15638143173) (lf 15638143173)) (node (lf 138554908754148) (lf 11945787428) (lf 138554908754148) (lf 138554908754148)) (lf 3473785))))) (node (node (node (node (node (lf 90119) (lf 3375485) (lf 90119) (lf 90119)) (node (lf 100616656707719) (lf 756690505747988508) (lf 100616656707719) (lf 100616656707719)) (node (lf 1908873) (lf 1564708) (lf 1908873) (lf 1908873)) (node (lf 7986896951) (lf 13556596772) (lf 7986896951) (lf 7986896951))) (node (node (lf 9597722763) (lf 11274616867) (lf 9597722763) (lf 9597722763)) (node (lf 15839109290) (lf 105564391079976) (lf 15839109290) (lf 15839109290)) (node (lf 66526963769431) (lf 860288695843356722) (lf 66526963769431) (lf 66526963769431)) (node (lf 68727329235005) (lf 11408998442) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 3691175955) (lf 963877535123947578) (lf 3691175955) (lf 3691175955)) (node (lf 93696104730989123407757334) (lf 138550143057966) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8929278100447367282850) (lf 1099000919121363032) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227913) (lf 7305739413381651562546) (lf 3227913) (lf 3227913))) (node (node (lf 121506840682645) (lf 783712100156669968) (lf 121506840682645) (lf 121506840682645)) (node (lf 8389107757) (lf 1135043453861691488) (lf 8389107757) (lf 8389107757)) (node (lf 68727060930667) (lf 134149814779916) (lf 68727060930667) (lf 68727060930667)) (lf 3227973))) (node (node (node (lf 1409359877) (lf 94568939094032) (lf 1409359877) (lf 1409359877)) (node (lf 57727112224777) (lf 837755300114546716) (lf 57727112224777) (lf 57727112224777)) (node (lf 13624713357) (lf 134153237332004) (lf 13624713357) (lf 13624713357)) (node (lf 66528305946681) (lf 1044936275599491108) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 95118293049483) (lf 878301994438541356) (lf 95118293049483) (lf 95118293049483)) (node (lf 1071961176664260774) (lf 981877084186689576) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 120410684874907) (lf 882810542673657912) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153060609204256988) (lf 129754318340146) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 14564139159) (lf 13087801408) (lf 14564139159) (lf 14564139159)) (node (lf 66524816023607) (lf 12483035194) (lf 66524816023607) (lf 66524816023607)) (node (lf 16443547845) (lf 6789149491433807593480) (lf 16443547845) (lf 16443547845)) (node (lf 3490077) (lf 882806686598266936) (lf 3490077) (lf 3490077))) (node (node (lf 86441664369572614215221262) (lf 981877083783626768) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 11806492703664705568800) (lf 860280996443275272) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7584211047) (lf 101165002326036) (lf 7584211047) (lf 7584211047)) (lf 3277139))) (node (node (node (lf 2617319431) (lf 756690503801831452) (lf 2617319431) (lf 2617319431)) (node (lf 25841543503883) (lf 10469769244) (lf 25841543503883) (lf 25841543503883)) (node (lf 12322920488879339913230) (lf 14966669354) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 136905641238713) (lf 1098999263142838308) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 11745222795) (lf 107213927219244) (lf 11745222795) (lf 11745222795)) (node (lf 4094107699) (lf 7896071249239915102252) (lf 4094107699) (lf 4094107699)) (node (lf 1826911) (lf 122610042732604) (lf 1826911) (lf 1826911)) (node (lf 2023663) (lf 14496235580) (lf 2023663) (lf 2023663))) (node (node (lf 1269787) (lf 14630469667) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 981890278326222912) (lf 1531963) (lf 1531963)) (node (lf 66528037642343) (lf 9002812823478508863496) (lf 66528037642343) (lf 66528037642343)) (node (lf 3162411) (lf 9002983986652628320312) (lf 3162411) (lf 3162411))) (node (node (lf 4362346525) (lf 12214255632) (lf 4362346525) (lf 4362346525)) (node (lf 178127595151426) (lf 1062972116733624328) (lf 178127595151426) (lf 178127595151426)) (node (lf 7852679219) (lf 972858889278554132) (lf 7852679219) (lf 7852679219)) (lf 3228003))) (node (node (node (lf 22541129293829) (lf 89620667432988) (lf 22541129293829) (lf 22541129293829)) (node (lf 8633859947400709554314) (lf 9150359772062875484200) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1089990970752647314) (lf 14966931530) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8255266875) (lf 801731997163995174) (lf 8255266875) (lf 8255266875))) (node (node (lf 5570453523) (lf 878304194132918326) (lf 5570453523) (lf 5570453523)) (node (lf 4093943829) (lf 1116987273641721900) (lf 4093943829) (lf 4093943829)) (node (lf 876579) (lf 1004418178912763974) (lf 876579) (lf 876579)) (node (lf 8657969217) (lf 118760812511306) (lf 8657969217) (lf 8657969217))) (node (node (lf 51129237069837) (lf 119857707090010) (lf 51129237069837) (lf 51129237069837)) (node (lf 35738222026797) (lf 136353804124246) (lf 35738222026797) (lf 35738222026797)) (node (lf 8255283307) (lf 1044912086343516172) (lf 8255283307) (lf 8255283307)) (lf 3522871)) (node (node (lf 3020234789) (lf 917520) (lf 3020234789) (lf 3020234789)) (node (lf 1630405) (lf 105013292859412) (lf 1630405) (lf 1630405)) (node (lf 8121131123) (lf 891803990382395428) (lf 8121131123) (lf 8121131123)) (lf 3441009)))) (node (node (node (node (lf 1106053) (lf 3539325) (lf 1106053) (lf 1106053)) (node (lf 8486285992611741450374) (lf 7084324429206577840156) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 58829979639883) (lf 105015708942372) (lf 58829979639883) (lf 58829979639883)) (node (lf 16712130775) (lf 15570108452) (lf 16712130775) (lf 16712130775))) (node (node (lf 11476787339) (lf 92365419511843) (lf 11476787339) (lf 11476787339)) (node (lf 15839109260) (lf 9298023796645367906344) (lf 15839109260) (lf 15839109260)) (node (lf 1777879) (lf 882810542271004722) (lf 1777879) (lf 1777879)) (node (lf 114852675792889672121417788) (lf 127554758180906) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1237127) (lf 102265521045562) (lf 1237127) (lf 1237127)) (node (lf 101717107859607) (lf 117659958689846) (lf 101717107859607) (lf 101717107859607)) (node (lf 7047258149) (lf 666607514057605128) (lf 7047258149) (lf 7047258149)) (node (lf 3195149) (lf 8707691962986127622194) (lf 3195149) (lf 3195149))) (node (node (lf 8117288054694580748428) (lf 85767141687312) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 516155) (lf 122607492390962) (lf 516155) (lf 516155)) (node (lf 68727060930605) (lf 990868890009960460) (lf 68727060930605) (lf 68727060930605)) (lf 3162439))) (node (node (node (lf 2483134469) (lf 13086867472) (lf 2483134469) (lf 2483134469)) (node (lf 101716168335497) (lf 105563585773596) (lf 101716168335497) (lf 101716168335497)) (node (lf 1810629) (lf 1004400584578973734) (lf 1810629) (lf 1810629)) (node (lf 113643749955258445950943288) (lf 118753161871396) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 11611119757) (lf 878304193461829676) (lf 11611119757) (lf 11611119757)) (node (lf 1466419) (lf 9298275998224501112872) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029609626) (lf 1004418177973239864) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1007727) (lf 108863999754296) (lf 1007727) (lf 1007727))) (node (node (lf 12416360585) (lf 1116998271643877440) (lf 12416360585) (lf 12416360585)) (node (lf 66524816023593) (lf 9150566947541339553850) (lf 66524816023593) (lf 66524816023593)) (node (lf 7047274535) (lf 9002758780282980319240) (lf 7047274535) (lf 7047274535)) (node (lf 3440927) (lf 972878680487854136) (lf 3440927) (lf 3440927))) (node (node (lf 1564833) (lf 819749693805658128) (lf 1564833) (lf 1564833)) (node (lf 1153027620231119008) (lf 1004400582565707784) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7449731119) (lf 118757188632596) (lf 7449731119) (lf 7449731119)) (lf 3211609))) (node (node (node (lf 9597689991) (lf 878297595318222876) (lf 9597689991) (lf 9597689991)) (node (lf 90068884478223274941366282) (lf 85769423945756) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 63228026183699) (lf 12819251250) (lf 63228026183699) (lf 63228026183699)) (node (lf 9445854497302812360920) (lf 93469628776486) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 18143082815497) (lf 1135001672419213347) (lf 18143082815497) (lf 18143082815497)) (node (lf 4094058533) (lf 9298023798844391161900) (lf 4094058533) (lf 4094058533)) (node (lf 778319) (lf 129757338239036) (lf 778319) (lf 778319)) (node (lf 1958079) (lf 16375513148) (lf 1958079) (lf 1958079))) (node (node (lf 3959644179) (lf 1597536) (lf 3959644179) (lf 3959644179)) (node (lf 94905178124558541550665770) (lf 1135012667536048192) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66528037642281) (lf 990866690986704904) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359023) (lf 972885277557686332) (lf 3359023) (lf 3359023))) (node (node (lf 6510092321) (lf 102261024309264) (lf 6510092321) (lf 6510092321)) (node (lf 1459221259480481796) (lf 860280996711710732) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7718199347) (lf 8117459186528457113620) (lf 7718199347) (lf 7718199347)) (lf 3178857))) (node (node (node (lf 1188972292932182020) (lf 1116982328255512604) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 33538124898341) (lf 9150368779262130241576) (lf 33538124898341) (lf 33538124898341)) (node (lf 65426915254355) (lf 14497079384) (lf 65426915254355) (lf 65426915254355)) (node (lf 16980599019) (lf 8707691956389057855526) (lf 16980599019) (lf 16980599019))) (node (node (lf 14161191059) (lf 100066497658934) (lf 14161191059) (lf 14161191059)) (node (lf 11363464596172407341076) (lf 102266258800686) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 1990885) (lf 1099000917913403462) (lf 1990885) (lf 1990885)) (node (lf 17249018049) (lf 129756465823826) (lf 17249018049) (lf 17249018049))) (node (node (lf 51131384569877) (lf 13087146080) (lf 51131384569877) (lf 51131384569877)) (node (lf 4094124061) (lf 136354072559706) (lf 4094124061) (lf 4094124061)) (node (lf 8255266891) (lf 91268860657676) (lf 8255266891) (lf 8255266891)) (lf 3506491)) (node (node (lf 1368103) (lf 7516979216) (lf 1368103) (lf 1368103)) (node (lf 1777863) (lf 14966489108) (lf 1777863) (lf 1777863)) (node (lf 13724936103172250681444) (lf 1062940778772611108) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3539313)))) (node (node (node (node (lf 1138823) (lf 3473791) (lf 1138823) (lf 1138823)) (node (lf 31338833174565) (lf 9297933718055750565916) (lf 31338833174565) (lf 31338833174565)) (node (lf 15772377291) (lf 107764957872164) (lf 15772377291) (lf 15772377291)) (node (lf 16577781975) (lf 97860561813540) (lf 16577781975) (lf 16577781975))) (node (node (lf 1155085) (lf 92369916395560) (lf 1155085) (lf 1155085)) (node (lf 11142328850567594852390) (lf 117659019165736) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 51133398278219) (lf 1004418177570586674) (lf 51133398278219) (lf 51133398278219)) (node (lf 141304224719085) (lf 972870983906459690) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14429642899) (lf 1135009371618508858) (lf 14429642899) (lf 14429642899)) (node (lf 9076653869361651925142) (lf 136351656640566) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7852564549) (lf 9127100424) (lf 7852564549) (lf 7852564549)) (node (lf 3375377) (lf 990889780730888242) (lf 3375377) (lf 3375377))) (node (node (lf 990879889489035404) (lf 1116978477548142608) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1564859) (lf 122610042732607) (lf 1564859) (lf 1564859)) (node (lf 139104127639725) (lf 81367887282196) (lf 139104127639725) (lf 139104127639725)) (lf 3244363))) (node (node (node (lf 4630814725) (lf 119859854393360) (lf 4630814725) (lf 4630814725)) (node (lf 101166412513416) (lf 864776897878818844) (lf 101166412513416) (lf 101166412513416)) (node (lf 1810573) (lf 1004411579695415334) (lf 1810573) (lf 1810573)) (node (lf 136905775554777) (lf 1044942872669356068) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1140973575) (lf 94568939372588) (lf 1140973575) (lf 1140973575)) (node (lf 102816619585683) (lf 9150404810258172526636) (lf 102816619585683) (lf 102816619585683)) (node (lf 53332555816989) (lf 1098983324787834936) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105591) (lf 120958627840056) (lf 2105591) (lf 2105591))) (node (node (lf 14564139169) (lf 13087014990) (lf 14564139169) (lf 14564139169)) (node (lf 12416639145) (lf 105560633098304) (lf 12416639145) (lf 12416639145)) (node (lf 15638257863) (lf 9127297032) (lf 15638257863) (lf 15638257863)) (node (lf 3195173) (lf 8707755016679445807160) (lf 3195173) (lf 3195173))) (node (node (lf 1564827) (lf 11543085072) (lf 1564827) (lf 1564827)) (node (lf 581699) (lf 122604673794056) (lf 581699) (lf 581699)) (node (lf 62129856946281) (lf 134150351650836) (lf 62129856946281) (lf 62129856946281)) (lf 3375457))) (node (node (node (lf 11208351879) (lf 878304192388087836) (lf 11208351879) (lf 11208351879)) (node (lf 129204361732267) (lf 6715389554328785485864) (lf 129204361732267) (lf 129204361732267)) (node (lf 12470512453668770955282) (lf 1564732) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 9445854497302006923448) (lf 11140562982) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1224996691971784712) (lf 107214061289518) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 7852154917) (lf 117659287601196) (lf 7852154917) (lf 7852154917)) (node (lf 12987084341976450695256) (lf 1004413780731969604) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 8658067577) (lf 127556503011396) (lf 8658067577) (lf 8658067577))) (node (node (lf 12550643867) (lf 16913031292) (lf 12550643867) (lf 12550643867)) (node (lf 138001260109995) (lf 917582) (lf 138001260109995) (lf 138001260109995)) (node (lf 136904835915945) (lf 9003056017858387312648) (lf 136904835915945) (lf 136904835915945)) (node (lf 3522863) (lf 1044953867785797692) (lf 3522863) (lf 3522863))) (node (node (lf 1335331) (lf 105559559241744) (lf 1335331) (lf 1335331)) (node (lf 47834057990151) (lf 860288693293219852) (lf 47834057990151) (lf 47834057990151)) (node (lf 16443662547) (lf 8117540251321749930004) (lf 16443662547) (lf 16443662547)) (lf 3506539))) (node (node (node (lf 1122437) (lf 774711505823563816) (lf 1122437) (lf 1122437)) (node (lf 59927477723179) (lf 819747497601056808) (lf 59927477723179) (lf 59927477723179)) (node (lf 65426781003847) (lf 15570108479) (lf 65426781003847) (lf 65426781003847)) (node (lf 16846315707) (lf 1044926379994873894) (lf 16846315707) (lf 16846315707))) (node (node (lf 7748434236364146507923) (lf 1116992774085738550) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 9298023799943902789678) (lf 1499191) (lf 1499191)) (node (lf 1990887) (lf 1062972121162809418) (lf 1990887) (lf 1990887)) (node (lf 3219847) (lf 134154915053656) (lf 3219847) (lf 3219847))) (node (node (lf 85837127663781805736280084) (lf 138551552344160) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723570860061) (lf 16912449632) (lf 68723570860061) (lf 68723570860061)) (node (lf 16846266603) (lf 101164465455116) (lf 16846266603) (lf 16846266603)) (lf 3408193)) (node (node (lf 30239724199943) (lf 1135043453861691408) (lf 30239724199943) (lf 30239724199943)) (node (lf 1777861) (lf 1004403881905946644) (lf 1777861) (lf 1777861)) (node (lf 1135043461982863588) (lf 93462515236900) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3375481)))) (node (node (node (node (lf 1597579) (lf 89620666875920) (lf 1597579) (lf 1597579)) (node (lf 57728185999399) (lf 819740901605031964) (lf 57728185999399) (lf 57728185999399)) (node (lf 1810635) (lf 122609640030244) (lf 1810635) (lf 1810635)) (node (lf 66528440295513) (lf 1098976173398310948) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 24740957921293) (lf 1134999476013858856) (lf 24740957921293) (lf 24740957921293)) (node (lf 131403384971431) (lf 136350717116456) (lf 131403384971431) (lf 131403384971431)) (node (lf 51133398212635) (lf 1062972119552196658) (lf 51133398212635) (lf 51133398212635)) (node (lf 1153060609606975724) (lf 11945869362) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10134659209) (lf 105558351306816) (lf 10134659209) (lf 10134659209)) (node (lf 4362543159) (lf 105565599039546) (lf 4362543159) (lf 4362543159)) (node (lf 16443580645) (lf 972852292208590856) (lf 16443580645) (lf 16443580645)) (node (lf 3227925) (lf 8117513246216660074546) (lf 3227925) (lf 3227925))) (node (node (lf 221207) (lf 837761893560287248) (lf 221207) (lf 221207)) (node (lf 11806208975238779568160) (lf 1004384089891045384) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16980484269) (lf 1098959680723779604) (lf 16980484269) (lf 16980484269)) (lf 3457359))) (node (node (node (lf 13221666949) (lf 13087146000) (lf 13221666949) (lf 13221666949)) (node (lf 1044936279962468488) (lf 85768350056476) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 15906414733) (lf 1004423674323501094) (lf 15906414733) (lf 15906414733)) (node (lf 141303956283625) (lf 990907372917112868) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 5301723147) (lf 981879287706239020) (lf 5301723147) (lf 5301723147)) (node (lf 1089973376620322978) (lf 9150422824656682041388) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 14832853149) (lf 108864469516348) (lf 14832853149) (lf 14832853149)) (node (lf 2056439) (lf 13153894460) (lf 2056439) (lf 2056439))) (node (node (lf 972878685320429716) (lf 138551552344142) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 136902151184553) (lf 12885688384) (lf 136902151184553) (lf 136902151184553)) (node (lf 16577781959) (lf 127552476479496) (lf 16577781959) (lf 16577781959)) (node (lf 3162407) (lf 8707809059874974351416) (lf 3162407) (lf 3162407))) (node (node (lf 1826967) (lf 1135001672419213328) (lf 1826967) (lf 1826967)) (node (lf 1630403) (lf 1004418174752014344) (lf 1630403) (lf 1630403)) (node (lf 1657395039200723048) (lf 9002812830075578630164) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3490145))) (node (node (node (lf 13356032135) (lf 10469269532) (lf 13356032135) (lf 13356032135)) (node (lf 129205167055019) (lf 94569274638376) (lf 129205167055019) (lf 129205167055019)) (node (lf 133605361344659) (lf 14966882372) (lf 133605361344659) (lf 133605361344659)) (node (lf 8389615707) (lf 127554489745446) (lf 8389615707) (lf 8389615707))) (node (node (lf 3422724115) (lf 13087653934) (lf 3422724115) (lf 3422724115)) (node (lf 7852236857) (lf 136350985551916) (lf 7852236857) (lf 7852236857)) (node (lf 843877) (lf 1062972120760156228) (lf 843877) (lf 843877)) (node (lf 8658034801) (lf 118760544075846) (lf 8658034801) (lf 8658034801))) (node (node (lf 12550627467) (lf 117660831318102) (lf 12550627467) (lf 12550627467)) (node (lf 1126004372998078618) (lf 1135043453861691470) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15638241449) (lf 9395535884) (lf 15638241449) (lf 15638241449)) (node (lf 3359031) (lf 1099005860212703292) (lf 3359031) (lf 3359031))) (node (node (lf 417827) (lf 6443089936) (lf 417827) (lf 417827)) (node (lf 12027736550504384708614) (lf 1004413776973873164) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16846315731) (lf 11140382756) (lf 16846315731) (lf 16846315731)) (lf 3309933))) (node (node (node (lf 2885787659) (lf 837761900606865448) (lf 2885787659) (lf 2885787659)) (node (lf 59926403915789) (lf 102265856147496) (lf 59926403915789) (lf 59926403915789)) (node (lf 9076798002144061571222) (lf 15839256684) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2072701) (lf 8560280133385698639910) (lf 2072701) (lf 2072701))) (node (node (lf 10537312403) (lf 864793393975787578) (lf 10537312403) (lf 10537312403)) (node (lf 65424633258007) (lf 119858445107246) (lf 65424633258007) (lf 65424633258007)) (node (lf 1925315) (lf 1062972121699680338) (lf 1925315) (lf 1925315)) (node (lf 3318163) (lf 129757942218856) (lf 3318163) (lf 3318163))) (node (node (lf 86322065875085) (lf 1135043456478969976) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738221912093) (lf 119854284406874) (lf 35738221912093) (lf 35738221912093)) (node (lf 16846250155) (lf 118756651761676) (lf 16846250155) (lf 16846250155)) (lf 3522881)) (node (node (lf 88859811120685952352403462) (lf 6862945485923151052828) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14564237449) (lf 1004421474092253204) (lf 14564237449) (lf 14564237449)) (node (lf 138555110105316) (lf 12348489764) (lf 138555110105316) (lf 138555110105316)) (lf 3539321))))) (node (node (node (node (node (lf 155655) (lf 3391869) (lf 155655) (lf 155655)) (node (lf 100617059360903) (lf 9150341751067296202780) (lf 100617059360903) (lf 100617059360903)) (node (lf 15638143113) (lf 1826852) (lf 15638143113) (lf 15638143113)) (node (lf 7986667575) (lf 14093533220) (lf 7986667575) (lf 7986667575))) (node (node (lf 10403029131) (lf 11274838056) (lf 10403029131) (lf 10403029131)) (node (lf 129753983303820) (lf 7896071247040891846696) (lf 129753983303820) (lf 129753983303820)) (node (lf 189122443157590) (lf 1004403883919212594) (lf 189122443157590) (lf 189122443157590)) (node (lf 68726792364093) (lf 107763548586026) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 5838659603) (lf 981891933633462330) (lf 5838659603) (lf 5838659603)) (node (lf 101717107957927) (lf 1135002771931267118) (lf 101717107957927) (lf 101717107957927)) (node (lf 7315726437) (lf 5460866824533992112136) (lf 7315726437) (lf 7315726437)) (node (lf 3293449) (lf 7748461271151486107698) (lf 3293449) (lf 3293449))) (node (node (lf 121506840682637) (lf 819740897712504848) (lf 121506840682637) (lf 121506840682637)) (node (lf 8389107741) (lf 1135043453861691504) (lf 8389107741) (lf 8389107741)) (node (lf 62129722712109) (lf 6789203536828359393292) (lf 62129722712109) (lf 62129722712109)) (lf 3260741))) (node (node (node (lf 2483101701) (lf 107214061027344) (lf 2483101701) (lf 2483101701)) (node (lf 57728185999369) (lf 9150422815860589019164) (lf 57728185999369) (lf 57728185999369)) (node (lf 15906611403) (lf 134155384815652) (lf 15906611403) (lf 15906611403)) (node (lf 70926621024345) (lf 1062950674377408548) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 10537246859) (lf 837764092583575587) (lf 10537246859) (lf 10537246859)) (node (lf 1071961176664260750) (lf 92366493712424) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9224371956933029675210) (lf 1004410481391730744) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056891) (lf 134152364916786) (lf 1056891) (lf 1056891))) (node (node (lf 10805747849) (lf 963875884313002048) (lf 10805747849) (lf 10805747849)) (node (lf 4362543145) (lf 12483166266) (lf 4362543145) (lf 4362543145)) (node (lf 1892455) (lf 747672308961034248) (lf 1892455) (lf 1892455)) (node (lf 3522845) (lf 891813885987225656) (lf 3522845) (lf 3522845))) (node (node (lf 1319067) (lf 92365419511824) (lf 1319067) (lf 1319067)) (node (lf 141300197695649) (lf 12818907144) (lf 141300197695649) (lf 141300197695649)) (node (lf 7584211023) (lf 9932603412) (lf 7584211023) (lf 7584211023)) (lf 3342675))) (node (node (node (lf 4764803079) (lf 878294296783290396) (lf 4764803079) (lf 4764803079)) (node (lf 58827026571307) (lf 10469900316) (lf 58827026571307) (lf 58827026571307)) (node (lf 1728595) (lf 860285396771553322) (lf 1728595) (lf 1728595)) (node (lf 136905641107641) (lf 1062977062656868388) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 11745222791) (lf 94568939651116) (lf 11745222791) (lf 11745222791)) (node (lf 3825623077) (lf 864785692898099244) (lf 3825623077) (lf 3825623077)) (node (lf 794719) (lf 122610311200828) (lf 794719) (lf 794719)) (node (lf 2023647) (lf 14764703804) (lf 2023647) (lf 2023647))) (node (node (lf 1946378259) (lf 14631329882) (lf 1946378259) (lf 1946378259)) (node (lf 32439015923739) (lf 9298140903429819285568) (lf 32439015923739) (lf 32439015923739)) (node (lf 62129454243881) (lf 828737102253850632) (lf 62129454243881) (lf 62129454243881)) (node (lf 3244331) (lf 9003002001051137835064) (lf 3244331) (lf 3244331))) (node (node (lf 6509830173) (lf 963870381587218448) (lf 6509830173) (lf 6509830173)) (node (lf 178125514752004) (lf 1098983321566609416) (lf 178125514752004) (lf 178125514752004)) (node (lf 7986896947) (lf 990873288056471572) (lf 7986896947) (lf 7986896947)) (lf 3260771))) (node (node (node (lf 1188959098322862084) (lf 107212853477404) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 8633913990596238000266) (lf 9297933724652820332584) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8929206034056095482002) (lf 14094426194) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8255135803) (lf 828753594928267302) (lf 8255135803) (lf 8255135803))) (node (node (lf 10134659219) (lf 864791194952532022) (lf 10134659219) (lf 10134659219)) (node (lf 7852236837) (lf 1135001672419639340) (lf 7852236837) (lf 7852236837)) (node (lf 106994141370981130044981282) (lf 1004421477447696454) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8657838145) (lf 127556905664586) (lf 8657838145) (lf 8657838145))) (node (node (lf 51129505521677) (lf 1135026963804553306) (lf 51129505521677) (lf 51129505521677)) (node (lf 35738222026781) (lf 138552827412566) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315742795) (lf 1062926485121433612) (lf 7315742795) (lf 7315742795)) (lf 3359035)) (node (node (lf 6778331173) (lf 16643981328) (lf 6778331173) (lf 6778331173)) (node (lf 14564253893) (lf 122605478903828) (lf 14564253893) (lf 14564253893)) (node (lf 8389566579) (lf 972868784883023908) (lf 8389566579) (lf 8389566579)) (lf 3457393)))) (node (node (node (node (lf 1138821) (lf 3359103) (lf 1138821) (lf 1138821)) (node (lf 8486322021408760414342) (lf 94568469331996) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12175256455500754599946) (lf 122607894986788) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16712130743) (lf 15838576676) (lf 16712130743) (lf 16712130743))) (node (node (lf 11476885643) (lf 92369916264488) (lf 11476885643) (lf 11476885643)) (node (lf 1433647) (lf 11274928168) (lf 1433647) (lf 1433647)) (node (lf 16711885015) (lf 1004410480989077554) (lf 16711885015) (lf 16711885015)) (node (lf 114852675792886373586534460) (lf 129753781469226) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1499287) (lf 107214866874426) (lf 1499287) (lf 1499287)) (node (lf 135801968418983) (lf 119858981978166) (lf 135801968418983) (lf 135801968418983)) (node (lf 7852630117) (lf 81372987424776) (lf 7852630117) (lf 7852630117)) (node (lf 3244301) (lf 9002839868166017318962) (lf 3244301) (lf 3244301))) (node (node (lf 990879889489084564) (lf 10469212176) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 516151) (lf 14965792828) (lf 516151) (lf 516151)) (node (lf 13429734148749317144620) (lf 8707908114877520871436) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3260743))) (node (node (node (lf 4630618117) (lf 1335312) (lf 4630618117) (lf 4630618117)) (node (lf 128105521160359) (lf 7896071240443822080028) (lf 128105521160359) (lf 128105521160359)) (node (lf 1941701) (lf 1004403883113906214) (lf 1941701) (lf 1941701)) (node (lf 113643749955258445950812216) (lf 120952453562404) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 774704907278172292) (lf 864785690750451747) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3959873587) (lf 95669054717996) (lf 3959873587) (lf 3959873587)) (node (lf 9224371956382669815962) (lf 1004421476508172344) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 974959) (lf 111063023042616) (lf 974959) (lf 974959))) (node (node (lf 14563844233) (lf 1135012670153392192) (lf 14563844233) (lf 14563844233)) (node (lf 106115288719529) (lf 1135009369001033786) (lf 106115288719529) (lf 106115288719529)) (node (lf 6912794663) (lf 93467615510536) (lf 6912794663) (lf 6912794663)) (node (lf 3490079) (lf 990893079265771576) (lf 3490079) (lf 3490079))) (node (node (lf 1826977) (lf 837764092583575568) (lf 1826977) (lf 1826977)) (node (lf 140750441922720) (lf 860288693024784392) (lf 140750441922720) (lf 140750441922720)) (node (lf 16040943791) (lf 120956211920916) (lf 16040943791) (lf 16040943791)) (lf 3277145))) (node (node (node (lf 10134560903) (lf 819744752848519196) (lf 10134560903) (lf 10134560903)) (node (lf 90068884532266470469812234) (lf 1116978477548699676) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12470512453668972421186) (lf 14966734898) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 9445854497302812360888) (lf 765703200144965670) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10035172900632860393480) (lf 1135001675037114412) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 4094058517) (lf 11543363628) (lf 4094058517) (lf 4094058517)) (node (lf 1827035) (lf 134155384815676) (lf 1827035) (lf 1827035)) (node (lf 1827007) (lf 108864805060676) (lf 1827007) (lf 1827007))) (node (node (lf 6107389979) (lf 1597552) (lf 6107389979) (lf 6107389979)) (node (lf 94905178124558541550665754) (lf 14362001486) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 13282160193960349040680) (lf 1044909887320457224) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3440943) (lf 990899676335603772) (lf 3440943) (lf 3440943))) (node (node (lf 1319069) (lf 1135009369000722448) (lf 1319069) (lf 1319069)) (node (lf 1876165) (lf 12818939916) (lf 1876165) (lf 1876165)) (node (lf 111830139851395719213236274) (lf 7969903248337021779988) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 3211625))) (node (node (node (lf 11342520455) (lf 1116999920441557020) (lf 11342520455) (lf 11342520455)) (node (lf 24741897609229) (lf 9297942731852075089960) (lf 24741897609229) (lf 24741897609229)) (node (lf 48934106587159) (lf 14496292952) (lf 48934106587159) (lf 48934106587159)) (node (lf 16980599003) (lf 9002839861568947552294) (lf 16980599003) (lf 16980599003))) (node (node (lf 12013723795) (lf 107214598307894) (lf 12013723795) (lf 12013723795)) (node (lf 11363716799950966112292) (lf 864786791201767470) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 1876163) (lf 1004418179181199434) (lf 1876163) (lf 1876163)) (node (lf 141304157634752) (lf 120960775323736) (lf 141304157634752) (lf 141304157634752))) (node (node (lf 51131384569869) (lf 136350381572192) (lf 51131384569869) (lf 51131384569869)) (node (lf 8389107771) (lf 138553095848026) (lf 8389107771) (lf 8389107771)) (node (lf 7181262891) (lf 93467883945996) (lf 7181262891) (lf 7181262891)) (lf 3522875)) (node (node (lf 30239724216359) (lf 136347495694352) (lf 30239724216359) (lf 30239724216359)) (node (lf 1908935) (lf 860285395295158292) (lf 1908935) (lf 1908935)) (node (lf 139104933028083) (lf 1098969576328445988) (lf 139104933028083) (lf 139104933028083)) (lf 3391859)))) (node (node (node (node (lf 1204359) (lf 3506559) (lf 1204359) (lf 1204359)) (node (lf 22542605918217) (lf 783712102304301084) (lf 22542605918217) (lf 22542605918217)) (node (lf 14698504331) (lf 122608700391460) (lf 14698504331) (lf 14698504331)) (node (lf 16577781943) (lf 972875381952888868) (lf 16577781943) (lf 16577781943))) (node (node (lf 15944059559947) (lf 107213658914856) (lf 15944059559947) (lf 15944059559947)) (node (lf 11142328850567594852366) (lf 119858042454056) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 67626206978131) (lf 1004421476105519154) (lf 67626206978131) (lf 67626206978131)) (node (lf 141304224719069) (lf 990885382684377130) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12282159239) (lf 1135014320964337722) (lf 12282159239) (lf 12282159239)) (node (lf 9076653869361651826838) (lf 1135007169977778230) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7852564517) (lf 828737101985251336) (lf 7852564517) (lf 7852564517)) (node (lf 3457297) (lf 1098976173398392882) (lf 3457297) (lf 3457297))) (node (node (lf 270363) (lf 1134992876326060048) (lf 270363) (lf 270363)) (node (lf 1564855) (lf 134155384815679) (lf 1564855) (lf 1564855)) (node (lf 15906726061) (lf 882786895388770324) (lf 15906726061) (lf 15906726061)) (lf 3260747))) (node (node (node (lf 9463472261) (lf 10939531280) (lf 9463472261) (lf 9463472261)) (node (lf 127555698237606) (lf 9150449837458353291292) (lf 127555698237606) (lf 127555698237606)) (node (lf 1941645) (lf 1004413778718703654) (lf 1941645) (lf 1941645)) (node (lf 136905775554745) (lf 1062957271447273508) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 3154255887) (lf 107213927071788) (lf 3154255887) (lf 3154255887)) (node (lf 133603213631667) (lf 7084387488397454164012) (lf 133603213631667) (lf 133603213631667)) (node (lf 68725718605853) (lf 1099000916973879352) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105583) (lf 127555697705016) (lf 2105583) (lf 2105583))) (node (node (lf 14564139145) (lf 10939662414) (lf 14564139145) (lf 14564139145)) (node (lf 136901614297257) (lf 1135012667535769664) (lf 136901614297257) (lf 136901614297257)) (node (lf 15638257831) (lf 107761266884616) (lf 15638257831) (lf 15638257831)) (node (lf 3227941) (lf 9002902921859335503928) (lf 3227941) (lf 3227941))) (node (node (lf 1826971) (lf 963864884028997648) (lf 1826971) (lf 1826971)) (node (lf 614467) (lf 882810539452432392) (lf 614467) (lf 614467)) (node (lf 13577380161132323242088) (lf 801722101559345172) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3408225))) (node (node (node (lf 13355835527) (lf 864780749122306076) (lf 13355835527) (lf 13355835527)) (node (lf 102815948431499) (lf 6862963506918730334248) (lf 102815948431499) (lf 102815948431499)) (node (lf 133605361377491) (lf 778300) (lf 133605361377491) (lf 133605361377491)) (node (lf 9445854496202495295672) (lf 107763280150566) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1224996691971768328) (lf 11677319203) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 7852154901) (lf 119858310889516) (lf 7852154901) (lf 7852154901)) (node (lf 106390194929471084095537184) (lf 1004418178778546244) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8658067569) (lf 129755526299716) (lf 8658067569) (lf 8658067569))) (node (node (lf 14698127515) (lf 981902379597906006) (lf 14698127515) (lf 14698127515)) (node (lf 138001260109979) (lf 16643981390) (lf 138001260109979) (lf 138001260109979)) (node (lf 15638257833) (lf 666609713080860684) (lf 15638257833) (lf 15638257833)) (node (lf 3375413) (lf 1062968266563715132) (lf 3375413) (lf 3375413))) (node (node (lf 303139) (lf 105560632983568) (lf 303139) (lf 303139)) (node (lf 12027736550504854511682) (lf 1004403881369075724) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16443662515) (lf 9002983966861419020308) (lf 16443662515) (lf 16443662515)) (lf 3178861))) (node (node (node (lf 1384585) (lf 878296496611885096) (lf 1384585) (lf 1384585)) (node (lf 59926403964941) (lf 9150404808059149271080) (lf 59926403964941) (lf 59926403964941)) (node (lf 103367511432038939215052822) (lf 15570821224) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16846250203) (lf 1098969576328626214) (lf 16846250203) (lf 16846250203))) (node (node (lf 1220629) (lf 1116999922186387510) (lf 1220629) (lf 1220629)) (node (lf 31339772796967) (lf 11677581358) (lf 31339772796967) (lf 31339772796967)) (node (lf 1892547) (lf 1099000918181838922) (lf 1892547) (lf 1892547)) (node (lf 3252619) (lf 127558113624156) (lf 3252619) (lf 3252619))) (node (node (lf 85837127663781805736280076) (lf 136352529055856) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4362575917) (lf 16643981424) (lf 4362575917) (lf 4362575917)) (node (lf 15906726091) (lf 9395732492) (lf 15906726091) (lf 15906726091)) (lf 3440961)) (node (node (lf 56628540203047) (lf 6346436651858344083484) (lf 56628540203047) (lf 56628540203047)) (node (lf 1908933) (lf 122605479100436) (lf 1908933) (lf 1908933)) (node (lf 138555110105330) (lf 990885382684229668) (lf 138555110105330) (lf 138555110105330)) (lf 3424633)))) (node (node (node (node (lf 1597587) (lf 107212852920336) (lf 1597587) (lf 1597587)) (node (lf 57727112241161) (lf 7084387479601361141788) (lf 57727112241161) (lf 57727112241161)) (node (lf 1941707) (lf 122610042732580) (lf 1941707) (lf 1941707)) (node (lf 66528440295481) (lf 101159096746020) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 9887580933094851559428) (lf 1134999473396146216) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 131403384971407) (lf 138549740404776) (lf 131403384971407) (lf 131403384971407)) (node (lf 67626072694859) (lf 1099000916571226162) (lf 67626072694859) (lf 67626072694859)) (node (lf 1153060609606975708) (lf 107764085456946) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12416376981) (lf 12885426211) (lf 12416376981) (lf 12416376981)) (node (lf 3825655849) (lf 864793390553235514) (lf 3825655849) (lf 3825655849)) (node (lf 15638241477) (lf 990866690986508296) (lf 15638241477) (lf 15638241477)) (node (lf 3326229) (lf 9002983983354093436978) (lf 3326229) (lf 3326229))) (node (node (lf 221199) (lf 864783491727163408) (lf 221199) (lf 221199)) (node (lf 11806492703664705601592) (lf 105012487553032) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1135037413930598572) (lf 91269397528596) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3490127))) (node (node (node (lf 1105927) (lf 136352529055760) (lf 1105927) (lf 1105927)) (node (lf 127555698237576) (lf 1116978477548552220) (lf 127555698237576) (lf 127555698237576)) (node (lf 1062970471896088716) (lf 1062972118746890278) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 141303956283609) (lf 990910671452045348) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 3154239495) (lf 981879282807103532) (lf 3154239495) (lf 3154239495)) (node (lf 1089971177395601554) (lf 9297996777246626889772) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 139103053766813) (lf 122608834625596) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056431) (lf 13288128572) (lf 2056431) (lf 2056431))) (node (node (lf 972878684649324680) (lf 14362001443) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 16711688377) (lf 12885819456) (lf 16711688377) (lf 16711688377)) (node (lf 16577781927) (lf 129751499767816) (lf 16577781927) (lf 16577781927)) (node (lf 3227943) (lf 9002956965054864048184) (lf 3227943) (lf 3227943))) (node (node (lf 8191210140627507527822) (lf 864786790262095888) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1663171) (lf 1004421473286946824) (lf 1663171) (lf 1663171)) (node (lf 1657395039200706664) (lf 828743699323617300) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3514795))) (node (node (node (lf 7305658333200028598407) (lf 10469531676) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 129205167022219) (lf 7895981175048344272936) (lf 129205167022219) (lf 129205167022219)) (node (lf 1089990970954113218) (lf 13289119814) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8389615675) (lf 129753513033766) (lf 8389615675) (lf 8389615675))) (node (node (lf 5570207763) (lf 107214061436974) (lf 5570207763) (lf 5570207763)) (node (lf 3825508373) (lf 138550008840236) (lf 3825508373) (lf 3825508373)) (node (lf 876647) (lf 1098986074036666436) (lf 876647) (lf 876647)) (node (lf 8658034785) (lf 120959567364166) (lf 8658034785) (lf 8658034785))) (node (node (lf 14698111115) (lf 1117010368419266646) (lf 14698111115) (lf 14698111115)) (node (lf 1126004372998013082) (lf 119861129461846) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16712016041) (lf 801717702841630732) (lf 16712016041) (lf 16712016041)) (node (lf 3408183) (lf 8707908145663846449220) (lf 3408183) (lf 3408183))) (node (node (lf 1368227) (lf 14362001424) (lf 1368227) (lf 1368227)) (node (lf 15503909063) (lf 1004418175020449804) (lf 15503909063) (lf 15503909063)) (node (lf 16846315699) (lf 801731996492808228) (lf 16846315699) (lf 16846315699)) (lf 3342701))) (node (node (node (lf 5033271307) (lf 878304193193394216) (lf 5033271307) (lf 5033271307)) (node (lf 59927477723149) (lf 837761896110571560) (lf 59927477723149) (lf 59927477723149)) (node (lf 9076798002144061472918) (lf 15839518828) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727732019293) (lf 8707908129171172032550) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10537312389) (lf 102265520767034) (lf 10537312389) (lf 10537312389)) (node (lf 93694038668630720082395158) (lf 11677728814) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1925283) (lf 1099000918718709842) (lf 1925283) (lf 1925283)) (node (lf 3326211) (lf 134155988795496) (lf 3326211) (lf 3326211))) (node (node (lf 121506572230805) (lf 1135043458626453624) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723839311917) (lf 1135026961187078234) (lf 68723839311917) (lf 68723839311917)) (node (lf 15772246187) (lf 120955675049996) (lf 15772246187) (lf 15772246187)) (lf 3547567)) (node (node (lf 100617059377319) (lf 7084306414808068325404) (lf 100617059377319) (lf 100617059377319)) (node (lf 15637979273) (lf 1062972117538930708) (lf 15637979273) (lf 15637979273)) (node (lf 2023543) (lf 491556) (lf 2023543) (lf 2023543)) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p26471 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3142fe4f83872a3e0a161c1e305850af60f182bc8583078c160426983c209a21f1c3bd07c511961e0846488f3134423c447b89a211ea1d5c39307550ea61c983a8895f133c25744ab899e12aa254c4cf095112b626784aca0bf0ef482f505b8672416a82cc48d20b1117e1e0845ea01b07448064fb789a23eda7e9c1e31fa53ef61cb8fbc861b077c18650718a3a17d2153c209041e14ec153506f8e7e083c29b84088e571cac0d2506d81da039c8098ffca0d700cc1e550698a3a1584833c4f50be91d0e3fc8742a08b0444822813a8ec31fe43b0506582aa062a831c1d1075d41860e983ae8caf014432b42a18da20a840df505f80ba15041f1505d818e031401043cb87660f2a82dc3970c1e043c18a4daf898e1b9c26b4d7f9b5e3b1c0b48d7e88c70f0423150598222411a82bc14902e941560e387c102ea1c9e3bf8726a0a719c41ad44db898e136a828c397021e0c42827c7b90fef1fe43fb504d8a6e1582825c6b50d7a1a6a231c5e108c541260a980a50315411e268861507be11fa822c4d10e7e40e430a847e88c703cc231435d872a0d72821c1a7036204e23a5c7710e9541060d781bd027140fe81a903d839e06c40c7503b81da119281cc051041d117e26784d108bd14fe29f853b0da140de128835aa06b073c09c503384fe3572818c3c101da118a817c67106b90eb637583aca05b14ac023855100d640ae3e887078f661c1a7d3c1df0a6e082a3a6cfa70e9940a605b829886bf0e541af5027872a19c41af502582aa0642811c6d50bd21a2a154c399055140861c981d10751407e2858550a03b16c42d78504891311ac24443c787660f1a80dc1db00fa093a1e6c277079940661f18408a02f142c1e550158d7a1acc32a5013822211f21e4c02f079140460d381b102751d161ca85d30bae0d6a1e6c5110ad20ecc0ed807d005e093c3a283cc8f131ecc3c44f85834e06c40a047c583c60434077820f09ea0afa3a3c78b0e3f1dc438f473f8a823e1238bc6eb0d4118160e586e3098e16a41c880b7068a1ed43dd88110fd21ca43a6880f0e2e1f9c807829901a603542dd85bd048214b4022807d004615a4283824f0e921d1c3d987f30df61f1439f800b09ce07ec0828605034a1ac40a2865906bd403e2d48391016e0a5a806c6eb075d0e8e36c838b039a0dfc1d1500b8b5216342dd50098db60e82803c4c70dc613621e4c511079140167f486e90da1400e1de84d107c53d8631d864b0da138e6041824c8287050c28b85131ec1050e71b850f1c7104fe09f81a902854006079846686070e3c18147038e061e0a7eec38b1fb93ffe01483c89ffb0ef402b83e29ff70c1c7c24ff98ee63fde408874c82e7131c26c81731feb1edc7f9c8090e413fc60e98fef822205027f6c6e3098e169c22285bd1fd73e9c3cd4fe98cda19ac282420d83be08327c2c1df1f090ec61c983b09fcf147432285609fcb16a42de4fe38b5207bc14c4fe1898e07347ee84d91fbf1dec3dec7bf0f793f760e683a49fb700ec07380209fb3043c0e9833102813f5e333814f069d3f5626783950cf61b427e9c5e101e60afa0cac5d10a0a182c2fc41938326069c0ca4fc989ce3f242c84fd18a5e012c1ee4fcf8e6a1c0e40087028caf017420446538cae1ad43294fcd9f761cda3edc22503d51bde37b87db0b1d3f2e37987809f931f5c3ff87c29f8f074c09e4fc5839e04f27e1c0af02fa060c0df4fc1879216447dfc7851f771fcc3ed47459f761d127dec61902360c523c9c7931f771ffc3c04fb9824e04740df4fb78c32046c23e4fb5838e069426b872910221ed27d9c7930ffe1c2a7d8c6330c7a1b427d7c1ab03520aa436283169f5b19bc2554649811202ba31cc6390c921b42186c537045e0c3402c820e9f5704a408f81be9f47159c2c84f9f8a0a16cc2e986d081cf03a407381be8e7b15447d1873c8d4b0e6415346a38d461acc3524f7783c63dda001c00300023e7a3c8c7b30f211e663cc87449f531ac42de880f1f4f20443f1478d8ffe1e4a379c6f30f193e963c68fa38ffe1f323e7c7ff0e891e9608881be8df31be43d246f58dea1f3a7d0c55109c217b27cfc56708213e7637e87489f3716447ccc7930f331ffc3eb42a387320a8a37ec6fd0f313e5e3ff873c9f2b1fcc3a34f938a5a15427c8c0ed02013e3e3dd8f8d8fd21c5a7c5c11502320082089c117022600827c4c10d021600821d7c393075d3e1e05b80d49f0b01741074f8383a20eba7c0c76710222012585c38b074529de07582be8bfb1aec35b8253054d17de2fe84ed0bed29c65388329063a0c9c53b4a7194e22c2c18f8a8a94e30c841958a709eff35bc13e8e8e9efb35747078f7b84ee37c27bcc27d1b092ae67bc837706c62ae27bccac306d62c724efc9e713c612144ef4f7781d6175c15f4f75835206c40c84f73839e3dc608781409edb06ac0d9819083d7075c0f54e139c263c3c7b68e33058e3c5a709ce1305ba0b1416c8e1c9ed73dac16e82d91c213dbe35d86b302aa0d727b6c2cb05c238527b4cdff05aa3a72787cf691c273c3c16882e71c253c3e71482cd1e1d3dae6fe82e71d753da670f8f0305aa3cca7b3c05500b206fa6abc6b90d6605842554d0980760402683cd091a0e008c0138d569a0f3424686802d1a0d3426012802b006234227b2c27504f637c27b1c1cd0741) (q (ReplayFast.packedGroup 6 0x43c09e5131839a425a897c4eb09f617e2890c257224144b63d487b8a2571f9c2dc5129839e0642893cb0b02ee4496392877aa1ef02e406950f1a1ee09441d781a7035643c2860c6bf2181448e0d583aea2430ad4010511f84a2409a877c14921dd44762d48fe30e9a16ea88dc15102a60082877c37521dd44663f185baa22f055481351158a4a17e2882c5a9016e1e843cd871b0eaa1f8c88251138b5202dc3da87bb1fee3e343f39105a01e441406951118d6a1af435047df8e261f7a887c2431d09443630886d0a21716b422145db8bb61b42884c5ad052d441e0e89024a20b09dc2dd47358dea1cd2879c77b0f7a136a397c15521e51bf637e872ea20717442fc510187021b6c58550ff816e034a87ec6c5055543ee25c86d909b143e63759060a1ef094435986b706be06cc86050f58f761f9c7c687b51fee02dc2d48fe50ff2087c06a50f384a243c686086bf06bd43be32f8350a1db3f4c1ae50eb8af2098a3d2c4d10f4943a636d8b0b0d1a439e3f78774a1cb03fc07e80208e1b028c2a886f50e19421e84385baa1c7160c21f50758dc641d483947d98dea1f6286cc09d21b142fe37290bea1c307b411c50df85460aa42d78266a1bb1cec3c550db9f1e136a86cc0b70486034c8078ff70e29435e12a8580a1ab044c18b50d381861112868c4b92195433e33d84aea19b074c19d83b082eb051c0ba50cb838e027483990850f76067c7c680d2a193043c18a50c7881642462d39090a18b2c2c85080d2a18716a485f50c184a21a9285fd0a7101b42242dd47278e4e203285ec14f0cce0d4285dc241050d42e60d581b9027542de0878316a16b014410650b3a0ea1362858c537041942be8508b0aa15b055c25650ab8b4e110a84ec0b90b4e035411285bc9f9b3f342c85085838e4272403c65f100e16a412187e31fee1d9c84282968d53058433d84ac8b7f1b1423f45b98b7e1aa42dc50a9838e1362853c1c5214b1b9458550a381722c2c06a90a18e321dea84fc6e716154276839909b9fea05da84cc7bd0ea5425e37390931615425609f810f0685424e7ef84d8a12302e4221508fa10e16f2846c7e70b79422e33784aca1131df43f65087a0fe136a842c19f06a1420e2d385bca103136483fc7bd0fd541f62d68298a0f703547ffcfff0b7941e637c8786a0ef06e40a050758d1a41be3f787b6a0db41cc822cf8f01a940de10f8e0ca0670f2c3c4872e8e971d2c398404f809a013c0df50298df61cba80bc51b0ac1402e0d287c8a013034c2dd8fff8e361fb27f0c51b20993f0e05c80d49f83380428a8e109f6b1b6425c84d69f5f1f9c2dd4fa18ede1f027c3c0f30bc20b027b1c00d002e040271cc68b0a1e1a32302c3950c0920661cc906c85430e64150481780763f0a40ac4c71f69204e1d98fc0902314247d042a783be0a9a407c1df20dd20260ef904482e7071c0b948078dae402a401c38b1fc1200601490168fff09ec81947f9872240a23f9c399206d1f1608787c48fe30e2c80447e987663ffa3dfc56f1c711ece0d68fae874b0e2c1d2429787220a5a127c1db049d09360ed824c8f3f07247c344d9898e13621ebc3b507ad0f761da83dc860b0e3c18241fb83b207ea0fcc1d903f107f60ec81fc85330e4414c4411876e1042180c38f06010bfe1c782fe869b0e341a6429587220a523bfc38b1ec50e861c583a0873f0e2c1cf439d87160e721e2c3b30789114e1dc845287b30ed41ec43db876a0f6a227c3b9089d11461dc845088871334221472d8efe1cb23bec77f0ef91dbe3bf876e8ecb1dfc3b247558efe1d5238dc77f0e3506963df81a48e4b1efc39247718f7e1e7a38cc7bf0e31002e3b8800a8e771dc439d47138ee21c4a384c7710e111bee3d986fa8e231ecc38847e78fd21f9a3cec7e90f391d463f487508eb71fe43ad47a98ff21ea22e7c8090b9d1fbe40488068ed320243b4475990121d623e3c8110f8d1bfe40886fe8f6320443d8479b90221e6a3b3c8110ecd1d76408875c8fc31f843f847af8fc21eba3cac7f30f291c3e3f9870e8f5b20043d647c38ffe1f0a378c7ff0de11e8e3ff87a28d63205435847d590321ac23e5c8130d611f2640b86b08f8f203c3584669900619a22e7c7ef0b9d15c63ea857089cf1f1c27347c38f86139a398c7cb09cd1cbe3e484e6834b1cbc0d2472d8e620692394c72d03491bfe39481a480171bfc00546fb8df6002a378c6f100151c860e384c709b21edc4048721029205d4403865f0d161ed4408876705ae0d3e1c6834e86a30e341a844a38992128a23bc4cb08ed11062668440888b1334222440f876e103a209c3b7082511561dc845489af131c26b44d5898e13526d7c1cd1b5d414e1ca90529f5b133c7d643ad87260eb281cc1df2071404e2689012a05f0e54817503b878240ea7fdc5411ff541ce0e590069fbb1b9c7ee50018bc240027ebc38d1fad3f461da8fd0854b0e6415242ab87320aaa130c1e104c109960f0826484c7078413144a7899e129a20cc3bf083129de0f18a7686270e5c1894317872e0c5a18cc39706310d861ca836086b70e541ad4359872a0d62107c1df041d082e0ef820a8423077c108426783c2099a15dc1e305750afe0f182be88cf0f04233446187821182104c1df04111206268848088ff134423f447d89a211f2188c39706210c561cb83148bfb) (ReplayFast.packedGroup 6 0x31c25d9c0a3096e3e8a5d2cfa30ace46ba361cc7d085e2e62212cb99078630146148bb3084a1b0a5cccb99174a2f3c5d9cc2904d6487c8d24ba587fa30145f7850d1852488c5d2822503d61ce43838789182a48d46684ba587fa30145f7850d18522e940f58213059a47e45d94ba587fa30145f7850d0e721e241e58c5a9733316c5cc83fd180a2fbc2868ba5044a437460a4ba597320ff46028bef0a1a30a45d281eb04262eae8fc8ba6974b30145f7850d24212e666028c29072e0e645cc8051042213cc9158c0517de14345d58c29188e31f25ccc3fd18b630a4135921f180a2fbc28683cb17322e94138843717852e66614826b243e30145f7850d1756488c11292291892311c1388cca8d8730a4135921f180a2f341388bf2884b10f421286c317e50ff66028027005a00d461482c705aa2e641fe8431176d0ff65d58c290d760e5c364839900a233241088ca5196a13a427a83fd0caa17e25cccb9919922f5260acc05004e0f2a5f7cc77175730a41cb83991f4e08bc5d58bef181a48ec5f24bef975630a41cb83991f4e08bc5f74bf3985209ac90f8c5b18fa310c21e826f179d2fbe9198bef17e60b4c6424bef85be2fba5d5cc0517560b841cb8c2907323e9c1178c50978f06ec0d6814097570e5c61483991f4e08c40d6822f037648145d58c29072e0e647d3822f182a329466f8f77058e32325d5cc29072e0e647d3822f0462301491f8baf178e3ddc1638baaa47f301428c839718520e647d38231247e14dc108803f0426326a91fc03500522e7a91ec4fb04d12fbe163923317dd48ee164923318111c0e01483cb0e0601a291cc28d050615e4134521f872a0e5c1cc8263243e098265ec7610e5132e627a820a994313ec2fa4c47a466311c60a8c8d059a32e2623cc47180932262ea9030988f311c16682c7191200d49118cbd19420f2c9148bb3199308b48fc4c9b8f1e0f2a644c21323f233241128ba6988f48cc64d8c47042608948fc8baa988f47ac13590eb188e09b4644523785aa313291ac04700d548ce1ca8397073248c615e82bb09ea48be00b8210a45b022413446c38d860e543668397073209ac91584f30b02084400a8260a4570e541cc826b04e2098c6215229804e489e023878e99970b34665478f8f161c2403546f988a61be43c74fcf9f9e07aa912c5090c4240b2911c397073248862a0805d0421487e2798015042146be03f91af01454876041856f0825486e03f80a2a43317542f950bb812a42ea90bc3950732482a875c395073243aa90ac5d70579484e03e80a2a4231ce4907c789079548360c48d08a417022413052098a56481e02383dca40b0fec0a052038a56407a900c077028147fe2e680e508a547f62ea903aa3f7193c098864ca3f30e5c1cc91f780a208228fac5a90b7547ce1bd87f0a3e30e3432f87c6a3df0da40848607055e0c7418187f10eba1dca8f6c6e5218b072486251eb806a0f1486ed0dd03d547a60f081df0549479e22d84808bb7177c2ed51e58c060abc19083008d1b197c346514d804241748a651538a86454c204510b8186442a273c6f909cd478e088813aa2c312cc32e86d9038e43ec1c39160a2e7072c05c917309b547860e983a8a3bf0114014806b23bb1c0c1e351db82c219ec25551638db2458a8ecd0a10749475e0a4865f069d475630b8318a3a71b6425984d8a3a3072c87b51cf8c0e042418251c7867a471a7c1c2a921be1adc7c151cd8ec21daa8e5c4b9153d47261108e0ca0df41bc34751c78dda0ec28e2cd331d6e08946fe51c38f721eec3fb87e70c621abc2db4fdb811207847ed51c1896e2dd284dd09b09ad46fe3018304a37b35d413e8dfca107153484151bb9c123bcc13e8d7ca373046c24051b78cba42ca8dac6010c5d46ce0a8818aa3630644812815304cd46be25b8412a35b0e540aa81bea35705541af51a982ae105425651a7839e063a8d2cc43234709bc60243eb9bfe35dc1378e8487d30fac1f48238a2b704248ad51a186ca090c85e519f811246728a0d141079546762bc8264a13f073484f519b8b3a02b4146519982aa40ba8cbc5d70bf146560e4900f0dca3fdc3b983a4a32702746ae51198f8e44628c8c0b90386463e87d918d9f1e034a8c5c25106bd462606382070551461e37c84549aaf1acc6ab5185806e02ba8bad17502b60aea8c1c5210be9460602281faa2ff0a8c0dc8318a2eb3f4c8ba82bca2fb1974346517ba1ea18128bcc2d51a8145de35e86130c3240c425551758bbe12aa8b9c44322e31e743dd516f815a40928b6c2af1fad45ae157834ea2d303ac15d5167823611fa8b2c11108fd458e26b9161a0de1a2a859c6d92165457e1e083bf095145761578e9ca2b7181c181515985963f5a8abc41702be12b2804c09d2011455639687a0a2a7018406a4b2d8cbe19745965149865e0ec435a86b722911c9e39381769f5f163436c907320ea1eec3568faea2a300ec324514f807602ba390c4b90e41453612986a4a1db07fc15282a30d8a43b237ec445088614ac37e8412a2971074257514983fe0aa4876c1b9062d355e0b090ed1aad451e0a6834ea28b0284389878aa2871e2c1e54175849e011437d874881f303e40ba51418aa21bd43c1513f8b1240b289ec1ed2277150c11e51398d861a82027c039009e008289bd06f09ad44d628e85f8a267))) (q (q (ReplayFast.packedGroup 6 0x436c06a449998e601a424a84cf093212762488b6c893331ec311846d8262303a227c4d10a5a14ac619905f19a501a6639804b18f61ae4363864d00d233546708cd90c42103c24a924319ad103e2678b6c876f127424d900a83f3417c20440698d8e012c35c864d18e631ec285802f07961e2c3848069076e188c3108caf03f204b45df821f008a2efc017806a83f3134461d905f03f110362688c3b20be339a034cc7b00d214b4295844880d331ec682802f0a160f2c3c0878d19ee10343c186f50f161c241d986c70d7219341db86270c3a18a465b844f081e13d403483d303f304b42044069972e3e5c63d84c5089233b40ec87c30ade15ac2b687d50eaa400c1f8803f1792087c2a78069201e07e2227cd0509a2133c226ccff092a2da42428b5e88931344620905f19d9103e26884cf2489103626884cf09c61704212924519fd0ede36086b9099e2db45b984b30d3e2dea025c09518f62fb42368449089e336c21f802f0a16117c03f81af036e133c1e58781009630840c88cc7081e0e0c521404b8932148463d850b08be33ec1db84d10b92250c5a78941081a012c072844d19321f0c2eb85270bf6164c282404b8f46117c67d86b90d8e1bc422984d30b9a33a464c804700963ddc8cb8bc1187a100c18386548b93112c37884d319d211ac0238d0108062f02269c4d120be30f41f88045178112660eb8c20892f00bc05187132285113e224845f089e1254634446f8af2167a227c45f18d202540d781b7099e113c0c88cbb02de290a227c4cf012a11240d781b70a1600bc1e587810f1a109422781911485113e224856b099e2da404a843f0b06117c0b781672372304c5b5844f0dc6120c843444988be33bc6798cd50a1600bc1e587810f46172467a85210892311c64985d70bf61d640b78cc0889333cc22f8cef19ea00bc28583cb0f020ee42688499092e134c5b08b531292112422580bd08de33c41f68ce30a560f543e186f10b5601f42b8c4430ee215c2237cb5309a22d845c984c508de11ac671844107e21e844f18bbb019a1cb2269c45f19de33cc24c852107722e4c26884c5096612d43ac8b6712a62d6422580bd183617ec2fb85d719260b1c655864719e211bc23584d30e5a1e842204759812a06bc0db859d0322330460d8279141d172604a90e288db117c63d86c10d721344267842f07ea0fe41f2846d19de33c46798ce308d62d845af84b30d42494a236c45f18e611b467e8bbd19ca141c011804708ea1d643ca85c88eb31c1403545c98e1e1d6223ac225183911b603f84d1098a133c24a8b6916a225145af89e116d6072c05c85a70dc611d45c88ceb19ce11142b3846f08da1e843ce84250e5a1ac43cb80e30b92461a23ac3b7098a11ac23a8b951a06136c28385670f6a1e6c3e385c90df949ce1a08140a373133c5b48ad7097216745b74bb3892a311a3accfbb0eb12e3e07582c08eb301fc2b3842508261d6413e8c1c8eb301fc5d9472b9eee3272207c02d0a1a1e043c5878d0f461c4c39d81eb04460864112872b00fe028c3ac8cc719861254207472b99820b34395440f8bc6311c207872b986e32ac64983071eed103e623807f081e028c20980a109c6070c05c845501c2038c395875982de2f040968cb08e5713145c782f10eb21caa227c02d0a1a134413c8cbb198e33146618cc1092a0f2c3c08f970f1a1e8c2128c4709be138c6458455089e3ddc003846b05ea32fc82f91b9186149c6025852f07b51ea682786308e531ea4394405380a6400a937c68116dd49b604a81af036e133c07b816b031a1254521526b899e292c5b784b516e949a62888812a4cf133c048857f0831499607592638bae0b02930c67d0985030600a80ae817b02f406086f0a4bf1f842f6525d842e477a92dc5d70bf544260619108a4b312442fb5257838e492426c5255967244c45b0525389a22d9a3a3c74701f51eb63d68782a4a31c3c382524f8dca169c0e4924da11a0e92925c6e320e6492683f85bca48f1b941cf508da11a1de2873d0e70d1549160768466a4871344267846088bf175422f446181da1182800c3c120011a3e36c868ea483292c91fc4b3148548ee33d816106bd2f362888bcca467074c19f83b0a457077c11b5229a09e18ba908c335062d4816314821d0aa147e602581f8a37308640fd47698ed20d3a8d7c453000e0f728d2c66f094d460613284f30419449e39a81ea80f70ee4071807b0de1049609a8125037d43760ab84aea03f14ac02383da99bf15a413b901a99a30c1c1074ccb8ce21a72664c52d230132d62958550994b0c1c15f4c8d8c3246e2642c25702ba0d62638d079079507ce37384d883e307640f881f3205131260e29126988f03942e6845498531a64612c5210bf5305628c803507952e963838ba4982315a42c84bf38efa1ff25f7d01f0fa21e241e24be589d632825cccb99072a0e5c8b482bd0bae30945f282e918212f562b4858e979b0f2c7df858e97870f2c83c8452976f0e541cb921497570e541cb9168974b01140354b99872a0e5c8b48beb072a0e5c17582bd0bae3202361c27d03d5109603f849508250ff61fe8c4d246630a21fecb9908620ff45f78c051852084c1128baa87fb2fbc21283fd180a14340f587330e721cdc3c687111f761b0c2128b9907fa30145f7850d179e106c2168c63174a) (ReplayFast.packedGroup 6 0x1242e684b509c22e342934467952a121454c40dd82c603ec06c80df01ba119c3cb8c9488cf134426785d508cd1156294806d07a611523cbc5d719491e56294806d07a6150c204879509ba305a3cac52919b201b45f68c172486335c235806d07a6150c2048cd90d7213443638543025a19546538629044601dc55147298bae17d2331d241148914a629483f518b914a6394813117da01b4019850b07961e2c3848c070806198c29447298e52314c1118c068e5301b4394875997da301c16f8c528e53142c39483c50f161c242018ba1005248d2394c50b006a0f2c3c58709025e14a691a8ba88a4f03ec24486270296071c37f87b509b1139e273845289c31ae40d7822d060e0ebc1a144dd85ca0fe465d449d984e0b4c64f44558a861022225c4d10895113e2188408889b03dc224c1bd035e04ea206c0eb0201059e183834280db3184268905f1855014e0968bec8083149c296852b00821e74029806d17da11240b3840d025a1d62224c5270a5a14ac020879d00a62e5c029894480db14b429580410f3a149c61a844d05a60b7c0b389410eb10106036852d0a56112461a804102ce11341668794889314ac268905f18c11036163844c808301042418061037a06bc0a08041090601840de81af081a03dc09d440d8a5614b426e854317da1b0c226849d004e10342248f77060e30d4227873903d609ec3ca444f8a4e1c1c3ed440d889a14b429582e70f2d0106295852d081a2e4c5b2852b0a5a01045c5844882cf134440940418a5614b42068b930262059c5c8844f0052254c29484dd09c2131422f880101be0f2c3c0878b0f461c7c384845308aa03ec0a5804100db0894226404180da01ac0e1804300821ca423b4b938a5614b40de84d10d8e1d645c9844917462fb422682c7172a417c18b8f7718592e8e03080f720812e46295852d07ce2e445cbc759172b14ac22682d9197d2e4e170844c97232d941f3852b0a5a2e2c22486470a4a17e42eb8c9105a611325c5c2eb08992d960988bec92a713445c8905f1715251661a8941845a014466848139922417c616480189a230e482f8ce48fb7400c01f806a8f3b13445dc905f17451e5e630879589a2417c618475989a232a482f8c2e8e6f08b481c4711843208945d1444d89a21132361c04b086e2f42331c225175117b62f682c705b2322a2f6cca3059a321a045c4cf011610622e4ccf5092a33f2025c04b180d16ae0b780a28ae312dc272c4b916d1033634085ec80f3006c080404b809631ec03c80cd09ca2ffa24ec4d10a5a14ac24e44e5a4ce1394016850d0ae22f1427187390f121fa42d545718a1a499c272802d0ae207ac39c8789079616ae20d8cdc8ae3088c0968cb2819b03345f643cd860e0822066c5710096499c03c84e518f603340eb850d005a13441dc83cd18c2417c615852d043207ac39987390836483c2d543cd877215a4295841b083a3174639881307961a043c083cd19061f0c1a292650b9a313a2d5c5690f9e1f0c66f85cd0b860d14647926519c115c602592671889139613e826f189501e6025926700f209bc6224079805a31ec28680790f160f2c2724079899e012c2bb8419003601e4007802d18f61434389873b014607ac2718163044615c45f6812d175115c60808bf489cb012c2118c5c8097012c5f68c070ae200b463d850d18ca31fc13e85ab0ace01fc27245ab8d86138c1118ba9025a314a2b8cc5905ce320c166840f189d139626787390e6e1c447dd80a30b22058c93044e38a1a1f6a26fc50d03d51276675905f187d1266524809d13cd11d62bc8266889b14b4295844b9806417c60c440f8bae30a21eac1cd0dce0e947ef8dae8097012c5f640e381c62fc20b3c4d10a5a14ac5f4905f17f1038e16a8be680d3103c5b984b51491012e0258c7300d2038c1fa86b90d8e193436086b9099e2db45b984b316f610bc34d40e398e6012c03480e324860fd426884cf02ce1134682416798f61b0435c84cf0c4233e424a842f0d3649bc68140e398f633dc0b380e30c461884655813119e1059e35c86c723f5038e07183f519e1038e9218cef09a20f94671809f88d62d92034cc73009631ec034924318ba0ecc285802f013e038c6778cf70b860f2c3c081670f86075c60d416789a214b42958c3720be338a071c02f18f6142c1d9924309a2059c07188010f161c2423a923519ca417c8ef8c3882cf00bc21287930795038e92184031779027e04f80cda48631a204fc4e318e601a462e802f18f6142c26283cb0f021e2c37987a30e2612645c9857117760f5422a8009000e0384071844b0b56027c06680cb0e06089460d40cda2aa110a04fc02f02ce033404f444ba03e17221eac02f0a160f2c3c086f309a20f5480f8ce320be30dc10f91de87ab198c017850b07961e043d186f30f1613941d9849d08960f5405e807d09bd127624e85c987da338a1eac4d108960f540058ce3008a417c61b44df812a137a2b8c40300d1137e2d5843f0b0615c224ec4e309be46ba1eac44b07aa1bc224ccc73009601a462e802f18f6142c1e587810f46138c24a8455000e1264613849d08062f2224ec78b0e1200bc2e4449989c631cc0348c5d005e31ec28583cb0f021e8c24a8455000e12642018759099e12723acc50b07961e2c384862302622ec42e4c22500d515ae05c81cb09a7)) (q (ReplayFast.packedGroup 6 0x2d1e51c84b5168d28a61b1837906f628a27f1c1e1050d3e8e28887029b5f07141bc83a1224a05c2366c37906c62892365c6cd0d7e1b2c35b8dae9f03021c04281be9c3715ec1324dd9855e456a6ddc08f037d36e624691649b5f14fc1084ceb891a3fba40ac4850212205208dc11b19d60c626cdc1b306c132ae2a18caa9b333e043464d4b82060c6240ac4b5029620526a1c015018e437a68ec1e103be078c8bf4d1b8ee21dea682c0eb24190e860e283790741340e0e584da98830ca46204d0189ea13ec2d94cfda32e0c52505c37906c6282a67dc5f51c25045e18a8313022e083266cc6d5038e336267bc5730b3d33d60ef81e3062533661c384b90bd2336426b45318a621582679c387141933be100805e99cf1adc362855f19cd33b61e083bd08f133ae0f183c10bc21412197c32f229207fc3d948c5918623142824c35864a30d2674c5d50bf1339e1a084910ca933960ab818c99c701dc11f4ce1838e262a66ec4bb0959336e2f48a9e99b31ee43db87f70fde18bc355902299af02341324cd58bd22c0a669d1370d1933263b08302897f12fc8564cc78dbe136a65bc6df0bd212e45d8838720dd311662290de9957018411c4c9fa0aa13622b1c5631956327c724468f8fde1a3a64fc2d705d6386a3a0c741193d16de36e85b6996706c418c4cb186ee30fa657c6e721261dfa656c6e309b532ae2b18d9a99531b3436586c506320d4c0df4ca78f9e406a620c3791881328e08d8316993f14bc8fc4c99838a1c9e1c087f082f7052c393917c82f305e40cb817a992b0cfc2fb47218db21c82649c6b72199324602c820e991f048c0df4c8789761a6a63fc05d041931160628c4498d30e845f9863098cb17a491484da98c317a45bc4c5d855e2a8a623c6d50bd218ba060c00d01812ad66238ab5063a2b2a3c8c7070e911d063a087911fa130fe0e68c3e9897009468d4c4786420ca45584c4581120a8a620cdaf1fbe1dfa61fc6e721e61dfa61ec02f187714b46074c3995be17a456e4c37803602ba3d4c7a909b52f060ff8bc0986b180c3184c33a09e136a2dbc5b70c621fdc3f24c2f86f6299a616c29d0b6530ae615837b06c62afa615cab706de2b32610c0ef057d306e546838913fd303e2859140972347a48a6478d8c222e42287c1c90f19033628780cc97ff12cc8db4bf98a3247aa5fac6e52185201e1b988068e430dbc39048038a62200a0dac0f1036913760e584dc97e3142c8354be9805e0f2a5f1c5111f452f7625a91c097af072487f4bd3871243425e8c1cb212d2f261c88fe2849b09dc1264205822e08125e2c37d214d138e01384e29787087c6644bc1821e48425dfc61123cd2ef61ba91d6977712f48d44bb9838a44025d8c1c721f50f261d983c88f7f076c3df477f8dce1dfa5d4c281233d2e8e5d18ba9122a0d9c4384ba986d20e044294ba391fa24bc1ba8856972f142c3f4424d80fa15a41264b958a2a0f2a5c9d0df04c12e4628185011f1600841f0847e81cf039c0804b8d8c32459a5c5c5310a661b425b2c4b920e92a8e301830292a7094491d494589b245c422248138ce6204a4a0c1b103520632409c15708ae12f425548038ae6146c28248018d9a1b14268811908fe1f6e02b81be840b081418b479d844e47223cac7951b720b346cc479585ca0b3c70b478d873a3fe43fc45638ac63c8c1758dba8ac70b541698dd88a530ff410b8ba6836b06dc0da85db0581149e0ef83bd0a823fa206fc48501bd139e68e8d43059a352a270c2af05e1137605b918d20e512863738802890f163436b85ba88ab02e42d3844488a30224133444d8d6e1afc34d43dd8dd219321ebc6ed246507760e883b082e7169c92540df8dbe46d204fc7c10efa3f72045c2eb05ae302a024c5290092117c045809f17c233e4216854300963404936841b19e1027e04f808b0092150c06f80f7009610b45f140df809210b45f685290092027c1e1844909ba308204fc06d011601242a180df08d612c426881af036e05cc520818d01ee012c04f849508362f720b9c46b09a2027c25a8b6081bf022c024845f0a52150c5ef804b07f2113204fc4d1099e11ac5af408b88620126294806d076a01042a187950a1601240258bed0d86490c04f80df17c2307c6818cf9192e075c01a85cd2066158c2b3808b19e1037e04f854300922fb4921804b0f2a142c03680df17a62f7c5e585cd01ca11ac01a8bc281bf027c2a1804917da490c294806d0d861e5428583d30082102421080df025a17b206fc3b5181630746118c1b03ba11ac2e680e50ace139a06ec46b23fd027e2a1804917da14a4025879518563ddc18380dd013e142c0208bcb17ae00d411186292281027e03685290f2a150c024804b0d862fb46158f77060e490c06e850b00821344210809f181e32b46598cab006a11ac2b383cb0f021e1c379878d0f5e0f742448487000a189c2098495094232c40b981891481027e03685430a521e540248bed248630ac7bb830701ba1b1c35c865509a218a406f809f1839037e314850b008200d4111914081bb307c65782d9198901260248529183e0b9466240bd866204f2024c52901ee06f40d7813d08be30ac3ca803300da142c1e5878b0e3e037422a87870f5e1e043d186f3076a010426884c518d211ac06f848907ae0f74243845108a6290449f80bd0c36) (ReplayFast.packedGroup 6 0x62a37bc077027d153e01581690145104601c80e702fe3ee21abc10f072e1b4418c835703690c068a48d5902da35da0d1c46b241106862088c14832f143411284e30e6a32d20a6c321055e180c32f86d50bd21d743ab87f5100a1384177862d0d1200c428381970ed62ef41a7834d034205342b482710eca16d407d86f70e39065e2f4865f0daa0abc190875d100a1a2434586030fea18b4283875709c2311c24182ef006203dc86181970fe21d841808aa3043214b408181a3020a1d942da854f154e2cf419d8fc68a9f12e407d90970a9d065e19082af032d1d763ae876721a14a7e25c81c722c53f7e92b8fdf228516c61cc85b10da1426e0e3909aa53b17548095293807204020afc15f25254a6e0889299839e04ea94bc33303b94a560b0867b06b94a4e0ad8020a19f058486752918976129a33bc6730cee1412947c5330c221412946c7a30f55411e1dd83cf208d02063e78081049e0534378528b8dd60eaa209c567082544b6247922888ef32b48968476a51312e41c08bd08e97076c3a54caf839a32ba943c3970c1e1b42942c1e50b1a389a7b3cf6704214a0e30a847ea503176c15e45dd92aa17a44a845d98bba1764368527f8c221b442ee8480a4fb191489a527b8a6e083a93cc5d30ba21b42849c1c90dc2424c1d2527783860e2404e8176a013070c804507d83920d9458540c3818641f293ac60b0c121412937c5a70b7549860e49260a4db072405c86e50b4e41ea933c339216d49868ec80d49783183c5e042b185620c0a7f2c5531fc9495e3718d029fcb15647f44bc98dd21a6a3a6c54d0dba02dc7f2874d1791494e36e8d030f721eec3fb87e70c56491635785bca4832ae462a52338bde0f72914c60d08fd117622e84ae9c83390473dce7b044608746ee52118a7a1b42907ccdb153947ee808818ca3f303fc07e839920ba06fc0a990e48ac715342b151eb83be0aaa677c06f19dd479e1df83bb087d43f687e8318a3af0cd47b951c986de0dec58e51c183922c2a8dcd1d901a546de087813899431484650859ea15f13ec53b40d7a15e035a8dac4e909e6167a720ceb71c8237f23afc1c3071202740bd41998aea167a0cbc199032e1d7a861c7770ee61d843b390c3060546be05681928513025414451a9821e0c628cfc7710ea501260248c7a901b1b94406839ea2ff146c27985751ec215828b3c6e324ad45260b5816f1b4d3df61de8f7c963728ac58d8375166d44764ff8a8d06ea29ea869c6e30db22d32616c57b18593f0628c8fc0a11f160c8b34b498dba2d22840c5ad21a52e560148b94897f19bc25f4ca38c32328a63fc54118fd2efe08a8bbe977719dc5dd43b789920eda80cc39122393dfe86f90189e8745246564e7b9cba08547064e699e86388410c8e689c8308647294de79c82088c10e8de69c83390410a8e7a9efb14e42824e6f9cde08647144f7ba1fe18943148efe9d2b3df46c58f7f04de360a73ec2191cbd39ae13e8f7a8237046c7db4e439c123bc410c8e589c4b2cf451684b5167537ae2a68b729ab7356c1398dda9bd33d7473b82191c6535b66c082191ad934967648dff043239522dbc6030a9a16da68fcd1f1a4a089410b8e7c8e9715bc3a587be9bcb1b8c84085ba9a9335248a14c2d8a7630b26f0c1cd211d362e7be82711efd35ae77e8d3f044a383a6a9d0a51a9342248804d2b84f209b46b54d299b1638b41378e949a3f34a468f82191aa53496721821f1bd1348e0f082849a4301140238de49a2f08846914d139bc234946908d13043a345a692cd25044608546954d259a4a35226f0cde1044e086c1108dea9bc339ac6f0821f1c4939ae11282171cd53f06288850b1c8d3d7e28685130a323d7a692c2191a49145e7e085170a323b62745ce8b04e23bca69ed0371a7a45fc68a5037a33e40dc6ee519f844a085c72e51879a7a088c68a517f844a08646914d27a2fe353c68c82191a4d45fe8bf8e31043e378a8bfc217044a39d2208c793082134be69f8d1504e234ba8becd391cb2085c7044e519a723bc410f8e589bf337e410f82251bb537e66fc82171ca145c67c481409a2300c468851678a22050a8aacef51c120b84759514d9d1e45327b2ce0d1d1a09c477e4e879d0e09c47004e899c0609c47444e8f9eca3a3c1368e0ea29b3a1476582711bfd45263719248a11b1b9484690a6a2871b941d251419da244de5fc8e08a2031b942dd507fa0fe16e287fceb31de2188c77a50fb8dc6421a879c1cd21df1b9c26d8fdf213d438e84490a4a1bf0ef41dd8408894719740a584b709453e865d88fa121dd436e039823e98cb1b7c6324c3380ee438206fc6df090a30cc06f4093836206e40498f888ebf1d7c5514765871a180c19082af0faa1d943b790d19546430e0ce834ea15b01dc11a4bf397e6311a835c1e1050541561bd906a8ed31afc35b84c120a91d7e3b4875e9b3336648775047a08e141251cc36d06de28e284bc71f0fa52be605c80b715f12cbe1c38b2ea1272fcc8da4a31896628c26dfcdbf1e060b4c70f5075839a136a837c35f171d41ae1b78b1ea0ab16743505041847e08dc03782108e2f167438b47a98dbe180424287a8a06707148194fcf9f9e01aa4e3c601138d40ce1bc8c6899a712e4669501f8a720f8a801c5d7057d1b363668b1f06da28d25a4c6df0dc22d22634c6e118d1)))) (q (q (q (ReplayFast.packedGroup 6 0x120c23d4763871e06943b1876d1206216c4bf832118b912061c790f103861cb4084832f07ae3c7c48290d112bd0cbe78f8960815f20c40e1850109de13f427b83bd078202bc45b88d3099a02e441a832f114a0e3c4628bb10f6a230437f81030212433445d86b5090123061df83c10296052446090cf115920d641880af11a612c428084ef09fa13dc4628877116e02e40e183bb077a2ec43dd8f8d119205cc2a691530922232a057c831013a058c00e8013015e070c25884ef09fa167c41a8d830b1a24f405c80d31f1a1eec8398974906b027449c897b232225b23afc96d12ea258c36b875e903f43e4492417782ee20c2199c81f1c2e20d20bbc925066605da6cccd9912e21b8c4bb4d998dba1b7c4b6472383a20eb2155cf6d05550cce39181d1003213dc199820f06620ea2199c1d107520ccc00e8f830e4606cc0e883bb077a418c0c786ed025a1d9442ac13108111c8e0e8833b07510cce94b80ad20c61adc0e883a9003213dc7b682a90662083a0bbc925003a004c6cc8095015e43c442a929722be05dc199896907ae1c8a38bc50109de17ea199c501003213bc27b86eb0b3a1c5c94583af0d7e1a8c0d582a9041e0ccc2fc496992d225d2391c765114225ec4bf854d1ded05de43181c30e4605dc485919112011c8e0e187231fe63e343db8bb121ee24d242dc2af1779215600e80131b3202bc42d90f1065e214442a91e721f24344439485b9b32025442d886b0b4e211c43386e323a21c643f585bd0a9a479e1eb886e9b33479c87c8d9910e6216c2c1886b0b4e1b5c2dd87eb0f7a219c0e5929109b1366687c91e70b0613bc27e859f21e2457c0e18283048236628afc3bf0782457a6ccd2cb1b324b244bd8721121d4b262d392c89b33240449e83751b314b2e4ba8863070e3b1a964cde5097225a625a8968a58f391470c82cb1c4535ce6c28d7305aa3572962c3bf07824692961c5a721f54b0637590cca2bf457c25381a70d660eba431c863096e12e44b1486390ce12cc431529190c212e44a650c38de21c04035507d822211ea7b7c27f23a13c7e1de83c11e270444246847a9c5b0efc1e0866f2521385e0ab915e9a5321845ffc94d0543385c1508157128e05544818831039634a4492900d12aa0dbc5ff4d29854220c470b91e70326055c4a38155120605147168d290b3a2552694c6e71206199c28084ef003a13f41de83c11172099c83e83650ee61d9c1a782ad22da23a4646905b128625442fc84851c2604c46944e2d839a0da45ff4e1785420554481894d1c2e249441886e7012a36ec05688b906ca431270bc2a1106236ec4a68157128e253c37181cb012a0f0421b80d31f1a1eec1eb91d309b625444aa8483090a444480989429b7702e44984c699ede418a5ffc3bb077e10fc2c18bfe89cf23a46468942854344a4150895509ce0e1405688b889cf2534150895522be251c2598ec68543140427782a10bf21a8c27384372581139e2778501054217e44a8801f077a0f0448182c1039e063c7098131025a047c23d894d1286180424284e718d223a41578f1f1e260b9c70b4c6986360cc419a892511120d8c0e68c69044a38b2150d15f128e140400f82a111d20afc8cc89030cce0abc1e083d7255624944a1831d06c6253430390c30efd0a863748501003e183c6dd892520b60b0433891ab0d424b041408ba911720ddc0e7810f24ce316415052c1839e4092899c33922654afe25e818ca57b073c8d64e1d86620ec2672c1cf19c936766ce82e71b79367670e8d9d05a2364a70ec2cf05d23872232c5d908c942ce19890508e4f3ee40c6468f8972071c859461989721c9c1c0868f0ee90f7e2b985750da1046e1ef861902350bfe29082fe8b2f166c2cb8504a5771ad41d852b9a03a14142bc86a4a56f1ba432a4d998db212e46cc52b58caa1ba42fd4f5f8baa119271bc6c50d6e195271acf5f1f8238dc2838e34a56717bc2f885049f8f1bb47e352b1870e2c82665c6eb199514f629e860d07c545161e4802f22894ab62bc92ac88b70ef41ef811508fa116c28252af851a022414252ad88ea098c04682a8a5570444306848f08f94aa60e384b509b14a9e29b92a2a54b15e41408450998f072c66352a3821e32423ffc7ff1c1e09e46c1520583a646da8e6c36f055e45b48e6915a9e2f14b490247a7808a1e9a3abc75720bd1e9e10d806a87730ee4023846b00161e9c2294dc98a4a17ea6dbc2d505ce0bac6db4dbd9b7a0b4c1728f169b7b37241668dbca543124437b52678c1e499a06bc1c906fa027406b529786764782922c367214d05de0a4837502ed05ee25b817aa41313ac27d85faa21b28a451c8a1e8b5702b40c8434d80fe16aa17fc5d50bf50a96268910c833b0abc3dc87b50ec21d9c1a7834d033a090417f81ed054947b636e87770ef21fdc3f392450c6106ee0d681bb0275312636d814b096e31228f5c0b923d91aae355834e8ebf16343af48158dbe20528a4c2d71c21444e8da9016a1b313a427a85faa0ff41fc83950d186de05326ddc6ed252d0986130808d1b75425e10a82171a65345e68b8e529f8f0ccc30786549ab316a4651c6e32492495a551c6e32226495a3fac1c321b1156e2aa855b0a091fc627984eb0ac11d9627b84ef0ac113e627c84f10ac11d760f091ea8eaf3edc39f4735971a31fc651471da236) (ReplayFast.packedGroup 6 0x139c4a68947029e24c4333876d0ef61f242d688dd015e0da43bf832d06a20c6c444824121d9199e3de84d48bbb199c4aa414d864a1dfa00fc66712aa058c948837512a21b5432f8667068a004c280801f09ce1774160868b029a202c47487f70c5e0ca424089248ccf38b433344e792a20ef41e084e690df34ac6ad4667929e199c4a3486b8f8e19843328fc88ccf25346cc86671061139e300860309cd199e33384c9071a254400992570f6a21bc300886a90df004c92b87b5099225441de83c112863234474860310d71f1c2d3893090b73e9465a409f813e41d2413ce831bfa09c475c47b383962a8a3c9c33123c11d7e1bd83290efd05de0bb850109de13f427b88c510721d7c433476b83964112265c4cb0992255a38bc37520ad004e2418793129a250c242895110b621844138717096a004c0e3848312aa0cbc36c8889129e44c49548831015e43d446e40139286120c19788890dd21ecc639885b0a02007c00981010ed619c4437886b057e0ce430792870caa1684418894f0a86492a437c7b3077a0f04437846b1ba60b4c71e486f9b9a0b4c71d486b8f660ef41e08f1d08d63c6a3b5c501003e0b04481905b11d20424303916d055e1daa38bc1c70e2e250c3d98483077e0f044a390cf258a129c4818955106a0cfc19c892523de23a238bc7b30e2e4b144a3476b863e33243b54863864e128242dc7b317fd21462d38d5290970aa4916483f9bfa20f65fc8eaa8b9b073c0c581b102790396244846b01ca17349468452865f01dc197483386824a82416c6e50b791fa62d389348f671fa44a1882d096220fc4aa883d0f6620ca41fc4c110c120f641e87b312a120f61eb837b124920b641687b30fd2250a416c4b1105a20ce4a8894d07ae44c4492482d92a2209e1eb837912491fa624187928f6712144a647958cba1b6c3454793877a0f0483e47659d163822381c0350a3231c45d943138c1e0c4a315c0af11b915be0aa835887770f5c49242a19c120eec1508f4d182a1e147dd856f077e3d4c1dd8f4d0a0213bc2fd867d17c622e42ce8f568b1f1304694456f878e3d6417082eb1e5a04b46e242a18542382417282e705b2140400f84ef0ade1e546e08dd70bf20ce415f456f803e004c08042a19c120f1c1df856f05420b641728f39025a373a2b7c3c707820b641728f3b025a3742150ce0905420b6417382e5078e140427784c10bf6375c0968f448543385c2b784950542258a2b7c3c705b20b947a0812d1ba90eae37683aa878f0eec1de8409078e34e47048213003213dc11082171d6639642b78cd11d4115be27b8fe7093f0b5477a44259f960f2a1e3c3bd07761024425855f0a860f046cc849f12da20f44bb8d0303961ee43fb83c7186a23cc646895d06521ea21e3c3bd0776102441e855f1b3224e44b68d030f763e343da879b1fee02bc470910b07760f0469c8ed11dd2474488480290ade163c77984331dde10943c983c68b1f144413b858f1f7e1fa224fc3bd07761024425855f1b32150c24f862b015e209c46a876511bd18ae1de884b1dba34e402383bb1da210242af8d990a861c0c315882d10723e8c2d381cd21f51c0e49d89710b4e3782315c49f077a212c76e8d39008e0eec76884090a861c0c49a862b064a493a381c02924a6145464d462b926a237c477924f03fe0c6c3d98f70893f0ef44258edd1a72011c1dd8ed10812157c6cc85430b5216f43f287f7093e20fc38188330a2a18aa24fc5430b5216f43f18ff7077e3b941e08ee918de31ac28084ef09fa13dc6ac900f12e2214446282431216433c4b1849f1f5217fc3008ced12b121461dd8ed104d644da419c5ff0c0233b4419484b877a0eec20485431126208c44b881f110520d635e86b30ca1207e3718765a4ae169c9244333896212e4259833283cb072c8c684d8833b072c6f2417790c625a443940af924a05dc05781e5103e20c425883bf07821d9441a90f120424034831831b0d661adc37690dd033a4a5c450419d833a434494b887e833b25dc4b88913165a41cc1b7819c906b1d940e8850105ea007c15f883510ee40348e388d31196434463488ac906b1304418894f096225541c28faf12991d9600c82f509ee084c10784ef0a02007c15f88352042418c37687651a7a04b480685f5108f36dc6de483589de140426085fb20c61bb42ee8e10903f4a5c1eb90f910e6211c435850109de21bc3b285f50a9a17a477f47638dba1d8a0f2c0af124a07940bb47638172169c2a6907a83cb20c42588763103e408442588350662140427788fb070a0f5c19d85f511ee21ec2f481e51c65212e0e890f1075e1bb4428884b066223ca428c33111dd212e83987b70fde0cc447d88e511ee197c1b79022906b0cc4452481f8a02007c428881f21e20b04240481f90d621cc258884b070a3ebc43347638dd6403442881d31c3902be4928177103e02ba197c55f21bd02be05790f110620cbc05c893d12020f5c3b190d112750cbe05790f1106212c419787638a02007c16088e90903074c198810f25760c52197c48121e20efc1e0838f065e05140a58149120e245c48084af07ae196448983870daa180c81188050f8e169c4874481898e133449a432fa1e2070c24087c10ffa0f5c3b18103021220d419783d706ea05345d88970906b0ef41e08917122624141908603188e)) (q (ReplayFast.packedGroup 6 0xdb4424428b876e0a2c46c875d100e1b3446c875d055641544bc480791b21d7440344d5864e0d8c43e428b91b20edc3ae828b10560d8c414428b91b20edc241809b03be0784490877f1016169c26a828b0a861014418924f039e0a8c18d9076901723643ae836311fd135646c809b0efe1b8c0ef8e7b206e21da145c1cb11b21d740f084d5015a0a2c19385831a9113565d184d50b3a02547f1477f8eba21f41b2836906ce21d444e82ab10850ede1db85c712411da6088912c8e97077c69e462b8dc6169c7ff91d08b8f23642a3c1df03c247a415186b72245110e06a81e303be07842d3845524de42ac84e85bd076a150c2838547043e37e46ef874b0b8e172c3e343b78dce073404d88d903be07848f482a30d8a168435f80b1036606e468e909f0ef61de438c87e7105e431406a809500c2110c49b889511e20c8c1db444383be07842de8d530a86160c6c58d3d1fc621d204dc09b0ed2077c2218c3f063608d4202922a8887110c46c87690efe07341cd875d105218ac40e477f839a32b43dd86e311b207847ef90ef0636202c3a0877e90171f9c7c681df0b4e3f0c2de80612275026e3b481cd08861b8c46c81df03c247a415185a1016220bc04d90c5213e354c04a877b0ef2160c74a87190fce3f8c45a8fc3195616f204dc1e311b247a435f81e103be0a8c0d9836101361d06142843720d5026e109880b01361d0240ec81d10491dfe3ae880a8e8323643ae83631151026e04d837723d5026e2d381cd0dc6077c0f0809b0efe162c13f827d04ee427c6ed877b0ef21c643b887e71f8611542de8741090a40b23bfc095073623640f181df03c2354c6a4886106ca20c4437827304f212c43ae8f6d1eea37cc87e82f711c51da646c81df23d21b143b4877f1056072c441831b00ee339c11c892d0a860fbc3d49165124d1dfe3bf88d88ed3077c20184010471110e46c883b23d21adc22190cd1255110e46c887f068a47a449b839b08860da41b3880712f21da4434481d8b5a2072441c1df21591dfe64991e88557077c0f084c10ed202b415544438172072c0ef81e123d20a8c36285a10d7e06cc0dc8d1d11e20edc18d90ac876f1b9c1c5877f195e30fc3bd84b109061dc4222844307a6102c23f84ad12b625943038109076d21fe0f181df03c247a415186bf1b36243217dc34905f20bec805487b8bfe0c6243bc0b924c1216619f84f889ab078c0ef887706ce135442c487783c6077c47f84d5a3a23e343bc8fdd09aa0c6c828481d905620a41b3881c90e712e489848679cda3d2410c8e2690c323643ae884d11860d94484484d839a379241cc369115120c63ae88231162215c1b888fc9047208c42483671151208e1b2837d10a5205689587fa901b22c4497837311f9202e45a836511fd201e463892b06ca24323fac32d0a9a00623aec1e303c20d641ad81b30d7e1d7226ac32309a91fa60e488508d570da48e0468b8b4e4402333c1e10c7e10dc8a6463f83c20faa0bdc1e1050a0a0c2c1809502f518d62c18fe28b5b02b4835458f83c607842b7450183c2167414244fd83be395227bc12d1a4d0c0e355830289df078c6de8e32803f058400f44d591c6491442744bf8a9a0efa1e3c6e724c10f0629b823120710efe0e685a700310eee31a863f0da10e7e296850d04321542199c5190a163832197c0330e8e0f2a180c6db21ce0e7a150cf691d9905de1808d7e815f071c0e281c313a9007e0f181e10cf60d8200ec37b06f2292a00cc6e52499004e00f83bb00261f043be82a100320f1c3728377073d004e00e894d0032004c0e38cac803b0a8405783850032163427784fd04d600742cf83c7065e05dc3f4880c82ef0a8400c83c7003e249419f928502ee224a197c019015e1b5c009925706661352057c01d05420f1c00f801312ea32c41dd401d85420f1c009801d0b1e21340578cb110cd0076150826b00320f1c009801d09fa0efc1478265065e24943728cb106ee0e7c3b9876710ce12fc88b89632342242a197c3d7003d05de49282a104d6007c19e81768543004c2d682a080330cbc00c850109ee083c44b83c1003e124420280131c85027e373809e8b5b124400f4501803e0ce41e3801309223aca1e0c01f0026199a0eec435031505de00f89250dda02bc1df83c10a02433c2d681dd02ed0f1e1e3832f803e124419743c7803e004c24883c700c21a2c4118893112e072c37184d311051a2e009801f09220f1c7048223080a3bc2333c491078d18ae1b290ee8a03140427784fd09ee242c41c88df118a25b43fa880710ce1c8c4ba423d8abe08f2269c0b909a517762af823e89cf425c68b44d78d7e1a7a1dec6d909ad007e00f83bd09822ffa1dec01f1c5a0ef44a38861096a25321dec01f1c5a254400984e7077a251c4188861129a36ec40a88e90bba310449245dd83a60cc41d645ada5162492273cf1f1285132e0148c9a803f24c41de895507820efc00f8903219e251c32e84c912a21b542738013129a12cc1a887b50f821df43e385ad11ba1d7c05743bd87160e4431543518dbe13520a6c6bd0d3d007e00f8861129a053470b85dd12a2251c259835121a223a20a6c4b1097a3c7c1a884cb12a2177436a865f071a004c273894d11d224c4333877b0f9216b446e80af06d205321a8c9510bba1b5432f838d00260ef41e08c8d0996) (ReplayFast.packedGroup 6 0x6920eac01f201a05ea0d2c1a506c607540d281e303c2007c829809b105224340e485a906ee22a4144914306520c7418041d5834a078c0f0801f20a6026c0ea8829121a07242d4837709aa22a4144914283ab0d8c0d2c17b03c6078400f905311fa0dac2d688b082f705ec00f859d1a4605ee0bd81e303c2007c829809b03be07544548849118605240e382ab064639541a4829305220abc45181a521f222c2155c1e303c2007c82986cc834b131c04d839103c6077c373909f0ef61dcc0d283b70f8d07560f181e1003e414c366866682f7007c87c817b03c6078400f90530486075445842438a02007a0bdc26b03c6078400f90530d9a05ea0eac8231d0905ee0f08e84803f007c21b82ab02f5007e00f863f02f5007e00f817b04d607540f181e106fe0e24406856f10ad007e0bd81d503c60784497801f06ca0df448a856f10e1007e0bd809b03c2007c44e84fd03de23e41d5910f1229007e0bd809b0a06078c27881e1003e24541218e911bea0abc16a88f91d320c4c2fa401f83c23a1417b831b03aa24bc04d81e303c20d640aa8871038a0e743b9801f12ce13241d588f906b619641c881df068225f437086030f8e0a4c72a42f782f6026c0ea892f03c6078417b8243122a007c1ac83ab02aa259c0a288f910e213240e2831d05f21dec1ce42f783c6077c0f08e4f1d223a4c17b905111f10c06471831312210a263bc87e70ef61c6404d81e122020a245eb42fd8fce47d217cc09b0722078c0ef81e1063a3c0c7338e9305f20a440d2417b83aa078c0f082fd0602233c0bd84d307020d640aa884882f705ec19b83410a0613c42fa84431d990cde441817a86030bf40bd833706020e3219bc50309e20cdc2d6887106f2110c76683410be90cde83580ad066d110e0f18f68866f0c6c1bd844303c20a140f18f6919321dd43f781c50db6160c30c83370d11110e1bd83410a0613c42fa844310d90cde0f181e10cb2197c1ad890885fb05ec17e8337068213ba19bc30109dd0c4e0f181df066e0c4a277c1d5125e140c278892d0bea110e2f48ecc8647078c74e43018abe48aa17ec1d511620c040ea892f0b1e0e1c42b417b83aa05ec17e892f11fa0dbc0ea832311010bf617e817b03aa13bc46788a9104a134c36d81c92382315c22144ef83aa41ac19180ad17450c8e0ef8e551bfe349410b84051a690bf60bd809b0722078c0ef81e1113a21f419186db1042395462b8e851d3a02dc0e486ab05260d1c3bd8773034a47c408182fd0bfe0c6443c44d3907222c2221c77b0ee6026c1c881e303be078472a8e851d3a07bc1498291068e228c8f881a5076f17fc6a54323913a0da443e43018b5a2e8a0bdc17b113a0eac47c81e303c20d640aa8871013607bc0ea892f03be0de472a417b83c607841ac815503aa05ec180837b10ad0c061c3817b83aa026c191830103de05ec43a432383c607841ac815506b619641d5801f11ce228c475884f038a12dc191430183be378c0f18e6503c20d640aa835b0cb20eac00f81d5060205ec18f82d505a6399c73b8da10686191427b417b83c607841ac8155003e220444588430db607140bd432398920a248744301916221d445e8849064612dc16a83008757078c0ef81e106b60d6435e8cb2855707848a641d583aa0cec155838d8a06078c2788cfa85570cf41d541d5871a07540ef83d709f234f20eac4d304d60aac04d81e11042225444e81cb0b52075443e83b71086074422184dd05123792221c4b10966222c0ab85aa876f197c0f08375097205245b290850513160c14441d59036026c0f181d503c215bc3028bb110850e3628181e309e20f5c22184f90bea0edc44e88990bd20e34709812d09dd0ede27885030bea078c70983b7025a25f42b18978876f026c0f181df1c2604b46ce8de90bd236dc1db88f489a70aac04d84f109fe077c0f0859f229a21d44678825118e1b640e590f520e62ec48e984b1109222f40e8902102ae21640c7812d1a79110e0f181df21650ede0f78de2871b078c0f0836f070e21f42b78842855725cc15581e303c20dbc1c389090ade2192155c88f03be25ac15583d712de13e42a68e748557223c04d81e303be07bc85988ec8517085c69a409b81362364145854712510a2e14588d9013624cc0f082ab23d220dc2d0896b039247ac7358d5285570a2c04d8933118620dc0e4896b0b4e47ac6a980950c690a2e04d88d90eba24242e3892906ca0da41b388c312e60aac432409b81360a2c1db85c70efd0a2e1458807071a110c269854321e60a2c415891b103e24aa269c1df1a7a0a2c403838d0886077c03084031bce30fc415891b0396134c371892a8887077c2218403080a0cfc6f38e6888871d2c2008d391c12077c10b8e58871b23642a3828b071a1b9c83a87c10efa0c9c7ee438d91b21d7414584c71056246c47e81cb01720e3449586e324ae169c3da87bb210e1e6c7c687e71ede110a403c28b0136171c403877f101620ac48d892d0dbe331c3dd87e7210624aa405c09b0b8e201c3bf84f90516077c0e686e709b61f043be8fdd0636379c2018d128eff23643bf8880900f026c27c85c70516078c0ef88071102226461f831b064a414443c480783be34f42e3828b03be01842018de7187e20ac48d892d03962d24269428b8b8e0a2a366c6cd11520e0c42946cd86d6))) (q (q (ReplayFast.packedGroup 6 0x133c13fc5c9063606f436380490a3a09fc321813919fa127213fc31b037a06bc13f80f7027909fe2e4804906361b1c0de8759062e14dc67a851d062a175c1d5806918e6117c36084d1035e06dc4118c1f183a2f9c22580eb24ca103c2358c13241a0d7c6118bcb04b209fc52f82310281208e268831b0d8e06f43ac831720be0b64411845f09a2331465f8cc308d62a52411c31b0d8e06f43ac83150b92012428e855f232d1d6618d81bd035e17b624e813c8b93172418d87588b930c6c36381bd03da0c5c24e8571899e0b7661382dd1825133e17082d9199d127618d8f770bda302c1628c1284e3195c107423384e230420a5cc1f05be2ff2071c46b1fa1022e26784d1011640040718bfa80d3052c034882f009208cc870849c84671c4463d414b905e01a40248c7b104608646034069829620bc2e486b9035e133c1d88e250466190c034832918a508ce0a58831093a06f40d7920080d31724034414b8ae212c436086b90d4220bc28e86451062127411791970466052c2b886c10d7206bc0db859d075e0d7455c8bb51862477c65d4831842620bc28e88310b921ae40d784cf076238941938c52906319142fc882f09ea3f9a0a5c1bd07ea06bc0a583f90275208e03b849d8b92133c418414b87f200f41fa882f0a4a117c2e481bd09a206bc26781410202006c41188370bf213ec20c849d029620e6522862794821214524414b87ea20bc22f8823099e172401e81bd035e0504080801b0a4a20dc2fc84fb0832127425a814b16e60fdc417831b01ee17242678c7b0092012c31387111b5e2a6419d8e24906f20bc2e48645068231ec0248711140612d454c471183da1c4410f8ba09047172441783f5037a06bc0a0831b01ee133c5b48a43038e20dc322804b0862208a41bc4cf09a22d7c5b485e301be2db2418ca03153212d454b45718b9215c4935482f8b9212c436086b90ae21a7c93545718b92133c2b8923f148915c62678570905b02744f144078086430a09cc1bd035e101c09c482b81ea20a603880209047490c5ef84d1099e2d7c1fa8be108d60f945ed45ad839a121430085ac8f9712145bd45c9896206bc0db84cf032202b441185c90f96209656f84b315ad1f2e0db84b1035e06440c780ad104617243e586b9104a12cc1bb83af16852096267838516dd1f2e92184cf1986108421b8cc1199a12545b78ad70b1a2daa2e4c1b7096206bc0c880ad099e172456c882508421f2c660482590460e145ba45c9904612c40d781b7031e490c0c880ad1986209421084370b921a1c573827b183920962678ae3070a2dfa411c4b1035e06dc0c886c10d7210dc35047cb892a2da22e7c5cf0f9511b660f846d17cd1276678849519f1038e67f82eb1839022e04580e31801022e045849c80db0114023806c90430ce430792670caa14dc85a820d027e3dcc7b1481f8b2616642824479811e04cc647411588f2045423d43c58c420f14408c7870f061f8437a8810903b3f4c867470d8ef21f9c36b85a9251247d438685bc903702748c7480d9ac2362416a8d86901719bc643470b8e16484a401c4e3004e200c39c48078396034a3eec6e30b791e8668a91791a611d567d684188e37072c05b86e30b521e843cd91050eaa1c6c3f1900f0532035406991f50b7a011401185690a0e087c2c887dd10071c1c035470d8b1216342d481cb016e1b8c26383910ef61dcc3de87191fee495c26c80d501a6403c14c867f0046087c03e852d0f8e187438647db9b6a368c16a8d908eff3fcc93b47758b5200623aec44302751d2e28e85fa8e83146c2cf405b80b61f6a38ec5590aa60eaa366c6e321511aae19481c9003115fe04e90c4831b151c0c64091812215fc1324689839e410c0c546778582384a333c1ed0a7e14dc02442d79c660b5c70a463f839641b231ac51d0baa19142fc447988f22e3430882be8c331b1435b864e8c0b14dc0ef851d0c7a3ec493c857d0755171e012806a8a7314e490845ad86522fcc8f9401380264ae22d5c0132565165e00985968ab7004c2ad458f802619da2b7c013251d057e009815e8ac7004c38e45478026446a294c0131fc9141600992748a03004c8fc44ff8026435227ec01322e1024e009809289ef004c89044f18026200a277c0131721139e00990e489ab004c7ed44d380264072027c013009d13260099004832b004c0ca44bf80263fa222ec0131f3d044e00981128887004c7c443b780263e2a010c01300410eae009850486071ddc3b987610ece0c0a1c6d1491bf50d961698ea2869315348f64243838e090a1a3c1c907490cde36d86aa865b0cb425f43238b5220b2189c1cd1fbd0ac608282b0818f031c67743018dce41d217dc52918090be63378cdc85ef0cc490242ab8392450a0adc15b08b90a4e304923285231b9c869424780260a3c04d905c848b071c64f42438db2334a0eac31b1ef50696194903283430d8c51c417b89ce37746fe821b1a29007e0bd801f201a07843a081a5064607540d0809b0722078c0ef81e1104a231c45880b70b52072437290a51d0a395462b8773068e0d2437f82fb0f8e040c43d88a283ab06840d2809b03c2443a0d0c1a503c6078400f9053013620a412188a9121a075447e8dff229a18fc74281c90b0610f42158247048a214475e81a11d810a266b7826d1ab906960bd801f201a) (ReplayFast.packedGroup 6 0x1ffe3ff8dff1aee09f476548e19886468c5e748df8066364246ec6170629236630b90c89193074c1c98fd91f0a23223c6c8c904691d96233876488b71e3422d8bbe8cf319e433a871c91ab11747f348d3807604fa467c6dd0c611b7e36f86d51705232e28a8519211e392a2fac4c90be9232629b84c4918f0a7411a48c58d8a1adc32848c38a0a1932460c4b9146122f61ef859e917716642c98616917301041f148b780360322233c467153922d6361820891630c2c0d748ad85ba1312454d22f057d229690f81ab19ae13cc26248a38c2e06ba450c055041d2276246929a91330fe421f46158dd211b208acfd3022915d62ba867507550a9615286150755225e301832118c9225627d8266912727a44f389c521a2272a447c9e1096627a230cc5ab0c31222e0e980e691132dcc5bd84b91491185e30b86130755220e0af84ac91031ba4147809b0c6e14bc2d5487f899217e243ec6370c8206ba2d8c1cf0b6121ee2bc83aa88eb023c23a4879811a0322438c87110f23d743128f5490f3188c3148f5890eb073c0c5464f8a0a193a438cf331e621884796486f8d660d72436c4b9148d1a76374869c90d306cc0d5818e830f00a49138b968303061c0c0814a90cb21941bf837d149521965a183891459060e0448183229d218660d837d06fe28220c1c089062e060c02c840e8f4b073c3d242b985720eaa42cc50504b9204631088111729215e099812309a1214e09981230295214619a922088f3023423c484f860e4882424cd0109e1211e2a3814a908703ac01048178d021a1c766438d902e0e3241dc83b1ace141c6b2483b8a1a144c6c748378dd212fc34d48318b4e4232417c2df05c63842411c4431f89097e15a825f004120867088f791e0120660af84aa894f163c253481785d636f2401ce891dc51f4e8de8eb88f3b112c15f47599c1236b41698ea08e573e1c35490008e4f0b941738db48e230b641638e9c8e130574368c159004118263288609057d1b3e1cb810f02951b1e19c860f09221ba495b86510aa615642af85ab04ba16bc41042d7908e0b5c6ca46c380b201540a545e181e6178465246c181ce05f40a546b988fe48a48814667811e052a31cc65f06ea4a7a302c1d120c917b67088eff044a35022edc341027d016e1f8840308fd0106020805a8bb301043024539808214e223cc04108f10eee02083ba8b93010494045b180821c9a1efc04107bd119602084648ae3010495e453f808218e2092c0410249098602082608a5f01042d8435780820d5a208c04108211406020927e89ab010428044d180823e02267c0410bb113260209278898b01047b3449d808245fa236c041250d039e02080e688bf01047dc445d80822e2a225c0410bb5112602091ac881f010426a404f8082013a1ecc04110310c5e020881685bb010429f427f80823d8212ec041099106fe0208fb0837b01047d541b7808211720d7c0410da1052e02081be82731e748c340e1839e250409e408b8082077c34886950b2614fc1d5406d80a208c48584069870232ba033c52f0f85014e2768560809713d42fc404984fa2fe2020c40f0082012462c82e500a50126207806700820c5c60585d701c209fc045804900d231cc614825d026e307c1f88c1d1832308c60b80e30a2200cc212404180ce103c18b806918e601045da8ba1175a0b942eb8b9d01d648345cd927d00950106070804100ce012463d840f062e01a4639806d0272012c5f68131192e34145f0413980ce103c18b82e5198a191c0a5852500f604e465d406d98f6019c024821f00da103c18b8c0b04fe307c0128647232e14940358c1702731c243c58b9680830384033840f008209fc07b81388083038463d80670092087c020840f062e143409c80f7035e1b0c0db85510f9a1f4c7cb873b1786138c17a827b0e5506de10f806d081e0c5c2688467066a3ddc401827b193904e6241844881c3019c28e840f0c8a0c5c8cb8c4e80cf320c0338c5880f7009c022821700d5019e22f85c3081e0b9c1748be704ba305c28a806718f606dc096862117421b0c5ca8c230f0e1a0c92f406785ce097460b82e917ce0c5c605840f01c21e04379807b180608bc29b83072072019a070c40f172a06f203dc2e705d206dc22f806707e6038c60c406785ce2e8422f82e704ba305c01482e917ce0c5c60580eb1712170c045840f027201a463984d1098a48345e5846d172a1e043c587870de61e8c38487af093a112c60182dd008e1224183893f161a114c1ec8b6100f6019c30180e1056202e40e58cbc893b038c1f78c1888bf022c60e8cff05ce330a045c44708be490c045440f8272314a18bcc59059a301a13fc06918e631ec5f6804b00922f2c21d8c17025a2e8438891de84bb01a42168c72837b04b45d041b7827211b20d7cbf700d231cc025804918262f6421d8cbb025a49745da414b8bf2175c645413984fe15c409c8c7b043a012209cc31b036e04e40d7814a836f15c428e827f04260c6c36786c1037a1ae40db86c7093a33d418a83170bae49948cb866707560d7c321825d104106be2418571063606f40d786c7081e07b418b85ec881f15c418d81bd035e012428e813d0ae209fc109831b0d9e1b040de86b9036e1b1c24e8cf5062a0c5c2eb919724ca199c1d5882104ba0d7a16ecc1d08d6112a13fc27f05ba)) (q (ReplayFast.packedGroup 6 0x60c7c280c11ee606b474a85d9034906b62a18095035a1d94530821b94c626643158a5a835b014c39a8fbd0c4a1a92060c8c51252150c2ac81830436297c7f781c1035a073c06082a70546255c5328a5914aa298c52983250ee9297e4ab8a6114ca296452a8a5f064a121475949298ab23e140f080531252444c7f0901709e24ab41548533233a42dc817801b057d24a6462813f0a8615640c1831704363dcc2ec8929034b29845328a5914be27dc2428601034924a623391ba8bb30fbc5c6421b918a060c2ec90590ac2147c10d8a6514b22954192883e8bb323142a18183043629845328a5914aa297c4cc81c90bb10c5e0f0803b0112485c2218316899f133c49448c58306074c7f883b10dd6014c233907122a9176619287a88ab306ac83b418382722e240bd8537254605040e78183002e0034080813e843729c43e9418382f614dc95181410356086c0ef927b2162060c82d85590bb22e0446245d98d4a1764410cf6b16922d94766418382f642c493d8537254605040d58f85027e014c0c186a50d8a4324312c6bf20dd060e0bd85370ac214745d68fe124f64a8c0a081ab027e060c31283ef171a2442312c7d3104218941938b40975b04e40e98141021a3f6493d817a97132e247594ba38e7e10225d0cd3f1a2a09f46854b9f8b260eaa5cec51d0ac11c7638e8b9b8af615f40df4b91a36a3dfa5c5d26f1fd611525c4cd39044238225c0c5d709a509762ac825c96ff1cfc648922896f70364197425d8c7a18cc12e84c90e95046639a820918fe082c08c928296db16a487d435f81e20d7a5b2c2e11bfd2d7e7108f2d05ce3d12160c0ef05812d267b58ea8965b476c7e992948da30d6c1ae825b0da12c365228b3d06ce2c924a7d143074a2d245c0401d803a253a562c0df15892b8e38c8fc292e313ec4b84ad79586128456c4a178b52169c50b4ad585ce0b3478c4aa38dc61b5c5ba4a979ea20bac6e148a38d2a1a444514965836225920afc15f095d2a56542809f153125361678e9a85d30ba46c840ef81de253253fc6c90d76195253ec67108b9292e29083df0d22167a51cd0030bae23fe07880ef11fe0af2518c2e5144d07f629681fc944f0b4c74e48778dca21da483c521120d28566ff8bf91d79282e029913492b316ac261482f905e25624e5cd01099120be4178d9105c236d2174c2e91c2127161cf850d224d1f6e3ed8e0c92ff1a4c326449f9c12127c750497d8be209724bdc57d0af621f2483d2090b3d1f6e4838db08b7f0e5c30783de871b0e343ed45018b7e1402327c6e90c9d228e1cb88a292f30d4c91e82c2805f00d4017464d8d7a1acc32649779cfa383a4baca5d0a9a2b72029c4f500a50da653e8a8506d22a7a461c6e9118525ce72d8ef70432382a4b8c4ed0b3d25b64b68ed483ab075487f8eb70c423aea4b7cd811c1a09e4764402f805e35724b6ce57043238024b5c54d144d25a67048d7d04f23b124b3cec51dea0ba46d643659b620d9470647bf8f7e3e7490e49658352062a464c06d1191060e90f818284bf078412f46c7872e1b1a045c599011515fe1be857e8027007c0094563803e158a26ac1cf09a9258e1bb8a0a922f219448b48a5853622924b0c5411ff908ce2898232928f251c62846df8dba1b7a339c1c71f69031e08680c682b719cc0ad42dd83da0b724afc6dd238502060ed8080909b169c426495d8dba420a08dc11b1719256e0e791fa893b15cc24e44f783c613da4accda51bfa0bac75d495794e2209a474c8e91d890ae67008ed704fa35e20acc159057125566d48e0105a63a7a4a8cdfd1b4a0b4c74d48dd9db238041758da881eb175c07a431585ce0b4470c4113862a33d4089431191ba077c188494f96860e1c51644ff99ea13fa181c2af02920c0a15cc01f05720d7a4a6c0f10295251e1fe82151809250e08891650d92140249fca7515562aa48688a7e82f344940bc493d96ea2c941b48b3c92771b542f4862c92732aac1c38a048573096415c835c834306849584937876e11f2494c929202524d60478268926734ec72d82171c1524c6514911c925f0ca4532492d863a2952495c60d256d0a9615281ae871b03dc1c64917922e33cc566424386ea090a145cdff0516395207ac5d501e924a635e82a4918714144618691035d249e195832715950836361820c924b364410c8d9e9243132489a491b8d7e1a82061cff70185245e1bd83791429245648a89171c6208846a749178446089c68c49159e62387c1128d4692232b744888ad884370ff448a821b042a2e7a48ac3fd175e085c606491383da082c16ec3fd05b924462428ad486e32c741b88a2c921f085c72a490d82be12a2139cd6304e637da136c27904da35c2485d1cb140524261af81590f3a0d6a137ce971b1a09bc717490785d63bfa09cc1392389140628092830755241610a8e808e073aac7578eb51d363ac43818dfc920735b46ae49019c023b6416a8e9e91ff0e540a548fd8076039a47dca0713f60c944ff48f989d2419a469c8d309f923de544837d140923d62be826291e715f40d748f19d5237f413d8eb891df2f3c63e827d180923b67438ed691d737fc76482251a6923a6779827b1c11239e6ff8ecd05d6369a472cdff0e223aa21f5cc4304da3012144c3eb051209e41398df091c309ac87588e091c73aa46ba82791bf9) (ReplayFast.packedGroup 6 0x90c8788a8091e73364632860313f51d5e0e584db0f721fdc2ce85830eae2e1c58c860318c218ba3abc1cb09b61ee43fb875712be4b0c5ae4757955a29e4301920f0c5d066e3ab88f30336071c4ca8981130e264c8689019131243c44c248f389b624bc4798992925f32dc4f348f3932a257c4c04757935627d44cb89f312be1d5a45bc95f0a9a331c45b8ec88547091c15148b791e60db459748ad82ee29223abc1c709b517d65568aa90972281a2e4c01f125e256a2dbc9f1139243444e6459b938627b42d485b68b2f3d8c07388b70201133e0c8902512690da601480331a190b5e1508a531bf606d61688e10824b04940da8bcd04820c6c16b8c2d1a7a165a16bc125179a30b411c41b5979a049414e82510b3a09ac69e8239026b0da450a4125826a04940da85c9179906d609a84cf0b3a2f34140859b086612440f683fd0dde17d41a18131060e2d42092c4cf08662f3412881350b3a0a0413581251a7a0aa47b68931092217dc9078a5a824b133c2198bcd04a20e642ce8281053604c4248812503261bbc2fb81b503420b5a267cbcd026a133c2048c7f0b9334f4120831b0b2f29a45428a9b232a268a2a0cb910685133e5e681350b3a0a042678d3d055206cc0d5843303222eb2267cbcd04a2102409a859d03c23fec2a085970eae17541aaca51054104d65e682390b3a133c2e4849103da0ff437785f7026204d419a838d14620d4c1aa88ac8b93133c5e6823903da0ff42ce825103fe124437785f70b9204c41c644cf86822f3411c84090cae1674377854103da0ff42bc81e10b36133c1f140a5814a02a40104a31860e48c2167c2cf146237ea5e6c43705052f2e4e585f890a3214411c4bbf86c62bb25ddc36313f92ed658e836d14592ece30b8b48975f2fe47674b518326007416b42118cae08424f0cb5113c22cec3f48b6a975b2a7c54c89a3150a4a245014b918236119a5c4c2470d492e067058bf91da52df67058ef7044a34ea4abd0130d92255a5b3ce551a6a477c75e4a298e8a460a4f5c9eb14512d6e1c983950341205636e854d102a18b25a2caad070e281a514c2e71aaa085c74049eb85ce089410c8d2c8343443451481a0896f12e425b8b7d168a2d6c3f489ea96cb16a43e44b5f990a008250bca1721f52b5636f86d90dc62e1a531cbf915aa298a26bc6b709ad2b565fc8ad4829b1ad40a64b49a3520d0a0adc15b057506160c2817f02952ca65428a8f1346493c54d4b1585ca0b9c6e545b79392269c2db89ee9517117480b4a639c563c4416a8f508bbf45a453b85df2355297e5238a2d131e1fa451d49e996862de45ac87e913d1296e7198bf91ea1294e16682e71a8a08947914a51a3922d0c1b18b2894471f2c25c862691ff23fc8a1490b92162a62494c1cf125127de9558fb70685255e088847d0d6a255a4d4c1570951257e2a6895e92af1af436282a4925f06440a984e69253064c8128b8e899f133c2cb4927839643d247fd0890b7121de5168a47131e21dc51d48fb8cba446247bc59d0bed23ce528836f14450c5618a8e45059a3c82476c6bd0d8a1b2415248c591fe0afa426c88916822dcc5bb884d16ad218629c83aa8f972d9c3e58b7490632c445b08b25239a2da23b2c9270ec91a2616282d918111a063408688905b20b452244af8b1e12ba190c32106520c7458a481b8052011464d432196120c845a048138396206a401cbbb10260eaa3baceb91d5637f40248d748ecb24bc52c4735958e2b941928ab28e4701040a5808d00411a0605480a5088640d2333c08d0ccd00460088c36815702ac05384428ca313448a74625835a30bc52c41dd83ba063a2f9cecd1d961a047634371933e26041c089aa869b485c4798450862326c404f89b8843715a45e641ad870a0ddc546418388620a1a0bccf2517f2387a060c0ef057d024e10d80930182194c2908e37178e05e400f8593118505e610d80930182241c32940c1830629741a68bc70ab2060c7c280c102f2086c049818306e2043c0d68521232e164c18843718126060c0d6801f02f20d3410d8bc7030604fc7c286950d2214847bb835d0b2614042338eb31d8a23ec1be83708a03044415285010d8a4a747be4179869a086c0498bc70ab2060c09f80f71f0a05e47b987a514e2119c2fb8b5e82f321840bc88710a4248642f985d12026119c762417990c22aa450389a915162ab404e84b902f2427a1a6c3d70c4a1c8c2fb81831fe20d32312c1d3075a074c0a0810d1fe2086c0498bc70ab204fc5c885d9807a039a1a6c46722a90a9e539831d1509086e0c182a7229a29720d6c1d5153906960e984fc81833dcc3d281a481270d34060813f178e060c2ec83d7003e18940d681cf01fe050420f8092835b007c31285830a8606b41448a631332296c52c821b13ee41fc0b787e88c4b146c2bc846f0a0a1ba43288a4b08ba16aa2ecc437069b03041eb82a70a86060c2ec8e9514c2298c4cc8a5b14b2086c37181cb0b4e02e49368173004616f47f687eb0fda1dc43be9091214a48d4928834c8bb3007c2ec81cf014e234a2ecc18301820f5c04a82a70a8606b410d8d2f086223b401483ef1006477491a42a7827e156418b81830ffe29720d6ca61154e281454488f710622a42060c183118a03047f0901720b214cc85b81a588ce29c475940c19252231409f85430ab2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17dc24890d923c20e647b181a1041e129c47081b3084e10147208422894f007c7c2817b084e108e48588dc826b15bc8f0811711de007c487807100ea17dc61284910ba6175c34086d1034214d208bc56f11de148400f85f70922482417f8c2521b2174c2eb8117084610e421e83d1094e0a0c0ac81351172040209ad1e1121e23dc0388b5e822f23bc86c8c250bae15bc08b820b0ba609ac8f085f724121244290801f026a01c403a8689125e04744998281015a1d140d088e492670a0c0ac8101004222e404681848d1331443448c5482b3006c0ac8268925f4784340801d0a6904d68f08f8502f60d7409a490fa4b204fa47dc94d1b4923de8d781770342198c76348f38392476406741b594c637ec0da8a148a830e344b38ffb1a7a1502477c56f104123b624888a4895f0a6c43c4427884e12bc26148e180ea049c07348dd9c5e3c541638f2e9173073c07f8f75112601c40a04179922a05e2452c55f0ca5222e047897886bf0d7c615457580aa15d2421c8e111dd1fee0d988a48af715ec3fd41e383c6210a43dc1e110f51b06371917a88b713b422d45b780761b0228bc393111512de1c6858312e2245c09284b70b6d10462d185a50f850f167f08656870b2b6c4da8b8b159d0d5e4b4914084e70a242bc8517103a25c43a0835712de188420883c50a5a0e1472a426f8e7e34f2136c26d04e609ba45bc483086605dc522809f1459004e8da8971002522b61c3838314cd224e2a3819086d70e0c4b1836b143d0d7e1bb836b070a2c8215ec2bf06be0af2444c19302ee22245228cb1145920c6418838306f22b1a418ca1106ee28ca0ddc1bb106122265068a1114260c4c4c145098a120f1243bca8f1406268c54d8a9d0172169c36e900890932d0404f8b729063404420491e3117120767088ecd04f23612078c2bf057a03c4813481599520b023fdc29f19ad184e19a91b685a30b446fd426d84da09ba08bc4f50c26045a3cec24709ff134c3524207a312081c36284fe8d03073c34090490152208a340c1cf0d0241248d9875780ea20a23a6c6b511d91cae0e58ce08ddf286c5248325145918be15f81590579189e2018401047d185e07782ba8beb1d848ad45b79b8e38bc1758f5a896f297c25b89e8832f065c77b45758536082202fc5c91eda017a2b7c42f005d065e69d8e0b032e3b7a17ecec90c423b32071c3fd18be038c633402f805e101417e455797660d0a29acda7144e37fa285cca509ea334217ec2fd0d6e41842ab44f9831a14ca254cd2517590ebe00f813300e210cc03a812d086e063429a42a3803e008423c82a285fb00bc09b802f003e1674219843709f20bf447b8641026601c403a818d075e132461244118a162fba1d7cb5b18a90bf627c841f086e10cc2ab833107ae0e4c017801f00e201d4099818d00ee10442ce831b05060ebc23c86d30d6a00846dc838d1fa603bc07884a910f243c414d889305fa390c3e5883102ee189a17ec46705f9155e27c802f003e10dc038843300ea04cc0c6802f0a6b018418d853382ee21da27cc12d005d112e12982a288230fc4017418b8822062a1abc8dd14ee24021aace111cc2085c6a042438ade4592017c437048600ba092c81d057900be01783d7024a00bc2ce83550b063f8480b853508660cc4135831b03a641641ab917d1266112c2e48f6d1eea017a225c7cb1112288c2f48b1116e2180c40a435788ce45021aac33b005d090e2008124805f0494200826b0486007c1ab812505061674135802f092a0d540e7843322de29421aac5790aa6068433c82510b6609fa017c357067204943258645005e167428d8537041e3e9c02a801303da0ff4141829d04a2112c1aa44959bfe34d44878a1486af0494017859d202e14d420f87f10a3610cc29985311fc213e437785831286014c377834316920d5c494872b095200744f08ec11d8e1254761402f824a157c2ce85f7050615e40178557039e10cc2674557805e04940e7843307de031c2e4402f866a17d42ce8125045e007c2ab86ef0426146c13583ef109216dc1ca857502b21e7401745b784d616da2fac59d0506084c13582510b6f068450a419b8336316a2cdc617056e32cc817424398b60bec0cdcbf9180900be4808517005e2fe468a8d211935049621b812520c21adc0e992970662066c12185b70906166a2dbc4090e7e10cc7b681910552054c91c459b824a066c121859d20c21b4c94b833107ae0c6c44982fd0b3604c421991ae8b372e8c72842fd953a24fc0e584db0f721fdc907862f0c0629ca121c433220d066e0929061252e0cc41eb859d0b06066c121848308121cfc2198d3d0da62aa453a8aa7155624fc548838f0c06355c26685a711f62a92121d29706620f5c2ce85830636090c2cd82fd149e0e1c7628131086622b217ec31b07ae0cc494b90610da6166c17e85e916e2153464a8efe85fb2aa453a8aa7127e180c8788c4714d60bf43fd459b95562c5c5c18b850e9a22dc8788b06848727bc2cd90f10b6d066e092929706620f5c2ce85830636066c24184090e7e10cc1218d3d0e7e1d5c5a285f51ce635348ef8f4e8eaf32dc50142438b3a34f454f419ba0c21b4c94b83d70b3a160c0cd81cb0eae090c5bb8cd918ca180c50e42438396136c3dd87e723ea090c4af90fb25861ab451f83870d1d090e4798a0714da) (ReplayFast.packedGroup 6 0x1ee40c480ff01fa05541ca81cf003e091c12d818b09f91ee63d0818901fe05541ca81cf003e1ee4224818b0886095c3e5c2d701251ee62ac808d01911e860aa85df06b101b607f80fd092205541ca81cf24ce3dcc36786c3048e21e40369015235518267bb86088f1b0ab482d475f88023b123a2c02d043227123a0d0c10fe515de28385450aed0666290819919ee21f4650470f825a384a378c50d0da7089402385268da303f400840a380fa3e543878fbb19be028c1ba8c108d770e1c1bd89fe85d3239c39382e88d6f06bc1dd912f03291a7e89785f9032a175449b46898cda435a342d099201d0c7e08b828c854f0c7c15343af962a0eba10bc045042e149a291d2130fbe304223dc52300b61a12232c47f08f61ad435e84ad08c91a1629088208d0701dc2e4468193be027441c45f5839e46c22e4c23f012516fe7e991db22e9166e0f683fd03be25f20c3c227030d15f63e0877d0ebd15de2da886a8a83229404945398ad2093a24ec49d0e8114ce06e9079182914c687183228a5f1adc48d4527804e3f3a27cc1e10886099c13282470ae1135e1d58a7d08a112de260819289530fdc02d40c9809a0322253cea31a6208946fd449f9aba342c1128d8088eb10bc02d446f89821a8a213d081233e44221f5c57d04c90f167ba902504c10ece1ae922c875f2a5c715436b860e2312184c309011e052a121c96306d6090a1d3c685102e3c021cccef90d063bea1c2c52d03f50d5e3218a0a86a74ad4329433d8ffe11d41444333a09e233a18fc327063e2c2217fc07f08250bf61838cb919490b5e3c6823e8287232c0a142c3864e0c7c558404b89d2012a15ec67b05790b0656c90f315850af68a591da811f023c1a9889505810a4e1a9861684f31aec89c42738bea1ee2121cab706da28320fcc02f050d06ee35e86b3149506de1838fa681df052c077888a836b180c4e3418d91822d1a0a6c3331c02143476a41159dc23f4472e405f971a045202dc05b00ee017a08dcec5059a3a82041c2cd1b45017e02f8083029a046c34886950a42016c08b801f0abe0cf431b85ef0812090c1ca92408237053402f8521022e17e42e885d52026046c8758c6d18aa0fac488411b80b6053408b805f0a4217e42e885d5010610dc80981b50d2a1a4434c8213003e272c08d83ef06ae031c4888273023e135441c838316cd0536041805f0d3206ea02fc18d03f2020c219805b066a017c82c81170cfa084c2c1801f029a166421b916520260d5c25f83d307de3f4c34f86d3070a24043d0881d102225ba08dc4090472488c13c405f83f210cc08b805b067606dc094811f042610dc1ab81b5122208e45b383ef06ee0e0c02f811a836f10cc02d833b063606da13cc409047214e432b83e2836f06dc21b827383260bfa0fcc4330377016c19d831b090604c40dbc117086e22220dac22f03f1020e08b8971184a020a0c6c34100b5020e08b8437083e10cc041805b04260cd40c68971036e29dc6b981b50542207413c82d0836f256c25b418d863604c40db40838676016e0c6840500b60634322863b0c96020c00f852908661a7a041c51b022e1d044b888bd08de15dc2df839507fa316c0ec83b319022e9c6218c63008a2e5401480830f021bc406c82c3189a0b54602418d83760634139805b067e01d40388133025a018434c831b086e158c299427380b606ec0c6864705261a4431b86410a42007c2048243176e315462682cd1809090e1ef88608377016c248818d05260f74305859904e5063608b805b06720cfc00f81bb025a04cc0388075236a10dc81c8433031a007425441bb80b6124419c858308120f4c0dd8a9b151e268c5518b8a836f10cc21b82bc823728dc5198485145d030604280c880b7007c02d82fd0236148416b80c10fe214c4451834281830bf408d86950d22148402d81170182007c2048343072e14e42c988bb114614041d581b7203e417c2cd8d428237016c08b80c10636007c2198343021e0b5c08d85430a361fc480b8fe107de090c029843723aa24a4594917d051620e41c1891085af016c1d7411b80b60d0c1cb811701820bf4219831b0b0610241cc8129086e164c2cc811b078a172416b411b9a7a046c2338a9485af135c1e9801f1ff6417c29382a50da60e1416b88768733030402d82fd0b2616642a0840885fb045c4b8918300b610dc219831b003e0bf40308133025a01c403a84f885fb016c21980c1086e0e6409481172226160c1d383c50b92213400e82fd1d890e9e69e862516cd0e6608b9113018210241e9805b086610dc2c1895b109a1b7c1c2886502ee297a17fc177107109ce00f8b9e84df295c5338a5521a2299202dc11700b643e465041bb84de102202dc4370866030408b833120c2074c87c86b5222646d44b8827100b629dc0968d3d093e09cc52e405ba36a444c0c981bb12ce048c02d84671072244469283890f95030621b82ff21f2030417fc433063604c415ec193116d03061c98117086625c420184010b06418435983a723060cc40988193071a0af406087fb1a7a21dc52e428380e21d7208bc59d022d04d62d585050a5d045e477856f022e01dc2ee85f6822f045c1cc856f11de007c09a85f709220bfc05680fd01fe0a0c45c824704a6110c0c242ff91de15bc08b8135184a174c2eb87f32412148400f88d905fe)) (q (ReplayFast.packedGroup 6 0x465c69882cd1a29032613d8d148143432419040679a6a1bac3748d1500ce34dc28e8d1517f20b341098139009a059c6984067a32e0b34698404d9a7a3904015804d01423d9428d896d1c1a04dc721851905d63a3477e82e300620f2c3c28fbb04661e04169821b0ad20fc436b86f31cba076463a8c79022a3b84235847100ce49c432d85a70b9d028601580a1085e3b52050ce410786016a015c51b1a7a390403081371c86146402680ef120625b40a6805b00560f2c3c28fbb0f0e1ebc3c587130f021f3c064807d1d2a25dc0b5824d17aa028405b854d0c7e122a077c07b1a7a390407d896d0a3200cc0a68d2510ae00dc026801f00e2016c01089771d1e036407740fb887a01ec69e8e4110ae013409b812d050a461421d85b08193393410c8df0809b001c69e8e41025a0ba2003c07b042634f472084790a32007c692800701920b941678e0d009a09ac18f8037175225dc038851b004225b406c8fc1006603be28c82e507960cbc3c2816d070e3eec4b98be308523812026c07b0bae11e4091813304ca09841848be5009a43e41a1807504bd032603d80071a7a390423c80c900f6390469e800724ce349428c8123026603bc167400780f6349469e8e41026604b40039267067e25ec07d86bf053e220442982930f9607f207dc07b1c82001c43e80fb055107f60d08359122d03ee69e8e411a4a146409b80fb12fe20a416740fb8162390469e833f1a4a14640968e7b00c225cc434816d148a28b41e3898e800f349428c82cf03fa13b41098d3d1c82146400380fb12da053469287d1024604cc1a1830b05460aa417a869709be0ad403a824689bf498c0d080d909bd0bd603d81af0d2617da151c07b053e20520fec07b000e3904109801f03fa175c39484d321f21a5c34988b1068507f67208213003e20043e88e4081f7007c292912f0bee465c87c8556800f34f41fc80071a7a390428c89731a4a05b44b6814d16f600dc03882a2800f14644b98d2502da0a3c481802b0a3625b40a68be90f021e2c7cb871f0e2603ec2a782e5059e001c06c896f1bba175c15f82f503f9146e1fc8d3c8a3334f4720812d124a36c2151c07b054514362248d4289bf058c1974497839e158a0b5c16b092d0ff603d851b0c7a18cc2aa83df0b5622f2134c9290819056600f83ab04d219d40ac43e985b20b1416d8d92872f0e2c1c88af0805b00b42898522872b0e445b2435984a20d640d98740872714b439e42e38a26143477e42798a32383a0cdc0b7100d038e23586f880f7213403d8861190101ee602827900f6210c3a28bcf005a0e5463b84df0e661bcc1718c5103360ff40f68397072614940988ce9068631b41f480e290c330145d592368e8b0ff41ca8c7700f62f3c30d8744872b0fdc0cd42e3872a0e5c4308c4d242a21846268bab05c62faa430c2c718090b8e1718c80805f00bc146419b833621365f5884d176e32041758c04909b31341698c04833709e403d8843033520a62fb83d724ce007403692148df31be490342dd8d261a5c16e445d88ba195240bc6e50741200689785568fa343e464a43b593fa25ac5124067876a019a184c30911891c4675488211bfe1c4416f92651b4d0a662d4829888b713ec22d45b780f616da207c07b081d12be02a84ae89ff083c27a81df09d213fc104472b839a1caa360c1cb0d811f367ee894e8e470784391479d872a2422281c52510fd116e281845a8dab007c3ce465180f61942358c38f0daa180c35847a7803e073c4494707851a245a2e3d02b0b8d1aee01e8f908b671aec546837914110a962cc84bf054915ce2b985b28da3283c56f84b915b1160680a8e370b01125e01583cb0f161c7c36884968a9f00ac2a781690da3002407d46c99e2e40ac3d3453f844e18a4816427f8a7e09fc049415b858e3a9a092cfd3024a433c0ad45f3846e0b7482043b78326283a1d3c39914cd01060108041076e200423243998be60e9c1cc46899caa34d40228d351d963af42d7c511099511f62d78688873f11f44fb86b520c10bee35a86bd0d8a1ada03dcb9900f6301491b8c8084f30bec096894680031f343e887cf0e0e093c000806a80f70ff413c86d1102e20a46028c7718a22e9c364861b073e40ac03d4829902e04b462848178da209e41cb83930636205c0978a7f14e1205e13c831b178e0e5c1c9849114e11b4636888170c8a10145e348178da2101413c8bc70d930e5c7bb83fd03da1b241c98b488da30d5c13cc3fd03da42b441488170c8a1b4490682790bed20a661983fc84f309e440ec43d00b5205e218821304d6066a39ec21f0e7a2f0a159c6610566451a408c06d232d1fce02f84628fe30a7c14347df8a0e40b23e5c7cb039e124482480ad039e007c43a91b30eae40423e5c3eb067e01b40e784912266485455c85348b63073c00f818f032640440438151006e20a21f5c491039e04f404685cc80db073c036815503b9095e4f1913113a5023600f80aa80db055407e80ff00da0ce408f8571048e095c04685b119ae0fac27d8a7706b91ee68ca8a848b6301b42b7c0ad04b715bc146425780da0ce43d0406d872a055412b845f00da073c24880fd01fe062c0428f6c84af095c2488f730f41095e0e7839502aa124407e80ff031601b4044808d04b6095c36785b10f95062e00f804f09f901b6248806d0f42) (ReplayFast.packedGroup 6 0x46419380d395f6270400583d715e207241d28ead1d661ddc23587611d62473c23181e880cb270400583d715e2072406981171602150c20283ef07ee0c9c92780191a663ae47568eab0b4a018c03283db0a2210920f4d05b15d5059e8eb840d20b5034e57f800b01a62c143748233160212444e0809b15ee059c03c86bd0c16207c0f4807703e20d0411d842d042107c603c86bd179218dc2e441e994d2244c02641678dd2150c20285530abe14a40b9816701260c2425885730899034e58086e31382131c005823315d60e3c5578bd30b1a28640368aed0cbe2bdc2d38b8b22320f4c2ff86071b722bea059c43900b5002e58181f115e20ca458081f115e2270415587790fce002c3458af680172c040f88af105ee2abc57f8b0313820c4c2428afb0906131c155877b0e321ddc3b0875b0ee607241cb86dd0b16161c24d854d0a8a187431085b514d21f1c0598377001502ce4e081cf143215fc05c8af6801701dc46b88db138233ac8f1833501ee2bac17982f1056207a413e85cb01a61cc405a80b300150bde57b89c116022bfc17b81cf03e22bc4581832d14d201dc19482ab062612849278777090612c4310875b015a475c8b7895b15d62bb407b8bbf09c10bde58082f716061204534854d0937270458081f115e2493c57b4481960207c457889c105ee0aac3bc87e70ee61d9c3bd87bd1432045c135839716061b7446b88db09360cd4575860306f212045828aff098e41cc95484b115fa13245768149055e0d3c35686ab0aee4402264c6711aae1a82240c1f109022bc224dc07715e22704155877b0ee21ef450c8481160a2bfc18990732552120c2588afd1f0a422c8638af6890327049448afe85ef07c45788329160507c65808b0311ae236c4e08aff05ee29a4240831b06622bac57b8603071e15340e584c70dba169c315895d0ec605cc7d480230fca1fac03187610fee1dc4158862d127642442f585e500fe126c2b681f10df64794334448196062c0417b8a690a9a27040e581d306561ea457d8ceb00c21d8c57b42f793822c0c19d81d300ee33ac57d8485039643343758b050bee335444b8ef515d6100424082f72042436c206402b8a8600aa010c02108b22062262c37906ee283a132c61904c912766308b7688f316346f2447185323fe440b44659b72244222fc5131f9a07aa22ec79918210a9650781c5038626c210ac2a5042a088c73f42a59c8e08746f6407b80f60a92228c07b08b9112e03d885285f701ec17d404180f601020c5c07b031510ee03d8856885301ec333442380f61ada0ccc07b03310fc603d846487bf01ec24e43c580f60f121eec07b09ad0f1e03d8bca811f01ec04743bb80f617621dbc07b11f90b5e03d82d6876701ec30b420d80f608321acc07b1515061603d8184869b01ec2cb430980f6235217ac07b1241060603d818085d701ec39142b780f6140a15ac07b0a0106ee03d81ba855301ec4e542a380f6230a149c07b10f909fe03d88b484cf01ec3d2426580f62162130c07b0d85097e03d847884bb01ec1dd420980f60f7a0fec07b04c106fe03d84d0837b01ec26441af80f61312073c07b01cd068603d845e809f01ec027415f80f606fa0acc07b0379052e03d81ae81e701ec0a540078bee0994079803b04be02240038ce300f607845cd863d0a3a156c2aa84c9020203a40ac88c7053e117a003c07b04ca03cc01d840d000e14745cd905b0112097c8f081e121b204047b1825d041e03a40ac829f03fa117c0bd815e800f0224079803b0342001c13291e103c2099c10490d9241216cc35e86b30d7e48b42118fd512b1099e07982651ec5082601d808903c2008407492090765001e003813900a208240f1905a83430994079825f04a2499482d81a1000e04e42ba8051024e103a0d0d1e11262057e21a842281e717dc0b581e1011200dc22185f701e6057c321874b027a17540d3882a82bf03cc90490d90bee416c0f08089006e110c2488833027a405471b9039034e06ac1ae884a81e700dc04482650bee097c8f081e10bae12444198071004203cc10d90150342057c12884f70b7e08241318ec71c8216ca10dc07b03c21c720d0c26523c206820afc4c30852057a0d0c1a104350996056825e84c7198c5ee84e516dd097e04485f7241211440369151230a243a0aec047099503c66c88dab1b62343c17186d280f301e424883dc80f301ec119801f0be217bc12f80790d7e134c078897b04c6386c00d815d20060d72078c2330bde0994078905284cb097c1a082330dd201e435f85f10bde007c2698913009a11d41199215067e0d04062d14d14b2295c52a836322b901e603d825f067e0d0443e86910ce201e447a914d018a013452e40c5846647dc1328a5c80f301ec12f864710fa25fc33686710d220cfc1a086e900f21a948a680c514ba099409680c910d24612132cab911d501e61a682670bea0324007c00f00f1097e24892b6811701ec0454233803e1b1c11983d706be0ce4388423384660ce44104233a0b60adc2fd83d700da245c82d833904663aa46ff82df1b4e093601c840c8467147419c84910b91086e6d38ea902ef0b7c6ff416b892204fa0b3c07b04fd03be00780ee822b094414240fb80f6073c42340ef8036112a034c4b900d103263ff8177076d019e37486951a7e34d406480670a4a))) (q (q (ReplayFast.packedGroup 6 0x28ca085c2c71d4903d618d815b258d0166754816d1d69001e6fe81df0026005c93d882f00b2084c41e800711c501661e08112800f09ac008802d02a2001c07a882707fa41c2009c013061a3c3c02c92a700260c340d8855f023617dc2e9928b06ba2ae43884059a54e0c340d48231021601640dc81df087a02941db8121880204fa009c30d254e08c4090810f02160afc27682bb037206a451c81b105ae084c016872f002608f441783170bbd0486953830d021e042c0dc81a914720444109855f105e34241dd81211d6635d4340883e887b084c08b823c868f1b8431887fd0efa0d1a215c41b08110da601a8368806300cc0188c4a8847250481a42e18dc21b6c5c340c9851a03220adc2e102b50fee03b8f8487bb209456c43a78d460e9a11dc38110e501ce039849683a3074411d41a390b6068a1e3c3dd05d10b4617382d087633c043118efc875700b42fb439f80ee17721cac48524ad0d5e7088d41042e398218cce6f1e95086673182191e15087610e8dee861f072c961430b84f604b48f040bd83a6043c05e40e38a56038a17dc4ab1f5a43642c742b9807a175c20684c11b9109ee0e983b10dd60f5c2fb882e80ab01540604261810a0bca104c0271a21080e02384cb0572149a0dfce011a2a06560ae8e028327080426a419184d61f4c41380892309062e2f885ef09a618520a9c15313fe0db453d415386f22eea09ec379158504be185830f0469046e2af913482270fec09f409b97f2383a02dcf8f24ad015e147809b09a500b608d84c1233603fc0e7811300b640340b1805704d24664097852f1eda06440a9802d23622e4c279859b225d00b63ff867d15723b2c6ff8d77005a3a12097c1132221015e8cd8057023a044c888812e823b047c08e412f82fa03fc07e81cf0226015c8cd805b003e40340df85b709ce013c1238261025e445c036912f089904be9059263063203140bd804d0c8a2d22089c12f103a016c290811310224662089c12f087a073c02d85210d32015c00f900d031640f481f818f027a06fc01b815702a20bec2158f5f24c6044c1538702831704bc0e7805b00ae466c0be80fd0316047608e81210125062e01d85210d2a007c0df85b70b26013c4698247032a0d5c03c83c6825f073c02d869900ae466c80681931eea06448128157065a0b0c0978ab91d5104be8fe8131073e062c48886370c8a01e2032cd911b6609ec6d340578406007c02d80570d321a5434885211eea3db409786c50ba2073c032842324e617e2097c05b00ae1a640c984c9222e499426382132336403410485d50bde0e54098812f21920fec55a883e872b404c488818a8413016c02b86910d2a052c10486990a42007c1d584f10a760e52264c05b00ae1a648cd85790be9131e02d80570d32466c10181931eea3db419681cf01e50f7690a80828407080c02d80570a421a4434a86992336007c1ee85ef04660d041fe84d10be603f407f86d487bb016c02b82030a421a541ee833521da0f1a1eec05b00ae1a6410191172336007c26384c907ba080426684d1a07e40f44348064899b02ac26a44c9898e073c02d80570d3201dc81f817d05ad131e40e80568873047c26a43dd988a350c0dc84d510d1080e02d80570a421a5434c919b003e2ea495285792332175c43d83dd04060e5621c823685070a0c1ca44b785061ac224dc283223112061418fa888df0a0c8f8446385061bfa1cbc2830e590ade14187d484230a0c3e441af85061f1a0c5cab91d8901be03788df1c0101be01a80311b51015e8cd84c100de073c00f852f2222046c0be805703160c5c36781a10d4a0b5a0c5c17d01fe03f40e78085048e139c027839680af016c260806f2222046c0c5851d01fe03f48cd81cf003e40341a0811f05e6465c89781bf089a4664273914d00ae119455c875e831705f407f80fd00b6466c0e780790096062c19a82f30872091c0d7418b825e062c11f811d037d04be098812f047d046e260805b039e063c0aa815124c6020a037c4c103261304297919b01fa03fc037811f00b60d04897844d1d2a04c40968335098209a40e78b8904221ad40c8815723fa404c488811b1c11084602582f5056e084411c444d839e10a427c406f81fe130402d8269039e084c8cd801f201a44443d387ff2192005403784fd047e190c55a823c859f057c17a40838a6a0b3c0418d90887308e4091812d10d210e2221c0ad096d10e60328238884b0fdc1fc823e87b7078c0894397840a0b5a19ec0450f1d016e237882100b610bc23742c38eca08cc161892d14b10cb60be815506790c26130820e85ef3d1c71182d51e110bce08f81290b6d0ac60e991e284d3175c13442ab9f66486a13ec27d09c50a0e26684c716a508f61fb8774847705540c7420ba12a4a620f8c00d002a0a0a0f4c2ab1a3611520b3c1cf003e41243ae4119839246e200cc01f048e094c00c4073803e03fc08e80fa80cb007c039806f01f5006622180f280172c0400583d715e201941a0833914d22bac00c8afb20b21da410580d387de013200cc9c103921b9418d83a50eee1d84005809b1bb2473c57681ed009a150c31d864b0cf200642d0814a80cb2c0400583d715e21b94248806514d201dc419855f21b608f40b381ed24422bac18e876901a50196580800b07ae2bc437284910426019402681ed18fe) (ReplayFast.packedGroup 6 0x7c010824700e2031c1338409148e107c07ecb9d0972202c5bc407b93ca2d5405c90590222007c1e883cf1006163c5239157004212e407e83e116f2105403d41b186022dc2068c32916ed01ee25d91a508ae416417c81b10cde11fc35a86c500f61a6c1679115087e102404a806101a1080e37489e50172080c22285a10c2a052c589860d02122d8a101c3d308e61da45b141fd805a2de20f9c9e51f862d520f8c0132069078635386ad0b7906fe00986ba835b26044d384b91355066609480e6826b1a4409a417580ee05d20c9c01312b501ce038807500e50616009889c82ff11d48f041758026176a01bc013039e412401b40a18abe045c650801f09524a2c0ba817f0d8a13c42eb80a112a105fe2af811719421a5417a41758abe045c650869505ea045c2af8ca109524a2c01681bb003e1b1427885d71ec642b486486cb053a0d6c0ba417d80264a4a0bac2430e2105c66878d3105a63452070c01301c1059e00983ea82b312e41e04155838a12d40f940d78dca072404e8bc506fa035c2bf877b21e601840cf8725090605c407b813e823f10ec8c2411d80264a6207fc653153903f61e8843d208d03ce0758013020103167fa8716806b062401a87a916ee2d041df8b568167004c8d340a98ff205d414b40918252047c3284055803e07c200cc013039e04ec0b380a912c9004e00c8013009f045c1424019802603f407f81cf009e00640be831e809f004c05681cf0026013c14682810af2133a027c013022e004c07e920d0519004e00980fd039e007c08e8055012200b4059815500da15c42fb91e1018a453421484af009e05ec0d68a9d19b63b32062c5f718720b0c75d40b3802604740e780fd01fe02cc079824703fa00b4048805523c20d7c754914d058502ce04891e102ae05fc016809100260d7c05982c307ba3cba059c17d005a024402a8013023a03f407f8e95089a13ec9048676812304b402a8013023a03f407f81cf005a02440bf8185048e02cc0ac806d046607f41af916904fe0a2c0624159816603f407f8013023a02440c28247241a01543ff817f005a04b409881cf0bee30e477a8ecd1222189482c820d06a902ce07e80ff002604740488185048e483402a87ff02fe00b409681cf067e0cc464a8c3904fe38447808d4106aa398428980450a4d0246016812d00aa004c08e80fd01fe073c048833f06623254059824702b211240ab832d032645a41ee8314816700b4059914d18723bec7088f010a260f740ab827f06ad02ce0fe81e1220d024609880550026047407e80ff039e02cc079824703324534474844d05d615ec0fe8091095e13cc275806d07e2158402684668333066400980fd01fe04740e780b301e6091c016812d026201540df834318723bec7088f011dea0f74289891122ee0d5c63f847e837f03f407f8013023a073c05980f3048e00b402a806d04660d7c13f828b074d066607e80ff002604740e780b301e6091c01680550bee4364320920905523f9c0368233041a11345c7804d018902ce196820280ab0154009811d01fa03fc2bc844c80ab01540df80b307ae0cc43d08331025a004c01683df033230e42f6826e816706fc02a820302b202cc21b8f6c840700b40bf815502ae0d7c1ee8ec6837f073c1d4805500260b0c0168ea906be01b45148c391d75015621b8288802706fc02a80b300aa10b40df8341005a17dc13080fd01fe047c02a817f241a0cec09683350262004c0e7840905d61e8416b41938bee080a02ac1bf067604b41a08013039e00b4130819305a20c84179805504710c862fb9025078a0b5e1af8e9518723b32168c475037d064e0c982618ade06fa101cc3907ba3d6a0c9c1bf023e03f407f81cf003e091c21c81930a1906fe03b8013047d064e00f819283132dc45a9924f167900d659c8b4f249e2d8a009d2970abe00b42fb80770426073c00f83f707de004c08f822f0952050c01a84e7007e06fc056868903120e6456f8377168506fe10181bf09962e8201ac26108523a540df4013802601dc20091d7039e3e1416b401387de157c03b840123ae0b4401a90ad0642004a168c0fd01fe091c0e7801f0872047c11782f308920c7c6a14035803e031c26a4029805200d468a41358dd204d2151c2d11ed1081e1b682a2801b003410344518c16114221ec61108b50b8637282e0841300d410443fd8b2a11f2047c1b3011d01ee2c9807a84eb09dc29140a384ea028a15ec16105790c66428823e85970e6c3e64215842a219a047c1a7011d087618c83fd044608720efc1df09ea083c27d85d711b1056e406815b059635a21fec9051c910f064098bb1033e1dfc3db411b82363e121dbc0ad063d0e261c481c70972163423c86ad0d1d0dbe16f82d91b4d0d4e01d831e837f080c5fc81be8407380469b8ed71d9e144c10142cb8596357a09ac5f1026907860f080890076453c63480eb066242bc27c41e1807607840568f63081a1c244379060862f3d8c075824d0f8a142c0a0430d8b8611ac22942f78dd2207c0a542c989d213d4305835281eb03d417b42bf885a102215dc6e10dba2b2215cc65f055e0dbc1a742a3829245aa134c2d31a1d08f615c82688463045c151859e8373369c6df82df0592385201bc13f003e173401b882282db4a2c2fb4151821e308208dc07100ea1c22089c72b015e)) (q (ReplayFast.packedGroup 6 0x22840de8d1f0fe20a7c1368a5c80f318dc23a828d00f1060623a86a3051a1c1c3ff88eb074d059600e808281fb124407e83f9027d03f607e803d02ce039a07ec49107f2156200ec0cf055a10b400f8165092244cc0c080fd063611d419f88c5076616fc7e984f509da01b495588370042000400e826322621cac803925504e62c2207ec0fd027d06068998a3882cb12441fc90b882ab180c10840039f32000a0a2d0e30b7104ee37282bb1595042601e823c8123004c04840fd87fe194a068c23f1539033e01e80f2818f0c1c8fb40bd86a6078a059c0b70c7d02ae24287b2806b147432284750802150c05586351416084c19d83f7006a23a48a04035803e44bc4ab80130636277c41c80af006902ae322851d232e0c6c2008543080a02cc8f18a0b0bee0cec01680ab0eb2044c0e489de8167074c0d481c107de191428e9197063610042a186b901571d6401a89de814f07240e689b880f72b145654041839207144c940318062365a000c001005a0102000c3d7167a278c0008b2516ea0cdc3b98767127a01040e7801300f6029c58882b922da051495f8b68814f0ce40b3407b8082000459283d713c62cf404a807b162202b4119407b80260cdc3b987670ef61c640e482b923de067c5b080cf091e018494d404180022c941eb8b3d0042291492287730ece010403d8b74808300844f183d7167a00045928a45161a49143bb875b0ec21dec38c87730ece1de43f380a7105a2b640208b110f1a29144f1802107ae00045928b0d014e20b456c859d0dd2007c59e92450eee1d6c3b0877b0e321dcc3b387790fce010458880970ee205244a4894b069e3f5c32c86ad0cc219945b4880b03162d4c57c90bf03c2141c37e404182921b940e4831d05720abc8b68dd916ea2da45b086e90b3a202c02085e315322d4c84e82ee814f2cf44f191eb16a501ee0a48bbd05720ab482d8b1080d319e480a400180420f5c4f180010016007c03480b916a501a659e81c9004201b45228379214a1dec3b887190eee1d843ad86e50c36431406a809900d22c4418e818916a61fa422a850707a640b43b4821f239e2d82034c06106f212444a4894b0c361b1c82d833917822dd4156813f153203dc19382ed1d660bc40f382250916179c84684110f5500060368a45068a2cf437289e30392186c2d480b70afe0de45fa90a50a621dec3b985070e323fdc000879f07261fe2000c1c90a62141c05b85a90dca0c748ca92610a1e15a410f81f703ea00042a8402180420f5c034402180d2008487c80ab16f100865bb8069014e291c0598b79093a17dc01090f1164e1c845b8402180d2074c0108a9b065601ec1988eba80f7002c0538a47070e01ec0108a9b162643440f78b2702c209fc73b40b3a1f201a203dc06921f22dac0348b7107ae029c5238b79093a4582034c06913ca029c52381c3167e00841bc8a9b064e0e743bd871903e501a60348b7900422a6c4f280a7148e070c59f8379064e0e743bd87710ee60e2c5b880c7096a2dac337809f016602740b280cb15b6118c2ce807b04062d5203dc0a7148e27945b884b516d602cc04a802115362cfc193809f090612c40e18379073a1dec3b887190f7a2ddc03d80bd16c502ce4f280a7148e070c59f802106f22a6c19380b30739031e59f8b710042218c54d406980422a6c59f832700d212845b84069814e291c25c8b70804327945b880a7148e008456d809d00d22cfc373837d238202ce3bd8719018d01a60348b71014e291c4f2802102b22b6a055c0a7148e2b6c4f2815916e101a687c8b788043008494b8b3e80430084068831b073d00860108b6300d22ddc055877b0f7a01ee5b88485036101a61a0802116c627940538a470386007c1bc80691066124436388a507f63ddc589902f02122c9c181839c80430084020806996e22de40538069148d01061a0848f0abe24aa010c9e5014e291c0e18b770dc202ac3bd87bd0e321dc402081a716e212340598b6b00d213645bc84b10cde12b403d8020816703f45b8404196ee02ac3bd80a7148e02cc5b8804100d22de2020cb770dc21ef45b8848d0ee21c644f280a7148e070c07e8b6b09b212c42ce807b00420d4c02040fd8f7a029c0aa8a46816704442468077027502ae37080a70742291a053c1fd13ca2dc40e580a70962004c36c84d90f6a1edc3dd87670fde3e340598b3f076e2b6c25e80ab16d6181459383730d1a42f413b80c7a3a22d52059c9e516e2072c05384b10db213643e0877d0026073c1cd80b316ee12444199133054e47ca059c9e516e2072c05384b10db215f426c40ab96e200b45bc86d9014e12c44f2801f012a02ac0c080b103c9029e5b88013018e2cfc1db81d1005a2b6c5938b7906e60f5c0598b7702ae2dac25980a6818f2dc400981cf005a031c5b58157031d031e5bc839b13ca072c8e984b30f6a1edc3e087670fde1df41d18adb22de294459391f322b21e5205ec07b004210fa053cb790cbe27940e58c6121a2458c5898483017901065b8801f087e031c5bc886d039e029c0ab89a908b20102063c1110cde0be48d291571106069c03883e111a6113c23f8635209500864f28b5501724164088801f08161054220910b07a6002c3b4847f0d6a1d340108075023a1024523841f0aba03f2010d07d08b21294088847f0d7a1ad43b4841720b2) (ReplayFast.packedGroup 6 0x2dc0544147808a028a054c149028e02a2082c1052185028e2b4807d004601ac86187010e0a1f3c3e180a3056614e20afc00111d9034e3b4905916fe034a07acca3195a1abc19940e589220004045869d0372193202bc133003900062f8802d0dd20f5c0d4800101ca015c5168bb5070606c409e40e583fa17c40d486e90002052c1eb825d01161834305815f052611b42f7802d04060394258813f01ea06443178ad681cb182c30682031d66186c0e190311ec63c0c79580e50a7a3c9a101c2a7085a080c7b180771efd080e41982a683fb06a4374808b0d41015e10181b10989000604581a90dd2000425886a080030f5c2f785f100ae008400585a1005a186c33e81fd0412044c000913104ae1c6c371924b0d9a37948658b332122115428390f50ace32d43ec8590841307f41eb802d131e28b45e88a4483fb17bc2f8802100ae002c1eb802d03fa263c42e885f145a072410186e506ee2914103c6c109b107f61eb85ef0be2015c010800b005a0de41c1891f176a248c4e981fd000106c6236814b0f3a09640d841fd8d821b320d4c67107ae00b40d481f384062ed20d4c3d7005a044c0d487670ee61db43de866f0042000485289d31c4a41ca0d4c3d70cde19c432c802d03e607f40d441f3976a2c7459d81f31fae1e3458441fd873600b4089866f0ce2196418d8339004200048a1877b0ee61ef43b3839b022607f4101c36306f228820fec6e309b21b8c0fe81f3161e12d450d41fd94424aa459141f3840e45b452141a98be206a435e86e90922154c32a41e7802616c20e0c013038105d62468208818f08b40634015892205d2006c0150019077e10f833c838703ac30441bb8026082a0c3c4ed03bd04760098965023905fe01a815980260ba20aac08d02390516009813e826b0e3c0aa405b80b6201a089c0af0e56080c08940fd87ae2b0a070c6131569028681c8f85061102763b592568117022c1f680210116120c08b8583013a26d456c830f159d027604e84330116100c2008437085e120c23a81350142060441640a1886611d405081cb038e06044c740a18b060084050847525862d645998389204228ea050c1cd21e64b0c1bf8b58813b03f40708475085e02840458583086e100420183ed026a02744f689dd0b4e4a2c05789d506fa354a09ac4751aea35e46c08d0b030e35ea07ec0e1005a045c2c18991149a03f45198a3d10621fa2070c0e101fa0284016808b090604d451a837721e504d60458401005a038407e872b0b26120c2c192c3142e28ac4c6813506260ca451f40e1838e11d4050808b0906160c01092c32516276c06b8b328143045c050808b09062b6c4dc802d141e160c0e392c3136502860168117141e2b6c04584830b06070c05092c3159d028608b8ad8811703842178117086e11d42c180210116028410988a502b2150c1f784050b721fac3de81bb02fe079c5618a0f054a2b640a2816f200d079e2dc87ed0efa1fac3de882d09321b8c39584db090a079c5168a4111fe2e3437741e7978a02744e941bb9af236146bd8d0b0a2a05720acc1d513ce29245b98add02b202746bc8d7d1b0214246c240a1886e11d404984050ca607544f38a4915ba2a7404e91931aea088c6c0408b822e11ec23a81bb03ce328434a80a10426024c1ac8071009a077c04540a1822e05fc01080e108ea07cc050868283e7268c5428a9914ba035c50141e7822e06ec070842f08f611d41eb81e7012608cc2028e3703e613cc138804d03fa2eb20f3c1bb08ea028471b81fd120d038623a8433086e038209ac4750b3204d40f340bda55e02f20eec1cf03b9084654d8b0b0ef61de438c87710fce2a3c4d190f3090644c425880610b4e4744848868b012a008c10881931411084603f84b3090e0aac209412b953604ac4c08a05140227fc14890a28257084454689ab152604ac85342118422267c5418a89017212e431f4211a14e08ec3bd8a9115c6269a107c391016e0e5a106c35309de006c1ed420983a60cec03b8fee840707244c840df813e037c543403186d20824018409b81363b5a00fc01f0ead046e00f811a80d3007c03441a5803e069209ac01f026907f600f82f683e7007c11840a5803e029207dc01f01f507be00f869e83cf007c32741e3803e20620e8c01f0569071600f88d88383007c41141bd803e151a0dcc01f0a5106c600f85048353007c25f40599c5208947a540339b4a3adc755805900661d1c5f841a781da05f20cbc32706522a720c7c50700461b220c5c18b025a04dc028822d1d8a0f243c387af0a6a0ba42f08ffb19a23b0c75f82dd11f2186c244418b9d9234d45cb878b0e7609f46ff40ff90e203fa0c4c455211a026489f41818026108a0b2c01319c904ae8508fc281fb11d494540f583720fa447d4079807a00740e78079081a416c093812b0252074c0d3842d07ee0b2420d842f07ca149400f8f630c361094049820f1a262a6c07a826507fa1604120800b054e1ee44d140f584d6149400f81bf05f6098c0cb4079803a049c0958129039e069c216801f0ca620d42a0851f0aa6045c41b803d037e12ac131840d01e9007621680fd06820cfc0b283f7003a004c218812d0301007607e8165002610c41f283f7037e04c4096803d068211d400e905b085a007c292864101ce3d8c215890d069a01e486c85fb04c6)))) (q (q (q (ReplayFast.packedGroup 6 0x41cc26e804917a212843da87bb0f7a01f41b383251fee1f9c00240898b521d4c3f587f90b7a07b42a1823681031524051407d8b521ed43dd87c11fee3e343f3877d0ff21e7c19185bb031e0e92038c0b7039a16a4180809d19462db402d87b50046141c7fb8275201d001637185a906462db42a4861f050615942c887d70f9e3e5c038824f000a02ec1c2829880e30a5c14a80bf03f501262a285a522cd00ce03b814480231fe4022807d00460202007cd33000337f40dc84030116000403081a9024e389c0d38f3d182a1e043d1806517f2004c01c8eb3049a039c78680dd23fe3cd423483f312c20852000cdfd011601840d48071024e004c01c81a701e605f400780e701d200440198001011210140244089982a1e147dd85f70cfa107481783ad0fa62f8c0f98f28809301dc03081a90806186c82d82c911420222000c4030116226420280490002405490481e30831012689787550bed00ce03080328023100c03081a902fa036401c80f3034e0124008826b17f2035c75d404980c206a460a87810f46100c759815b0092035c79f8ea70a6647fc79b846907e6258410e40d780c206a460a87810f46100c75982d51e0e170c18684531e0a11a41f98961043102260268eb71ca630f46ba407f80ca2b6a00dc06517f1004600d81c100210196032808b0ffe4534044826b00fe461421a81e680ff0194071901103ba019404587ff04d610c403f80e3027e00d4008808320061e5c19a8fd9009a2d9c1c1837713fd01fe07182e880cb022c076826b0ffe00b421a86a30802178c87c81130022039424180e300ca035c04188f120061e5c19a804d153a123406f807e81db038c92c82e881c7004c045826b0ffe45448a640d785b605da05ac1930169034e3b987670ef61c643cf8bd701462fd2060c14705310216077825309fd01a607281671216021454681671412030454d89ab01ae299c44d889f0dc6044c26c913112621b0408d8069231629ba060c0e5155502160b3811315361b5c33e808b010a210450288451302009c2c68a0f018224c4343811b00d2081c8c589f8818327fc5028113042204aa042c16702262a6c30d80850476267c5418bb10f761f9c7c684b90dae169c05c919102e625147e1926f01321f7a042c167022619f430d8a9b134e2a241c090a7010a1dec2d391eb0fd21dc40c4812a810b280411d8a9080ff2a245509093134d000e2b38be3000649a2033cdeb004100f601e8131006a04b4227803d0026342417981ab1ec6019c23a8131018207f42fb804b22220f62033c435007b02141f280130252021401e8131006a04b41a685250856040406c801d0bee19f42fc85d10ba617041dd81bf034611d401380d300ce008c0718ef11c1a3b847758ee703ae01fc1dc40e381da380c70480e31c0d019e69c806708ca1fc40a540ed8a0e0894369845f0ace3b6a069c03508ea36046ae883b1a161b4c6bd4085810a00d40968854810b004c0428035034603b41a98a0f025a034c24f8b7d02de23aa069cb81142a05bc0cc8d5c810b03b41a981a3010a47f464484bb0262004c2fb8c95122e0d0411980d3142902161a98013025a068c01a81b307ae02144758a148367004c0d18353141e04c47b185f700961a5c83081b3042627dc1f141b3827a2852076c01302523d8c0d1813108ea039c08080f3036603b41a681fd00960f8c1ec8fb70d6a1af4830828d06ba0d0c1218213142907f609480010c6e43641ec41d588ea38d40268bf91a6e085c72b41d1975e380a0d1c4750ffd06665fc8d78821710b407b842f019104261fc83f50ca603460ea813901a1026e3ff828d02b2283c410809b027a283c0b7838715b60f5c87c833b15ce04244de88ad0a9a05cc5694109898a283c565836d070e2af46658ae8813736146bb82e71ab9017629680450b8e154201dc2a305420b347534027804e3ae470782d91d95009e0138d3f025a0822013c02700ba3bcc01d820300c235ac0848ee307ce026a084c1991d72080c1d88e0f05c601846b5804703fa066475c803b1c1e0824084810a804f017477980610406383c0138d6b1dfa068c771852b181e0fd476b41a380ba0fb4779405d80c2080c0cc823f1d72383c17180271ad63bf410484830d9218a429f85c91cbe2a74771805d0e7e31fc71b860f041906661058ef304063bf40cc8f010c4208241108e0f05c601846b581bf1dda068c0e841998442082c779803b040601846b58209045a09ac0cc8e94845b08841018e0f05c63bf436981d187ca3b8a0ccc22d03a208e43fd819900f217da0ccc03d005a06620e8c52500f217dc88a8343225e119c375866b03a108b60df8fb7066a01e423342218076080c0308d6b01371ffc04d420b8262082201dc20300c235ac10484310076026a101c3f707de3b8c101820b1d72383c01a8f0105ce3b2a105c2211c1d00ee009803b04d619248a642099b66383c1728eca84073b5c0238279099507f62658ed68387118481d86111b7102d605a80d4836303cc709407b959a17a403d415f8682057a0d0c1650225021e48b8d34810b039448b4033886a108469981b103520f0c042801f01b200cc07680eb0e05021604380851bfa34cc0d081b99b4a0b9475441b1880a34ca0d4ceab07f234ca0c9c043008a46fa0c8c621172a1eb424540a982aa064a040c0810e16) (ReplayFast.packedGroup 6 0x12144db406b8b5202dc0ce80b309ba41cc2c280230f6a3fdc14c8297008a406c3c8806a80b70d140058081136a02dc0e5925700b6011c04e8b6d0f6a15a480d80231fee1d245d28298808705d4032834515c22ba44de8485016e072c6ac805b008e2db4283856908ba406a008c00b0b5205d40408391016a1b8c008808d00ca2b844668ae911a226f43008485016e072c1ca805b008e02743da8249004606bc021834b020e118a046cb31157e273c0558b2a8023002c04080b50dc616a40ba8391002201944538abb115626bc55e8485072a02dc0e5805b0c021ed45b681af0cfe036a008c00b00ca030403b817506760314507801303e2410c00884b1011a44a2008c9110cbe1b8c2d48011039602bc4d681350f7a0d42008c1f102061b8c2d483bd0f6a1f047fb846f01aa02dc02d80470166083c04a81db049600440a78181097a22fa06ac1b513750316371833b09720dd40a480c50dee03dc12240c5890630e431c40c180ee0cec0e9810f0c263f640f880f70906019450786d10ce6071c06240b580ca2b62040d297076e09ac0058a9b21f2037c3718793010226045048845108227ec0e583d7153a02d44fe890b040d02d630181cb0b5202dc37183910cbe11bc25b848109360adc38a87510a9215143b7819b01820352040d0f90f26037c00583d7038e2a6c37185a9076e0e4454e8081135606b44cd860301ba1ed47fb846f035e267432e89a52476090488489a081030edc05a8a9b0b5209ac05b808109722ec4390819d09ba02cc3da8585013201140358ff70e02329c14b4081953602dc0ec81c70dc616a41c8889f14f2180c0fb81f501c61ed43dd8ff70ece06bc7c687e7052e07840cd80d5010247d2071ca9b121641ca05ac1c7153616a407180b70ff21d3c3a98ff70ec21ef438c87e324ae2ec40cd80d50fba18a430e889f113629e404b8099060a02d408240e395361b8c2d48391135606b44cd860301ba1ed47fb846f035e0a544ce865d048248ec4d240df80161e4c53a8aab076e24e406f83d7153a038c32e8aa5252a2cb420e812481c7180c54d8aab0dae16a41c881af100a242c81140df87ae24fa06ed0071535036e05b85a920e6492c05987b50a0e15147fb87670183030480740cb9d6602e46d2404f8abe013c1eb84030002030e034832700e5013e0b5855f0802024c1a981b10abe1004027821b028a3d8c1eb8069030e05ea027c55f0802013c04940bf864e000205dc6df05c22b545a5406380c6065c54a40b9880604c405c840100ca04e405d83f507da07445fc86f11a6d02ee2008131027234541fa83ed029a065470040b9880610040328e0d026204e41fa8bf91da902be57281cb137502b61d581588153065c039cb3d00c6120c03989d3039602b40108b430966474c3da87bb0f363e340578a2d03962ccc22a81731f860f4c2a18061057e02a2057cb3d13a602ec03980ad03962d0c8e987b50f62128c22380af25562ce2057cb3d13a6018c03980ad0042072c5a191d30f6a1ec4251879b08d6115459940ad804202ec03280ad01fa035c59d40ad80e62d0c59e89d300e60a440318a8500ca02b43dd8f8d0f6a1e6c0e590f5090628b425c8b3b03962ccc7e1909108aa05cc030840b0f7e0f4c2a18fa1057e1aa458e40ad976228b2031c06300e7039405d406380e62cf4031818d0176130c2488eee80e7274c0108b3d24ae1eec7c680bb00ca01cc04a80ad23a22b02039c0af016201cc06d40af813a018406d406393a602fc59e80af00c601840618a3500b602e451540c3817603742488154815f018c59e80af169a276402d80b9166d02be0578063167a0a44542867313a646440618b3521ea2bba061cb3d00c6274c8c884b900ca058c1488ac1019607940cf909a80c702fc59e829100c6037c05780c3167a2a1403180e301be19cc3da879b1fee02fc14880bb01ce1c845798b35163e124488490810cf6058415e824107a61fcc1b040e7950a2cf433984b9015e43d457780e702e5038e1488b4d13b22bd4493925681bf02fc0318095167a0a4406f898b097a0684061c9d7137e16a459e8a8509b63d0c3da821f0186274206fc0bf00c6008c2498b3d150a019401082910396136c87a80df15dd018e59e829101c602fc4e98023092601940318a3501be28aa031cb3d00ca018c56d8b4d0e42254c58f406381c6274c04b80bf0226008c2498b3d05222a140328063166e169c8b992c31946159c17f854b1f35018e59e82910226136c3dd87e70f6e1fbc7f980bf150a274c03180650972039c65181e102e6169448c891d1582032c94f85a31c7203e42f3902881cf2cf425c80bb092201845428543044e0894759833901ce1cfc01540e7857e38fa071c0bf012a018406e40df8396169c8b992c305560bfa06ec0bb01b7124408e40d782ae02b425e9128817f274c59e8291017d032e4a98b1a817f15ac59940bb967a2d044e98021150a153403280bb145a032c5a184b9017d032e0108a850a9a022c0658483090a2ce40888b33017205cc7f684b107a6444423f40cb8396153406540bb8a9a02ea065c32b01e902ee0098ac3015a110c5a180bb017f05cc59940bb896212cc0b28b3a8147032c23180db080d011e34292568087430c021804708ed012637185a9016e066c08c805b0e3218a43f587dc800b072c2d487f50dc6)) (q (ReplayFast.packedGroup 6 0x16045800d005e001c0078005027205ec01c8e12800b0014006801a800b003400883f70212149403c8431005e0014007800d01721564009809306a603dc003828704a6095428b81ef038a29c423380ca80230034003802a801b00dc0068065000e003c018817109c61ce42188789002d00360068065001e341c013851303d61ce43c48007006205c45cb89550062042c0084037807a001c01d400d801a00d4003800f0062129c1128268805f003c017823f04260fdc00dc01b000e3a7c1638eaa8063001c1c6803506c900be003802f007a00ea017c0070105005e5cb89548023150c23a8065001e0f94078400d871a001e003800d000e033c174400d8a4a014a003c00f00ca001c23a800d007a00d40088213009a23ac7fd82e501e100460038475001a00d401e8e35001e00c403281eb0e721e2402582e51b62343c5cb8da8801b003400382e90172004c094831705d2001c23a81430022024400b400d801a001c1178048801b003c00688eb05ce17b2006c00d00ca297400382e90023004c0758d09005d0036003847500ca004400782130472080402880bd0122026c50a40078022003c00684010116001c049828504a22084932813e800f0034008800f046a07fc4108f7720060dbc003400d80ca0044007823f008e02e48f0808b012602f401b800d1eed010e010811305960d24424403780e6003c32981971a6600dc48a82e700b100de07f80371f0a054c88f85b2802f026c032800f1a6a085c72a40118086004400b8035036e0126032800f00920b9c76c835517f10126032800f0929005e021801108ea009c2898065002e03ac01e82fd00b6012200bc0650086004400782e903aa0f3400b879680b70b9c00789eb17f2017a024c00f1a6a349c5fc804880a7465c072925a80870194109801108ea003c021803d0286014c1178bf900b60b9c02fcd51042e39e202dc06517f211d401e8143001e012469a40538022010c05c800f0472213c204405197f20eba021c0650426010a025c0651429004600780111042175c0a881f08023003c0328011009603ac05c809301163424146404b801e04840234011801e08fc200808b046a14dc41085d7115204bc1028011017a08cc89a4049842e39c2023c00f06de36941728178808b013c02940398a3a013c8264011827e003e01c8045008e00f400783f90021003e032800f17f1011e01c870f071900e601c804587f20194007804397f236a41728ebc807300e4079402b92a20b1c16f8da2802301840d482d9058e3c42007c0110426003c05f807280230104008825b00a2084c015825f025a460414d844b011e020a015c12d026604dc18d8213001e01cc03283f9002201840fc8adb008a131492387770e8601040f6822b0a8611d40138ebd1aee062c064400f80c20f5c02382230056003c0968042808f10141eb804d23c204b419887db00961cda020c40500990046201801100c2003c020811f026604b4022c0ad226601b41e34043866243e439b88f905d101060088405009a01840078133025a11d402182850e4e0104041404380c2003c09682e9026604b423a82850a6a010606385d705360daa019c39d248e0102008c21306360c9c1858072800b005408b801100162a6c0398005006602a40218045232a09041424045934e0f5406b888e808702a40e78013022e01cc54d8483037601540308075000206f422580b113461b948ca90bb11e500ce019800500222a7400580431346044c54d80730dca012403e80e2808700440898033000a005408b8027153a01cc54d80650016269c555888d112228141c080428067004400a8117000a002c54c807321e62a6c1b882850482011a002c011002a0194005802d1346044c08b8027153601cc3728a9d00660014022804900fa22144438a0320e605bc0214045805a044c0138073153622344488a0506f2010e05b86e50a62470431485070a8a46542389261008a034a002c02d0cfa2a6c0398a9d000a2814762837900e500160388005009205bc87940338906018a00ac06514ba00540af80150066010c0328483122201dc02d846500be1ad435e86c50c220e3488a82cf0811016e03b805a80ff26d456181e9159d010e03280770086016e1f7831880872444241808b08ca3c4c35a86c5038606fc40582f5081100ce008807f00ca01dc00a802d141e002c019833502762b6402d89b4806726d4019831b15b20c4c5614033816e04ec02d8ac715ca1cd455984710c0644f41a34015802201fc032800b00860054019405b80b6495a03dc31315b1005603b8185039e005400980e100f62b344de8ae715d22b84242831280f7061403d89b1137226ec2d689b680f702ec0c2806b06f647043868ad880d72cf456581cb00f500ce008804300ee01fc032800b141e0a94043891700d6022445989b1115e00cc5634089801601fc2d4806517721dcc7fb808b004e162404680890ff1023611d89b88113085c6ff406b8022245c0088065137a2b3457386d117a1016e3de8088808701fc032800b00e626640e48a67058647cc3868a6080230204008806514b900469608010806712e4019837500d500ce37180b7072212e45d8806b016607943da81490132025c051824480230f5c040807f010202d40408011068a05d419d800b0086019402d84830066283c25c806b1376) (ReplayFast.packedGroup 5 0x6400190cd00da00bc0d24029805602e40008019000601140148fd914ed00a600c8e128003006401480010006013c03b80a880530064001804f024200a4109804700060fdc08b80270096012402f85af058a00fc05e80508057006441740298152011a00cc01900060d4c01a803b01e60a8a00fc14300be012440d80368033000c01a82e880070064009801f23c2000a00fc019025a000c00f833f047e006405c801f00061bb419f901508a23f1c00c80b90006074c050802a803f007c11f801f005200ae00c80b90006074c2ac8fd9028204341a9804d034a01fc03e4029803e006405c800303a64a2c7c28fd9061223e4068401f80060cec00c8353007a000c19890f91ec6145c00f804d241e00ea00fc0190172045c40785750305006600c827b0005006600190f9001732541744007809a30ec01b4003800612440038047001601dc061400b892204e411f8068800f002c001807909220d04096803d000e001402f8049007600dc01481df1729002e0018491106601cc005816b017e01a2005c00306720c6c4198073022e0824248861b000a016c283800b00c2015c037805f07961e1c3c187af0dea122c7ee87770e86005c0268f93006d005e0f6873f00b2480c018400b8006045c10480050a0e124402983391066186c02480090e7e1024218828c80130014026805d006d000e001831b19c602a2001c0470006002400583ed07ea005a005c07700310026039800908060fd408b8e3507da120c002809f00ce0032004c073022e011c001802d0176004c0e78055037601841fc8075024638d407d80b102c6045c135802700be014c930832f001203648a280a50071000e00180770426045c00583ed07ea38d40064017822e38d403b8213001b0124018815d00bd002e001825b066a01dc11c8117050a10c4204865700e2002c03183c70252103a001c017063e01cc08b8003025a0fe421d801f1c6a0364025805f00a60de4197400380e6045c1358285086209042048027000a012c02f83d3084200341bd802b0016109c0014033804e001401c803300b6017c024803b0eee0f240c886210eb61e1c25080430fc21714066400b822a002a03fc28f01010056147801480fb02140054071851e0c62036c28f119100160028e0c80c70a6c005405f800a380202dc0051c110166002822880a700146c84051800a37ea025c0051bfd01260028d14808f00146fe4043800a0bb201dc0051c2100e60028d5c806f00146ee4031800a380a017c5fd001500ae0028e04803707fc005401780e6120c04f807300862a62008c3d300fe2b6a007c97515b500361b183790769001e03c83391745))) (q (q (ReplayFast.packedGroup 4 0x1428380730c360ce40038053004a1244004873f081200c400e902d039e01a4475400780020194026804708ea01cc07b8067017200f4009807900d200ca001c00100ca018c026800500e601b48a187770e86003c0008065009a011c096806108ea009c00285070c36015c19c805f00de0f2c3c186f5002e001a000c213002a01dc00c8011002a01dc1a0806500b600040c280448003004400a831b068201dc02d800500920194109800100ce00f401c803b0046188491280028003019402a80530002012c21881690071000600a807704260c6c032800100190056032821300ee0e7c02382350086005400d4019845e0062008c0650c4e0d04246831b0906018c0278011005a01c4035401180ca004402a400d829a0032008c06509060174028400180020042007c001001d0056000801480d700040354071800201ea036c001014d01a600084c480cf0004048406380022b6a02ec001027901660008c3880ab0004507405180020b02027c0010621013600082c2808b0004488404380022ad201fc00114cd00de00089b4806b0004570402f80022b9a015c00115d100a60008a60803f00045724019806a0fdc23a801e8007000456d89bb159607a456840018006101401480030032013c0b68000805300a400c82350056000401483530172) (ReplayFast.packedGroup 2 0x19f4005400580020084032800900060f5c014801f0a9a003401785e9000a00f401d400da1f20002002c67d05d241a40024009a3c20002003c00100ca000c20083d7001e0012001d29700030004032804d008e000c0bf807300d2012a001c00500060004032800e80070004001804900ca01340238475004e)) (q (ReplayFast.packedGroup 1 0xc004803d00760f5c02c40038002000c003800906360cc400281cb001643e401080650002074c1eb802b007e15343d4803505622024020400b8002) (ReplayFast.packedGroup 0 0x403280368003000487c800100ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26471 : (runProg 6 (evenMask 217) (s26471,get4 s26471 0) p26471).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h42 h76 h82 h88 h90 h94 h100 h102 h104 h106
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u104 (R u102 (R u100 Z2057 100) 102) 104)
  have u112 := (R u104 (R u102 (R u100 Z2067 100) 102) 104)
  have u120 := (R u104 (R u102 (R u100 Z2068 100) 102) 104)
  have u72 := (R u104 (R u102 (R u100 Z2069 100) 102) 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s26471 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3868,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z949,(R Z5065 u103 103),Z949,Z949⟩,⟨(R u104 (R u100 Z1861 100) 104),Z6168,(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨(R u63 Z3024 63),(R (R (R Z7205 u24 24) u82 82) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z211 1),Z4210,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1112,Z5256,Z1112,Z1112⟩,⟨Z2241,(R (R Z6398 u24 24) u88 88),Z2241,Z2241⟩,⟨Z3194,Z7396,Z3194,Z3194⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4484 u103 103),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1363,(R (R (R Z5491 u42 42) u106 106) u120 120),Z1363,Z1363⟩,⟨(R u113 Z2537 113),Z6676,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3351,(R (R Z7566 u24 24) u88 88),Z3351,Z3351⟩⟩,⟨⟨Z706,(R Z4751 u72 72),Z706,Z706⟩,⟨Z1516,(R (R Z5869 u112 112) u120 120),Z1516,Z1516⟩,⟨Z2750,(R (R Z6956 u24 24) u88 88),Z2750,Z2750⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3982 u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z984,(R (R Z5131 u42 42) u106 106),Z984,Z984⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z6220 u82 82),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z3085,(R Z7233 u82 82),Z3085,Z3085⟩⟩,⟨⟨(R Z270 u38 38),Z4252,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1174,(R Z5299 u112 112),Z1174,Z1174⟩,⟨Z2313,(R Z6450 u94 94),Z2313,Z2313⟩,⟨(R Z3227 u94 94),(R (R Z7496 u24 24) u88 88),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z4526 u42 42) u106 106),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u26 Z1398 26),Z5662,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u113 Z2572 113),(R Z6761 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3452,Z7629,Z3452,Z3452⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4776 u72 72) u103 103),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1629,(R Z5964 u82 82),Z1629,Z1629⟩,⟨Z2806,(R Z7057 u94 94),Z2806,Z2806⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4121,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1023,(R (R Z5172 u42 42) u106 106),Z1023,Z1023⟩,⟨(R Z1999 u40 40),Z6292,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z3110,(R Z7284 u82 82),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z318 15),Z4296,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1286 u90 90),(R Z5365 u103 103),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u102 Z2394 102),(R Z6504 u94 94),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3255 127),(R (R (R Z7514 u24 24) u88 88) u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u76 Z616 76),(R (R Z4650 u42 42) u106 106),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨(R u76 Z1440 76),(R (R Z5736 u42 42) u106 106),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R u113 Z2636 113),(R (R Z6805 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3505,Z7678,Z3505,Z3505⟩⟩,⟨⟨Z758,(R (R (R Z4806 u42 42) u72 72) u106 106),Z758,Z758⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6016,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2912,Z7113,Z2912,Z2912⟩,Z3764⟩⟩,⟨⟨⟨Z141,(R (R Z4164 u42 42) u106 106),Z141,Z141⟩,⟨Z1070,(R Z5204 u112 112),Z1070,Z1070⟩,⟨(R Z2131 u106 106),(R (R Z6368 u24 24) u88 88),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3137 63),(R (R Z7319 u24 24) u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4360 u120 120),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u26 Z1303 26),Z5407,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u49 Z2515 49),Z6568,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3271 63),(R (R Z7536 u24 24) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4692,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1499,(R (R (R Z5839 u42 42) u106 106) u112 112),Z1499,Z1499⟩,⟨(R Z2695 u120 120),(R Z6905 u82 82),(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3575,Z7768,Z3575,Z3575⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z4884 u42 42) u72 72) u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u100 Z1800 100),Z6084,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2958 113),(R Z7176 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3875,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z964,Z5072,Z964,Z964⟩,⟨(R u100 Z1868 100),(R Z6182 u82 82),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u127 Z3045 127),(R (R (R Z7210 u24 24) u82 82) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4228 u42 42) u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1126 u88 88) u94 94),(R Z5264 u112 112),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R (R (R Z2266 u12 12) u36 36) u42 42),(R Z6406 u94 94),(R (R (R Z2266 u12 12) u36 36) u42 42),(R (R (R Z2266 u12 12) u36 36) u42 42)⟩,⟨Z3199,(R (R Z7402 u24 24) u88 88),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z531 15),(R Z4498 u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1370,(R (R Z5601 u42 42) u106 106),Z1370,Z1370⟩,⟨(R u49 Z2543 49),(R Z6714 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3359,Z7574,Z3359,Z3359⟩⟩,⟨⟨Z715,(R Z4756 u72 72),Z715,Z715⟩,⟨Z1520,(R Z5886 u82 82),Z1520,Z1520⟩,⟨Z2764,Z6981,Z2764,Z2764⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4002 u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z991 u24 24),Z5137,(R Z991 u24 24),(R Z991 u24 24)⟩,⟨(R u102 Z1959 102),(R (R Z6238 u24 24) u88 88),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z3091,(R Z7237 u82 82),Z3091,Z3091⟩⟩,⟨⟨Z290,Z4266,Z290,Z290⟩,⟨(R Z1180 u88 88),(R Z5308 u112 112),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2343,Z6460,Z2343,Z2343⟩,⟨(R u63 Z3234 63),(R (R (R Z7501 u24 24) u88 88) u94 94),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u76 Z603 76),(R Z4538 u112 112),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u26 Z1407 26),(R (R Z5692 u42 42) u106 106),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u49 Z2596 49),Z6775,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3460,(R Z7635 u94 94),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z743 79),(R Z4782 u72 72),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1653 u88 88) u94 94),(R (R Z5976 u24 24) u88 88),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u63 Z2815 63),(R (R Z7085 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4126,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1037,(R (R Z5176 u42 42) u106 106),Z1037,Z1037⟩,⟨Z2095,Z6314,Z2095,Z2095⟩,⟨Z3114,(R Z7291 u82 82),Z3114,Z3114⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4304 u120 120),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u26 Z1291 26),(R Z5370 u120 120),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6522 u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3259 127),(R (R (R Z7519 u24 24) u88 88) u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4657 u42 42) u106 106) u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1465,(R (R Z5747 u112 112) u120 120),Z1465,Z1465⟩,⟨Z2658,Z6826,Z2658,Z2658⟩,⟨Z3524,Z7685,Z3524,Z3524⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4834 u72 72) u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6028,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2929 49),(R Z7127 u94 94),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3773⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4178 u120 120),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1075,(R (R Z5215 u42 42) u106 106),Z1075,Z1075⟩,⟨Z2189,(R (R Z6380 u24 24) u88 88),Z2189,Z2189⟩,⟨Z3149,Z7338,Z3149,Z3149⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4444 u42 42) u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1307 26),Z5417,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u113 Z2525 113),Z6588,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3291 127),(R (R Z7552 u24 24) u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z688,Z4708,Z688,Z688⟩,⟨Z1504,(R (R (R Z5843 u42 42) u106 106) u112 112),Z1504,Z1504⟩,⟨(R u49 Z2707 49),(R Z6916 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3591⟩,⟨⟨(R u26 Z881 26),(R (R (R Z4888 u42 42) u72 72) u106 106),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨(R u100 Z1847 100),Z6108,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u26 Z2978 26),(R Z7184 u82 82),(R u26 Z2978 26),(R u26 Z2978 26)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3881,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z969,(R Z5084 u112 112),Z969,Z969⟩,⟨(R Z1894 u38 38),(R (R Z6190 u82 82) u94 94),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z3056 127),(R (R (R Z7214 u24 24) u82 82) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4239 u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1141,(R (R Z5288 u103 103) u112 112),Z1141,Z1141⟩,⟨(R u100 (R u76 Z2288 76) 100),Z6416,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨Z3208,(R Z7412 u94 94),Z3208,Z3208⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4506,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1388,(R (R (R Z5634 u42 42) u106 106) u112 112),Z1388,Z1388⟩,⟨(R u49 Z2547 49),Z6738,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3378,(R Z7578 u94 94),Z3378,Z3378⟩⟩,⟨⟨(R Z721 u94 94),(R (R Z4764 u72 72) u112 112),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5918,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2778 u38 38),(R (R (R Z7039 u24 24) u82 82) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4024 u42 42) u72 72) u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1006,Z5143,Z1006,Z1006⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z6252 u94 94),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z3096,(R (R Z7245 u82 82) u94 94),Z3096,Z3096⟩⟩,⟨⟨Z300,Z4270,Z300,Z300⟩,⟨(R u26 Z1238 26),Z5341,(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2348,Z6480,Z2348,Z2348⟩,⟨(R u63 Z3247 63),(R (R Z7506 u24 24) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u76 Z607 76),(R (R (R Z4624 u42 42) u103 103) u106 106),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u76 Z1426 76),Z5707,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u113 Z2621 113),(R (R Z6793 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3467,(R Z7640 u94 94),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z747 79),(R Z4788 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1657 u88 88),Z5984,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u127 Z2850 127),(R (R Z7092 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4140,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1051,(R Z5189 u112 112),Z1051,Z1051⟩,⟨(R Z2105 u42 42),(R (R Z6354 u24 24) u88 88),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3120,Z7304,Z3120,Z3120⟩⟩,⟨⟨(R Z375 u40 40),Z4311,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u26 Z1295 26),(R Z5395 u103 103),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6534,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3263 127),(R (R Z7526 u24 24) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4668 u42 42) u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1471,(R (R (R Z5818 u42 42) u103 103) u106 106),Z1471,Z1471⟩,⟨(R Z2671 u36 36),Z6847,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3540,(R Z7696 u94 94),Z3540,Z3540⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4851 u72 72) u103 103),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 (R u100 Z1751 100) 102),(R (R Z6048 u24 24) u88 88),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u113 Z2940 113),Z7158,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z4186,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,⟨Z1083,Z5236,Z1083,Z1083⟩,⟨Z2197,(R (R Z6386 u24 24) u88 88),Z2197,Z2197⟩,⟨(R u127 Z3154 127),(R Z7343 u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4458 u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1311 26),(R (R Z5457 u42 42) u106 106),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u113 Z2529 113),Z6612,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3317,(R (R Z7558 u24 24) u88 88),Z3317,Z3317⟩⟩,⟨⟨Z692,(R Z4716 u112 112),Z692,Z692⟩,⟨Z1508,(R (R (R (R Z5847 u42 42) u106 106) u112 112) u120 120),Z1508,Z1508⟩,⟨Z2724,Z6942,Z2724,Z2724⟩,Z3613⟩,⟨⟨Z925,(R (R Z4900 u72 72) u112 112),Z925,Z925⟩,⟨(R u104 (R u100 Z1851 100) 104),Z6120,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z3002,(R (R (R Z7188 u24 24) u82 82) u88 88),Z3002,Z3002⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3886,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z974,(R (R Z5095 u42 42) u106 106),Z974,Z974⟩,⟨(R Z1923 u103 103),(R Z6200 u82 82),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u127 Z3063 127),(R Z7223 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z258,Z4246,Z258,Z258⟩,⟨(R Z1154 u24 24),(R (R (R Z5294 u42 42) u106 106) u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2302,Z6436,Z2302,Z2302⟩,⟨Z3220,(R Z7443 u94 94),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z556 79),(R Z4521 u103 103),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1393,(R Z5651 u120 120),Z1393,Z1393⟩,⟨(R u49 Z2551 49),(R (R Z6753 u82 82) u94 94),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3397,Z7596,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z727 15),(R Z4768 u72 72),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5954,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u102 Z2796 102),(R Z7048 u82 82),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4036 u72 72) u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1019 u82 82) u88 88),Z5147,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u102 Z1967 102),Z6272,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z3105,(R Z7256 u82 82),Z3105,Z3105⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4288 u42 42) u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1280,(R (R Z5356 u42 42) u106 106),Z1280,Z1280⟩,⟨Z2364,(R Z6494 u94 94),Z2364,Z2364⟩,⟨(R u127 Z3251 127),(R (R Z7510 u24 24) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u76 Z612 76),(R (R Z4640 u103 103) u120 120),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R u76 Z1430 76),(R (R Z5732 u42 42) u106 106),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u113 Z2632 113),(R (R Z6801 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3495,Z7662,Z3495,Z3495⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4795 u72 72) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5996,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2882 u24 24) u40 40),Z7102,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4158 u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1058,Z5197,Z1058,Z1058⟩,⟨Z2122,(R (R (R Z6360 u24 24) u88 88) u94 94),Z2122,Z2122⟩,⟨Z3124,(R (R Z7315 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨Z406,(R (R Z4342 u42 42) u106 106),Z406,Z406⟩,⟨(R u26 Z1299 26),(R (R (R Z5399 u42 42) u106 106) u112 112),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R Z2478 u40 40),Z6552,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3267 63),(R (R Z7530 u24 24) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4680 u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1494 u94 94),(R (R (R Z5822 u42 42) u103 103) u106 106),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u100 Z2687 100),(R (R Z6887 u24 24) u88 88),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3564,(R Z7726 u94 94),Z3564,Z3564⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4858 u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1787 u36 36),(R Z6060 u94 94),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2952 113),Z7171,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3811⟩⟩,⟨⟨⟨Z194,Z4202,Z194,Z194⟩,⟨Z1093,Z5246,Z1093,Z1093⟩,⟨Z2236,(R (R Z6391 u24 24) u88 88),Z2236,Z2236⟩,⟨(R u127 Z3165 127),Z7361,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u26 Z465 26),Z4466,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1355,(R (R Z5484 u103 103) u112 112),Z1355,Z1355⟩,⟨(R u113 Z2533 113),Z6656,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3324,(R (R Z7562 u24 24) u88 88),Z3324,Z3324⟩⟩,⟨⟨Z696,(R Z4726 u120 120),Z696,Z696⟩,⟨(R u26 Z1512 26),(R (R (R Z5851 u42 42) u106 106) u120 120),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2733 113),(R (R Z6949 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3617⟩,⟨⟨Z940,Z5058,Z940,Z940⟩,⟨(R u104 (R u100 Z1857 100) 104),Z6136,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z7199 u82 82),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3871,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z950,(R (R Z5066 u42 42) u106 106),Z950,Z950⟩,⟨(R u104 (R u100 Z1862 100) 104),(R Z6172 u82 82),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R u63 Z3025 63),(R (R (R Z7206 u24 24) u82 82) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4224 u103 103),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R (R Z1123 u82 82) u88 88) u94 94),(R Z5260 u103 103),(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R (R Z1123 u82 82) u88 88) u94 94)⟩,⟨Z2242,(R (R Z6400 u24 24) u88 88),Z2242,Z2242⟩,⟨Z3195,(R (R Z7399 u24 24) u88 88),Z3195,Z3195⟩⟩,⟨⟨Z512,(R (R Z4488 u42 42) u106 106),Z512,Z512⟩,⟨Z1364,(R (R Z5492 u42 42) u106 106),Z1364,Z1364⟩,⟨(R u113 Z2538 113),Z6684,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3352,(R Z7567 u94 94),Z3352,Z3352⟩⟩,⟨⟨Z708,(R Z4752 u72 72),Z708,Z708⟩,⟨(R u26 Z1517 26),(R (R Z5870 u112 112) u120 120),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨Z2753,(R (R Z6957 u24 24) u88 88),Z2753,Z2753⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3984 u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z985,(R Z5134 u112 112),Z985,Z985⟩,⟨(R u102 Z1956 102),(R Z6228 u82 82),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z3086,(R Z7234 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R Z272 u38 38),Z4262,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1176 u88 88),Z5301,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2318,(R Z6452 u94 94),Z2318,Z2318⟩,⟨(R Z3228 u94 94),(R (R Z7498 u24 24) u88 88),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z4527 u42 42) u106 106),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1399,(R (R Z5688 u42 42) u106 106),Z1399,Z1399⟩,⟨(R u113 Z2573 113),(R (R Z6765 u24 24) u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3455,Z7631,Z3455,Z3455⟩⟩,⟨⟨(R u15 Z737 15),(R (R (R Z4777 u42 42) u72 72) u106 106),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1630 u24 24),Z5968,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u63 Z2808 63),(R (R Z7082 u24 24) u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3697⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4122,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1025,(R (R Z5173 u42 42) u106 106),Z1025,Z1025⟩,⟨(R Z2001 u40 40),(R (R Z6294 u24 24) u88 88),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3111,(R Z7287 u82 82),Z3111,Z3111⟩⟩,⟨⟨(R u15 Z320 15),(R Z4298 u112 112),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1287,(R (R Z5366 u42 42) u106 106),Z1287,Z1287⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z6512 u94 94),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u127 Z3256 127),(R (R (R Z7516 u24 24) u88 88) u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u76 Z617 76),(R (R Z4652 u42 42) u106 106),(R u76 Z617 76),(R u76 Z617 76)⟩,⟨(R Z1442 u90 90),(R (R Z5737 u42 42) u106 106),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2647,Z6813,Z2647,Z2647⟩,⟨Z3510,Z7679,Z3510,Z3510⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4809 u72 72) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1712,Z6022,Z1712,Z1712⟩,⟨(R u49 Z2920 49),(R Z7118 u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3765⟩⟩,⟨⟨⟨Z147,Z4172,Z147,Z147⟩,⟨Z1071,(R Z5205 u120 120),Z1071,Z1071⟩,⟨(R Z2133 u106 106),(R (R Z6370 u24 24) u88 88),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3138 63),Z7320,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u1 Z424 1),Z4422,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u26 Z1304 26),(R Z5408 u112 112),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u49 Z2518 49),Z6572,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3272 63),(R (R Z7537 u24 24) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z671,(R Z4696 u112 112),Z671,Z671⟩,⟨(R u26 Z1501 26),(R (R (R Z5840 u42 42) u106 106) u120 120),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨Z2700,(R Z6913 u82 82),Z2700,Z2700⟩,Z3578⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R (R Z4885 u42 42) u72 72) u106 106) u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1817 u103 103),Z6088,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2965,(R (R Z7177 u82 82) u94 94),Z2965,Z2965⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3876,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z965,Z5076,Z965,Z965⟩,⟨Z1871,(R Z6184 u82 82),Z1871,Z1871⟩,⟨(R u127 Z3049 127),(R (R (R Z7211 u24 24) u82 82) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z227 65),Z4234,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1127 u82 82) u94 94),Z5266,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R (R (R Z2268 u12 12) u36 36) u42 42),(R Z6408 u94 94),(R (R (R Z2268 u12 12) u36 36) u42 42),(R (R (R Z2268 u12 12) u36 36) u42 42)⟩,⟨Z3200,(R (R Z7406 u24 24) u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4500 u112 112),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1371,Z5606,Z1371,Z1371⟩,⟨(R u49 Z2544 49),(R (R Z6717 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3372,Z7575,Z3372,Z3372⟩⟩,⟨⟨(R Z718 u94 94),(R Z4757 u72 72),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5890,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2766,(R Z6987 u94 94),Z2766,Z2766⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4006 u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z995 u24 24),(R Z5140 u103 103),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u102 Z1960 102),(R (R Z6240 u24 24) u88 88),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z3092,(R (R Z7238 u82 82) u94 94),Z3092,Z3092⟩⟩,⟨⟨(R u102 Z291 102),Z4267,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1181,(R Z5309 u112 112),Z1181,Z1181⟩,⟨Z2344,Z6464,Z2344,Z2344⟩,⟨(R u63 Z3237 63),(R (R Z7502 u24 24) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u76 Z604 76),(R Z4542 u120 120),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R u26 Z1409 26),Z5697,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u49 Z2597 49),Z6776,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3462,(R Z7637 u94 94),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z744 79),(R Z4783 u72 72),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1654 u88 88) u94 94),Z5978,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u63 Z2820 63),(R (R Z7086 u24 24) u88 88),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4128,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1038,(R (R Z5177 u42 42) u106 106),Z1038,Z1038⟩,⟨Z2096,Z6344,Z2096,Z2096⟩,⟨Z3115,(R Z7292 u82 82),Z3115,Z3115⟩⟩,⟨⟨Z354,Z4308,Z354,Z354⟩,⟨(R u26 Z1292 26),Z5371,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6526 u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3260 127),(R (R (R Z7520 u24 24) u88 88) u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4659 u42 42) u106 106) u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1467,(R Z5748 u112 112),Z1467,Z1467⟩,⟨Z2660,(R Z6834 u94 94),Z2660,Z2660⟩,⟨Z3525,Z7686,Z3525,Z3525⟩⟩,⟨⟨(R u15 Z767 15),(R (R (R Z4842 u42 42) u72 72) u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z6036 u82 82),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u49 Z2930 49),Z7136,(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3774⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R Z4180 u120 120),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1076,(R Z5218 u112 112),Z1076,Z1076⟩,⟨Z2191,(R (R Z6381 u24 24) u88 88),Z2191,Z2191⟩,⟨(R u127 Z3151 127),Z7340,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4450,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1308 26),(R (R Z5436 u42 42) u106 106),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u113 Z2526 113),Z6596,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3294 127),(R (R Z7554 u24 24) u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z689,(R (R Z4710 u112 112) u120 120),Z689,Z689⟩,⟨(R u26 Z1505 26),(R (R (R Z5844 u42 42) u106 106) u120 120),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u49 Z2712 49),Z6917,(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3593⟩,⟨⟨Z887,(R (R Z4894 u72 72) u112 112),Z887,Z887⟩,⟨(R u100 Z1848 100),(R (R Z6114 u24 24) u88 88),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u26 Z2980 26),(R Z7185 u82 82),(R u26 Z2980 26),(R u26 Z2980 26)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3882,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z970,(R Z5085 u120 120),Z970,Z970⟩,⟨(R Z1896 u38 38),(R (R Z6192 u82 82) u94 94),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z3057 127),(R Z7215 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z244,(R Z4240 u112 112),Z244,Z244⟩,⟨Z1142,(R Z5291 u103 103),Z1142,Z1142⟩,⟨Z2295,Z6420,Z2295,Z2295⟩,⟨Z3209,(R Z7423 u94 94),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z550 79),Z4508,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1389,(R (R (R Z5635 u42 42) u106 106) u120 120),Z1389,Z1389⟩,⟨(R u49 Z2548 49),(R Z6748 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3380,(R Z7583 u94 94),Z3380,Z3380⟩⟩,⟨⟨(R Z722 u94 94),(R (R Z4765 u72 72) u120 120),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5922,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u102 Z2787 102),(R Z7040 u82 82),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4028 u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1016,(R Z5144 u112 112),Z1016,Z1016⟩,⟨(R u104 (R u102 Z1964 102) 104),Z6256,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨Z3099,(R (R Z7247 u82 82) u94 94),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z302 15),Z4271,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1254,(R Z5348 u112 112),Z1254,Z1254⟩,⟨Z2351,Z6488,Z2351,Z2351⟩,⟨(R u127 Z3248 127),(R (R Z7507 u24 24) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u76 Z608 76),(R (R Z4634 u103 103) u112 112),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1427,(R (R (R Z5725 u42 42) u103 103) u106 106),Z1427,Z1427⟩,⟨(R u113 Z2622 113),(R (R Z6794 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3488,(R Z7642 u94 94),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4791 u72 72) u103 103),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5986 u94 94),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2855 u103 103) u120 120),(R (R Z7093 u24 24) u88 88),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4142,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1052,Z5193,Z1052,Z1052⟩,⟨(R Z2107 u42 42),(R (R Z6356 u24 24) u88 88),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3121,(R (R Z7308 u24 24) u88 88),Z3121,Z3121⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4312,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u26 Z1296 26),(R Z5396 u103 103),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2467,Z6536,Z2467,Z2467⟩,⟨Z3264,(R (R Z7527 u24 24) u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4669 u42 42) u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1490,(R (R (R (R Z5819 u42 42) u103 103) u106 106) u112 112),Z1490,Z1490⟩,⟨(R u100 Z2681 100),Z6878,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3542,(R Z7707 u94 94),Z3542,Z3542⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R (R Z4852 u42 42) u72 72) u106 106),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1765,Z6052,Z1765,Z1765⟩,⟨(R u113 Z2943 113),Z7159,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3800⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4188,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1084,(R (R Z5240 u42 42) u106 106),Z1084,Z1084⟩,⟨Z2198,(R (R Z6388 u24 24) u88 88),Z2198,Z2198⟩,⟨(R u127 Z3162 127),(R Z7349 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4460 u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u26 Z1314 26),(R Z5461 u120 120),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u113 Z2530 113),Z6616,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3318,(R (R Z7559 u24 24) u88 88),Z3318,Z3318⟩⟩,⟨⟨Z693,(R Z4718 u112 112),Z693,Z693⟩,⟨Z1509,(R (R (R Z5848 u42 42) u106 106) u112 112),Z1509,Z1509⟩,⟨(R u113 Z2727 113),(R (R Z6946 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3614⟩,⟨⟨Z926,(R (R Z4902 u72 72) u120 120),Z926,Z926⟩,⟨(R u100 Z1854 100),Z6122,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R Z3012 u106 106),(R Z7189 u82 82),(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3907,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z978,(R (R Z5120 u42 42) u106 106),Z978,Z978⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z6204 u82 82),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z3071,(R Z7224 u82 82),Z3071,Z3071⟩⟩,⟨⟨Z259,Z4249,Z259,Z259⟩,⟨Z1167,(R (R (R Z5295 u42 42) u106 106) u120 120),Z1167,Z1167⟩,⟨Z2303,Z6438,Z2303,Z2303⟩,⟨Z3224,(R (R Z7489 u24 24) u88 88),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z557 79),(R Z4522 u103 103),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1394,(R Z5655 u103 103),Z1394,Z1394⟩,⟨(R u113 Z2568 113),(R Z6754 u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3399,Z7601,Z3399,Z3399⟩⟩,⟨⟨(R u15 Z728 15),(R Z4771 u72 72),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1606,Z5956,Z1606,Z1606⟩,⟨(R u102 Z2798 102),(R Z7050 u82 82),(R u102 Z2798 102),(R u102 Z2798 102)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4038 u72 72) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1020 u82 82),(R (R (R Z5165 u42 42) u103 103) u106 106),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨(R u102 Z1968 102),Z6276,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z3106,(R Z7261 u82 82),Z3106,Z3106⟩⟩,⟨⟨(R u15 Z314 15),Z4292,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R Z1282 u90 90),Z5357,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u102 Z2382 102),(R Z6496 u94 94),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3252 127),(R (R Z7511 u24 24) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u76 Z613 76),(R Z4644 u103 103),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R u76 Z1437 76),(R (R Z5733 u42 42) u106 106),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R u113 Z2633 113),(R (R Z6802 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3496,Z7673,Z3496,Z3496⟩⟩,⟨⟨(R u79 Z752 79),(R Z4797 u72 72),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6000,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2883 u24 24) u40 40),Z7104,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4160 u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1063,(R Z5200 u103 103),Z1063,Z1063⟩,⟨Z2125,(R (R Z6362 u24 24) u88 88),Z2125,Z2125⟩,⟨(R u63 Z3125 63),(R (R Z7316 u24 24) u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4343 u42 42) u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u26 Z1300 26),(R (R (R Z5400 u42 42) u106 106) u120 120),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R Z2479 u40 40),Z6556,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3268 63),(R (R Z7531 u24 24) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4682 u120 120),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1495 u94 94),(R (R Z5828 u103 103) u112 112),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2688,(R Z6901 u82 82),Z2688,Z2688⟩,⟨Z3566,(R Z7729 u94 94),Z3566,Z3566⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R (R Z4876 u42 42) u72 72) u103 103) u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1788 u36 36),Z6068,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2953 113),(R Z7173 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4204,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1094,Z5247,Z1094,Z1094⟩,⟨Z2237,(R (R Z6392 u24 24) u88 88),Z2237,Z2237⟩,⟨(R u127 Z3166 127),Z7389,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4468,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨Z1356,(R (R Z5488 u42 42) u106 106),Z1356,Z1356⟩,⟨(R u113 Z2534 113),Z6660,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3325,(R (R Z7563 u24 24) u88 88),Z3325,Z3325⟩⟩,⟨⟨Z697,(R Z4728 u120 120),Z697,Z697⟩,⟨(R u26 Z1513 26),(R (R Z5852 u42 42) u106 106),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2739 113),(R (R Z6950 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3618⟩,⟨⟨Z941,Z5060,Z941,Z941⟩,⟨(R u100 Z1858 100),Z6148,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R (R Z3016 u90 90) u106 106),(R (R (R Z7202 u24 24) u82 82) u88 88),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3873,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z951,(R Z5069 u112 112),Z951,Z951⟩,⟨(R u104 (R u100 Z1863 100) 104),(R (R (R Z6178 u24 24) u82 82) u88 88),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u63 Z3031 63),(R (R (R Z7207 u24 24) u82 82) u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4225 u42 42) u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R Z5261 u42 42) u106 106),(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R (R Z1124 u82 82) u88 88) u94 94)⟩,⟨Z2248,Z6402,Z2248,Z2248⟩,⟨Z3196,(R (R (R Z7400 u24 24) u88 88) u94 94),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z524 15),Z4492,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1366,(R (R Z5493 u42 42) u106 106),Z1366,Z1366⟩,⟨(R u113 Z2540 113),Z6688,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3353,Z7569,Z3353,Z3353⟩⟩,⟨⟨Z710,(R Z4753 u72 72),Z710,Z710⟩,⟨(R u26 Z1518 26),(R Z5871 u112 112),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨Z2755,(R (R Z6958 u24 24) u88 88),Z2755,Z2755⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3986 u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z986,(R Z5135 u120 120),Z986,Z986⟩,⟨(R u102 Z1957 102),(R Z6230 u82 82),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z3087,(R Z7235 u82 82),Z3087,Z3087⟩⟩,⟨⟨Z281,Z4264,Z281,Z281⟩,⟨(R Z1177 u88 88),(R Z5303 u112 112),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2339,Z6454,Z2339,Z2339⟩,⟨(R Z3229 u94 94),(R (R Z7499 u24 24) u88 88),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u76 Z601 76),(R (R Z4528 u42 42) u106 106),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1401,(R (R (R Z5689 u42 42) u106 106) u112 112),Z1401,Z1401⟩,⟨(R u113 Z2575 113),Z6767,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3456,(R Z7633 u94 94),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z741 15),(R Z4779 u72 72),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1631 u24 24),Z5970,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u63 Z2811 63),(R (R Z7083 u24 24) u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4123,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1026,(R (R (R Z5174 u42 42) u106 106) u112 112),Z1026,Z1026⟩,⟨(R Z2002 u40 40),(R (R Z6296 u24 24) u88 88),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3112,(R Z7289 u82 82),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z340 79),(R Z4300 u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1289 26),Z5367,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2401,(R Z6516 u94 94),Z2401,Z2401⟩,⟨(R u127 Z3257 127),(R (R (R Z7517 u24 24) u88 88) u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z618,(R (R Z4653 u42 42) u106 106),Z618,Z618⟩,⟨Z1447,(R Z5743 u112 112),Z1447,Z1447⟩,⟨Z2652,Z6817,Z2652,Z2652⟩,⟨Z3517,Z7681,Z3517,Z3517⟩⟩,⟨⟨(R u15 Z761 15),(R (R (R Z4831 u42 42) u72 72) u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z6024,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2921 49),(R Z7123 u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3769⟩⟩,⟨⟨⟨Z153,(R Z4174 u112 112),Z153,Z153⟩,⟨Z1072,Z5206,Z1072,Z1072⟩,⟨(R Z2134 u106 106),(R (R Z6372 u24 24) u88 88),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3139 63),(R Z7321 u94 94),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4424,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 Z1305 26),(R Z5413 u112 112),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u49 Z2520 49),Z6580,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u63 Z3273 63),(R (R Z7541 u24 24) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z680,(R Z4698 u120 120),Z680,Z680⟩,⟨Z1502,(R (R Z5841 u42 42) u106 106),Z1502,Z1502⟩,⟨(R u49 Z2705 49),(R Z6914 u82 82),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3579⟩,⟨⟨(R u26 Z875 26),(R (R (R (R Z4886 u42 42) u72 72) u106 106) u120 120),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z6102 u82 82),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u26 Z2969 26),(R Z7179 u82 82),(R u26 Z2969 26),(R u26 Z2969 26)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3879,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z966,Z5077,Z966,Z966⟩,⟨Z1885,(R Z6186 u82 82),Z1885,Z1885⟩,⟨(R u127 Z3050 127),(R (R (R Z7212 u24 24) u82 82) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4237 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R (R Z1128 u82 82) u88 88) u94 94),Z5267,(R (R (R Z1128 u82 82) u88 88) u94 94),(R (R (R Z1128 u82 82) u88 88) u94 94)⟩,⟨(R u100 (R u76 Z2277 76) 100),Z6410,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,⟨Z3201,(R (R Z7408 u24 24) u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4502 u120 120),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1375,(R (R Z5632 u42 42) u106 106),Z1375,Z1375⟩,⟨(R u49 Z2545 49),(R Z6731 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3373,Z7576,Z3373,Z3373⟩⟩,⟨⟨Z719,(R (R Z4760 u72 72) u103 103),Z719,Z719⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5902,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2768,(R Z6988 u94 94),Z2768,Z2768⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4020 u72 72) u103 103),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1004,(R (R Z5141 u42 42) u106 106),Z1004,Z1004⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6244,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z3093,(R (R Z7243 u82 82) u94 94),Z3093,Z3093⟩⟩,⟨⟨(R u102 Z293 102),Z4268,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1235,Z5312,Z1235,Z1235⟩,⟨Z2345,Z6472,Z2345,Z2345⟩,⟨(R u63 Z3238 63),(R (R Z7503 u24 24) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u76 Z605 76),Z4546,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1412,Z5700,Z1412,Z1412⟩,⟨(R u49 Z2598 49),Z6778,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3463,(R Z7638 u94 94),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z745 79),(R Z4786 u72 72),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1655 u94 94),Z5980,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u63 Z2826 63),(R (R Z7090 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4132,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1046,(R (R Z5187 u112 112) u120 120),Z1046,Z1046⟩,⟨Z2102,(R (R Z6350 u24 24) u88 88),Z2102,Z2102⟩,⟨Z3118,(R (R Z7293 u24 24) u88 88),Z3118,Z3118⟩⟩,⟨⟨Z364,Z4309,Z364,Z364⟩,⟨(R u26 Z1293 26),Z5372,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6528 u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3261 127),(R (R (R Z7521 u24 24) u88 88) u94 94),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z630 15),(R (R (R Z4660 u42 42) u106 106) u112 112),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1469,(R Z5751 u120 120),Z1469,Z1469⟩,⟨Z2665,(R Z6835 u94 94),Z2665,Z2665⟩,⟨Z3536,(R Z7692 u94 94),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4845 u72 72) u112 112),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R Z1737 u38 38) u42 42),Z6042,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u49 Z2932 49),Z7141,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3793⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z4182,(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨Z1081,Z5220,Z1081,Z1081⟩,⟨Z2192,(R (R Z6382 u24 24) u88 88),Z2192,Z2192⟩,⟨(R u127 Z3152 127),Z7341,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4454 u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u26 Z1309 26),(R (R Z5447 u42 42) u106 106),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u113 Z2527 113),Z6600,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3297 127),(R (R Z7555 u24 24) u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z690,(R (R Z4712 u112 112) u120 120),Z690,Z690⟩,⟨(R u26 Z1506 26),(R (R Z5845 u42 42) u106 106),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2717 49),(R (R Z6918 u24 24) u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3595⟩,⟨⟨Z917,(R (R (R Z4898 u72 72) u112 112) u120 120),Z917,Z917⟩,⟨(R u104 (R u100 Z1849 100) 104),(R (R Z6116 u24 24) u88 88),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R Z2986 u42 42),(R Z7186 u82 82),(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3884,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z972,Z5087,Z972,Z972⟩,⟨(R u102 Z1905 102),(R Z6194 u82 82),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z3061 127),(R (R Z7216 u82 82) u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z247,(R Z4242 u120 120),Z247,Z247⟩,⟨(R Z1151 u24 24),(R (R Z5292 u42 42) u106 106),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2300,Z6428,Z2300,Z2300⟩,⟨Z3214,(R Z7439 u94 94),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z551 79),Z4510,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1390,(R (R Z5636 u42 42) u106 106),Z1390,Z1390⟩,⟨(R u49 Z2549 49),(R (R (R Z6750 u24 24) u82 82) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3392,(R Z7584 u94 94),Z3392,Z3392⟩⟩,⟨⟨(R Z723 u94 94),(R Z4766 u72 72),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5934,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2788,(R (R Z7042 u82 82) u94 94),Z2788,Z2788⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4032 u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z5145 u120 120),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6260,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z3100,(R Z7254 u82 82),Z3100,Z3100⟩⟩,⟨⟨(R u15 Z305 15),(R Z4282 u103 103),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1273,Z5350,Z1273,Z1273⟩,⟨Z2352,Z6490,Z2352,Z2352⟩,⟨(R u127 Z3249 127),(R (R Z7508 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u76 Z610 76),(R (R Z4636 u103 103) u112 112),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨(R u76 Z1428 76),(R (R Z5729 u103 103) u120 120),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u113 Z2623 113),(R (R (R Z6795 u24 24) u88 88) u94 94),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3489,Z7658,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R Z4792 u42 42) u72 72) u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5988 u94 94),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2860,(R (R Z7094 u24 24) u88 88),Z2860,Z2860⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4144,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1053,Z5195,Z1053,Z1053⟩,⟨(R Z2108 u42 42),(R (R (R Z6358 u24 24) u88 88) u94 94),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3122,(R (R (R Z7309 u24 24) u88 88) u94 94),Z3122,Z3122⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4340 u103 103),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u26 Z1297 26),(R (R Z5397 u42 42) u106 106),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R Z2475 u40 40),Z6540,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u63 Z3265 63),(R (R Z7528 u24 24) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4672 u42 42) u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1491,(R (R (R (R Z5820 u42 42) u103 103) u106 106) u120 120),Z1491,Z1491⟩,⟨Z2682,Z6882,Z2682,Z2682⟩,⟨Z3543,(R Z7724 u94 94),Z3543,Z3543⟩⟩,⟨⟨Z811,(R (R Z4855 u72 72) u112 112),Z811,Z811⟩,⟨Z1783,Z6054,Z1783,Z1783⟩,⟨(R u113 Z2946 113),Z7163,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3808⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z4190,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1085,(R Z5243 u112 112),Z1085,Z1085⟩,⟨Z2203,(R (R Z6389 u24 24) u88 88),Z2203,Z2203⟩,⟨(R u127 Z3163 127),(R Z7350 u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z455,Z4462,Z455,Z455⟩,⟨Z1341,Z5463,Z1341,Z1341⟩,⟨(R u113 Z2531 113),Z6624,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3320,(R (R Z7560 u24 24) u88 88),Z3320,Z3320⟩⟩,⟨⟨Z694,(R Z4720 u112 112),Z694,Z694⟩,⟨Z1510,(R (R (R Z5849 u42 42) u106 106) u112 112),Z1510,Z1510⟩,⟨(R u113 Z2731 113),(R (R Z6947 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3615⟩,⟨⟨Z934,(R Z4903 u72 72),Z934,Z934⟩,⟨(R u104 (R u100 Z1855 100) 104),Z6124,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R Z3013 u90 90),(R (R Z7191 u82 82) u94 94),(R Z3013 u90 90),(R Z3013 u90 90)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z3978 u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z979,(R Z5124 u120 120),Z979,Z979⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z6212 u82 82),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z3079,(R Z7226 u82 82),Z3079,Z3079⟩⟩,⟨⟨Z261,Z4250,Z261,Z261⟩,⟨Z1168,(R (R Z5296 u42 42) u106 106),Z1168,Z1168⟩,⟨Z2304,Z6444,Z2304,Z2304⟩,⟨(R Z3225 u94 94),(R (R (R Z7490 u24 24) u88 88) u94 94),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4523 u103 103),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u26 Z1395 26),(R (R Z5656 u42 42) u106 106),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u113 Z2569 113),(R Z6759 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3415,Z7619,Z3415,Z3415⟩⟩,⟨⟨(R u15 Z731 15),(R Z4772 u72 72),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1627 u24 24),Z5960,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u102 Z2799 102),(R Z7052 u82 82),(R u102 Z2799 102),(R u102 Z2799 102)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4040 u72 72) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1021 u88 88),(R (R Z5168 u103 103) u112 112),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u102 Z1969 102),Z6280,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z3108,(R Z7279 u82 82),Z3108,Z3108⟩⟩,⟨⟨(R u15 Z315 15),Z4294,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1283 u90 90),Z5361,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u102 Z2383 102),(R Z6498 u94 94),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3253 127),(R (R (R Z7512 u24 24) u88 88) u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u76 Z614 76),(R Z4648 u103 103),(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1438,(R (R (R Z5734 u42 42) u106 106) u112 112),Z1438,Z1438⟩,⟨(R u113 Z2634 113),(R (R Z6803 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3498,Z7676,Z3498,Z3498⟩⟩,⟨⟨(R u79 Z753 79),(R Z4798 u72 72),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6008,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2884 u24 24) u40 40),Z7106,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4161 u42 42) u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1064,(R (R Z5201 u42 42) u106 106),Z1064,Z1064⟩,⟨Z2128,(R (R Z6364 u24 24) u88 88),Z2128,Z2128⟩,⟨(R u63 Z3127 63),(R (R Z7317 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4344 u42 42) u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 Z1301 26),(R (R Z5401 u42 42) u106 106),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u49 Z2509 49),Z6564,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3269 63),(R (R Z7534 u24 24) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4684 u120 120),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1496 u94 94),(R Z5837 u103 103),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u100 Z2689 100),(R (R (R Z6903 u24 24) u82 82) u88 88),(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3572,(R Z7731 u94 94),Z3572,Z3572⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z4879 u72 72) u103 103) u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1789 u36 36),Z6072,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2955 113),(R (R (R Z7174 u24 24) u82 82) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4206,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1095,(R (R Z5251 u42 42) u106 106),Z1095,Z1095⟩,⟨Z2238,(R (R Z6394 u24 24) u88 88),Z2238,Z2238⟩,⟨Z3177,Z7392,Z3177,Z3177⟩⟩,⟨⟨(R u76 Z486 76),Z4470,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1357,(R (R Z5489 u42 42) u106 106),Z1357,Z1357⟩,⟨(R u113 Z2535 113),Z6668,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3326,(R (R Z7564 u24 24) u88 88),Z3326,Z3326⟩⟩,⟨⟨Z702,Z4730,Z702,Z702⟩,⟨Z1514,(R (R Z5863 u112 112) u120 120),Z1514,Z1514⟩,⟨(R u113 Z2744 113),(R (R Z6954 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3619⟩,⟨⟨Z943,Z5061,Z943,Z943⟩,⟨(R u100 Z1859 100),Z6152,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R (R Z3017 u90 90) u106 106),(R (R (R Z7203 u24 24) u82 82) u88 88),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3874,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z960,Z5071,Z960,Z960⟩,⟨(R u100 Z1864 100),(R (R (R Z6180 u24 24) u82 82) u88 88),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u63 Z3037 63),(R (R (R Z7209 u24 24) u82 82) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4227 u42 42) u106 106),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1125 u82 82) u88 88),Z5262,(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R (R (R Z2264 u12 12) u36 36) u42 42),Z6404,(R (R (R Z2264 u12 12) u36 36) u42 42),(R (R (R Z2264 u12 12) u36 36) u42 42)⟩,⟨Z3197,(R (R Z7401 u24 24) u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z525 15),Z4496,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1369,(R Z5505 u112 112),Z1369,Z1369⟩,⟨(R u49 Z2542 49),Z6713,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3357,Z7572,Z3357,Z3357⟩⟩,⟨⟨Z712,(R Z4755 u72 72),Z712,Z712⟩,⟨(R u26 Z1519 26),(R Z5872 u120 120),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2757,Z6959,Z2757,Z2757⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3992 u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z990,Z5136,Z990,Z990⟩,⟨(R u102 Z1958 102),(R Z6232 u82 82),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z3088,(R Z7236 u82 82),Z3088,Z3088⟩⟩,⟨⟨(R u102 Z282 102),Z4265,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R Z1179 u88 88),(R (R Z5307 u112 112) u120 120),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2342,Z6456,Z2342,Z2342⟩,⟨(R u63 Z3232 63),(R (R Z7500 u24 24) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u76 Z602 76),Z4530,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u26 Z1405 26),(R (R (R Z5690 u42 42) u106 106) u120 120),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2594,(R Z6768 u94 94),Z2594,Z2594⟩,⟨Z3458,(R Z7634 u94 94),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4780 u72 72) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1651,(R (R Z5974 u24 24) u88 88),Z1651,Z1651⟩,⟨(R u63 Z2814 63),(R (R (R Z7084 u24 24) u88 88) u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3706⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4124,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1027,(R (R (R Z5175 u42 42) u106 106) u120 120),Z1027,Z1027⟩,⟨Z2083,Z6298,Z2083,Z2083⟩,⟨Z3113,(R Z7290 u82 82),Z3113,Z3113⟩⟩,⟨⟨(R u79 Z343 79),(R Z4302 u120 120),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1290 26),(R Z5369 u112 112),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6520 u94 94),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3258 127),(R (R (R Z7518 u24 24) u88 88) u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4656 u42 42) u106 106),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1464,Z5746,Z1464,Z1464⟩,⟨Z2654,(R Z6818 u94 94),Z2654,Z2654⟩,⟨Z3521,Z7684,Z3521,Z3521⟩⟩,⟨⟨(R u15 Z762 15),(R Z4832 u72 72),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z6026,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2927 49),(R Z7124 u94 94),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3771⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z4176 u112 112),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1074,Z5207,Z1074,Z1074⟩,⟨Z2135,(R (R Z6378 u24 24) u88 88),Z2135,Z2135⟩,⟨(R u63 Z3140 63),(R Z7332 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4426,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1306 26),(R Z5414 u112 112),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R u49 Z2524 49),Z6584,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3274 63),(R (R Z7543 u24 24) u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z686,Z4706,Z686,Z686⟩,⟨Z1503,(R (R Z5842 u42 42) u106 106),Z1503,Z1503⟩,⟨(R u49 Z2706 49),(R Z6915 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3589⟩,⟨⟨(R u26 Z879 26),(R (R (R Z4887 u42 42) u72 72) u106 106),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u100 Z1846 100),(R Z6104 u82 82),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u26 Z2972 26),(R Z7183 u82 82),(R u26 Z2972 26),(R u26 Z2972 26)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3880,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z967,(R (R Z5081 u42 42) u106 106),Z967,Z967⟩,⟨(R Z1893 u38 38),(R Z6188 u82 82),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z3051 127),(R (R (R Z7213 u24 24) u82 82) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4238 u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1129,(R (R (R Z5285 u42 42) u103 103) u106 106),Z1129,Z1129⟩,⟨(R u76 Z2278 76),Z6412,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3203,(R (R Z7409 u24 24) u88 88),Z3203,Z3203⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4504 u120 120),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1382,(R (R Z5633 u42 42) u106 106),Z1382,Z1382⟩,⟨(R u49 Z2546 49),(R (R Z6734 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3375,Z7577,Z3375,Z3375⟩⟩,⟨⟨(R Z720 u94 94),(R (R (R Z4761 u42 42) u72 72) u106 106),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5910 u94 94),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2776 u38 38),Z7034,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4022 u42 42) u72 72) u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1005,Z5142,Z1005,Z1005⟩,⟨(R u104 (R u102 Z1962 102) 104),Z6248,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨Z3094,(R (R Z7244 u82 82) u94 94),Z3094,Z3094⟩⟩,⟨⟨(R Z294 u72 72),Z4269,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u26 Z1236 26),(R (R Z5320 u42 42) u106 106),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2347,Z6476,Z2347,Z2347⟩,⟨(R u63 Z3241 63),(R (R Z7504 u24 24) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u76 Z606 76),Z4550,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1425,(R Z5704 u112 112),Z1425,Z1425⟩,⟨(R u49 Z2610 49),(R (R Z6779 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3465,(R Z7639 u94 94),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z746 79),(R Z4787 u72 72),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1656 u88 88) u94 94),Z5982,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u127 Z2847 127),(R (R Z7091 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4138,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1048,(R Z5188 u112 112),Z1048,Z1048⟩,⟨(R Z2104 u42 42),(R (R Z6352 u24 24) u88 88),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3119,(R Z7296 u94 94),Z3119,Z3119⟩⟩,⟨⟨(R Z374 u24 24),Z4310,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u26 Z1294 26),(R (R (R Z5390 u42 42) u103 103) u106 106),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6532 u94 94),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3262 127),(R (R Z7522 u24 24) u88 88),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4664 u42 42) u106 106) u120 120),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1470,(R (R (R Z5817 u42 42) u103 103) u106 106),Z1470,Z1470⟩,⟨(R Z2670 u36 36),(R Z6836 u94 94),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3539,(R Z7693 u94 94),Z3539,Z3539⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4848 u72 72),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u102 (R u100 Z1750 100) 102),(R (R Z6046 u24 24) u88 88),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨Z2935,Z7147,Z2935,Z2935⟩,Z3794⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4184,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1082,Z5221,Z1082,Z1082⟩,⟨Z2193,(R (R Z6383 u24 24) u88 88),Z2193,Z2193⟩,⟨(R u127 Z3153 127),Z7342,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4456 u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1310 26),(R Z5456 u103 103),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u113 Z2528 113),Z6608,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R (R Z3316 u112 112) u120 120),(R (R Z7557 u24 24) u88 88),(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩,⟨⟨Z691,(R Z4714 u112 112),Z691,Z691⟩,⟨(R u26 Z1507 26),(R (R Z5846 u42 42) u106 106),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2719 49),(R (R Z6932 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3596⟩,⟨⟨Z922,(R (R Z4899 u72 72) u112 112),Z922,Z922⟩,⟨(R u104 (R u100 Z1850 100) 104),Z6118,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨Z2992,(R Z7187 u82 82),Z2992,Z2992⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3885,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z973,(R Z5094 u103 103),Z973,Z973⟩,⟨(R u102 Z1906 102),(R Z6196 u82 82),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z3062 127),(R Z7222 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z249,(R Z4244 u120 120),Z249,Z249⟩,⟨(R Z1153 u24 24),(R (R Z5293 u42 42) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2301,Z6432,Z2301,Z2301⟩,⟨Z3215,(R Z7440 u94 94),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z555 79),Z4512,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1392,(R Z5649 u112 112),Z1392,Z1392⟩,⟨(R u49 Z2550 49),(R Z6752 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3395,(R Z7587 u94 94),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z726 15),(R Z4767 u72 72),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5950,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u102 Z2789 102),(R Z7043 u82 82),(R u102 Z2789 102),(R u102 Z2789 102)⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4034 u72 72) u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1018 u82 82) u88 88),Z5146,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z6264,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z3101,(R Z7255 u82 82),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z308 15),(R Z4284 u103 103),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1274,Z5352,Z1274,Z1274⟩,⟨Z2358,Z6492,Z2358,Z2358⟩,⟨(R u127 Z3250 127),(R (R Z7509 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u76 Z611 76),(R (R Z4638 u103 103) u120 120),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1429,(R Z5731 u103 103),Z1429,Z1429⟩,⟨(R u113 Z2624 113),(R (R Z6796 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3491,Z7659,Z3491,Z3491⟩⟩,⟨⟨(R u79 Z750 79),(R Z4793 u72 72),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5990,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2880 u40 40),(R Z7096 u94 94),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4146,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1057,Z5196,Z1057,Z1057⟩,⟨Z2121,(R (R (R Z6359 u24 24) u88 88) u94 94),Z2121,Z2121⟩,⟨Z3123,(R (R Z7310 u24 24) u88 88),Z3123,Z3123⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4341 u42 42) u106 106),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u26 Z1298 26),(R (R Z5398 u42 42) u106 106),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2477,Z6548,Z2477,Z2477⟩,⟨(R u63 Z3266 63),(R (R Z7529 u24 24) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4676,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1492,(R (R (R Z5821 u42 42) u103 103) u106 106),Z1492,Z1492⟩,⟨(R u100 Z2683 100),(R Z6884 u82 82),(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3563,(R Z7725 u94 94),Z3563,Z3563⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4856 u72 72) u120 120),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1786 u36 36),Z6056,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2947 113),Z7166,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3810⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),Z4192,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,⟨Z1086,Z5245,Z1086,Z1086⟩,⟨Z2214,(R (R Z6390 u24 24) u88 88),Z2214,Z2214⟩,⟨(R u127 Z3164 127),(R Z7352 u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z459,Z4464,Z459,Z459⟩,⟨Z1343,(R (R (R Z5481 u42 42) u103 103) u106 106),Z1343,Z1343⟩,⟨(R u113 Z2532 113),Z6628,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3322,(R (R Z7561 u24 24) u88 88),Z3322,Z3322⟩⟩,⟨⟨Z695,(R Z4724 u120 120),Z695,Z695⟩,⟨(R u26 Z1511 26),(R (R (R Z5850 u42 42) u106 106) u120 120),(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u113 Z2732 113),(R (R (R Z6948 u24 24) u88 88) u94 94),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3616⟩,⟨⟨Z935,Z5057,Z935,Z935⟩,⟨(R u104 (R u100 Z1856 100) 104),(R Z6128 u94 94),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z7198 u82 82),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3980 u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z980,Z5127,Z980,Z980⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z6216 u82 82),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨Z3080,(R (R Z7227 u82 82) u94 94),Z3080,Z3080⟩⟩,⟨⟨(R Z269 u38 38),Z4251,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1171,(R (R Z5297 u42 42) u106 106),Z1171,Z1171⟩,⟨Z2312,Z6448,Z2312,Z2312⟩,⟨(R Z3226 u94 94),(R (R Z7491 u24 24) u88 88),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4525 u42 42) u106 106),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u26 Z1396 26),(R Z5660 u120 120),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u113 Z2570 113),(R Z6760 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3420,Z7626,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z732 15),(R Z4773 u72 72),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1628 u24 24),(R Z5962 u82 82),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2801 u120 120),(R (R Z7054 u24 24) u88 88),(R Z2801 u120 120),(R Z2801 u120 120)⟩,Z3686⟩⟩,⟨⟨⟨Z88,(R Z4044 u72 72),Z88,Z88⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z5170 u103 103),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R u102 Z1975 102),Z6288,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z3109,(R Z7283 u82 82),Z3109,Z3109⟩⟩,⟨⟨(R u15 Z317 15),Z4295,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R Z1285 u90 90),Z5362,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2384,(R Z6500 u94 94),Z2384,Z2384⟩,⟨(R u127 Z3254 127),(R (R (R Z7513 u24 24) u88 88) u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u76 Z615 76),(R (R Z4649 u42 42) u106 106),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u76 Z1439 76),(R (R (R Z5735 u42 42) u106 106) u120 120),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u113 Z2635 113),(R (R Z6804 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3501,Z7677,Z3501,Z3501⟩⟩,⟨⟨(R u79 Z757 79),(R Z4802 u72 72),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6012,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7107 u94 94),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3763⟩⟩,⟨⟨⟨Z139,(R (R Z4163 u42 42) u106 106),Z139,Z139⟩,⟨Z1069,Z5202,Z1069,Z1069⟩,⟨(R Z2130 u106 106),(R (R Z6366 u24 24) u88 88),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3128 63),(R (R Z7318 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4356 u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 Z1302 26),(R (R Z5402 u42 42) u106 106),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u49 Z2514 49),Z6566,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3270 63),(R (R Z7535 u24 24) u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4688,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1497 u94 94),(R (R Z5838 u42 42) u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u100 Z2693 100),(R Z6904 u82 82),(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3574,Z7766,Z3574,Z3574⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z4883 u42 42) u72 72) u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u100 Z1799 100),Z6080,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2956 113),(R Z7175 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4208,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1096,(R Z5254 u112 112),Z1096,Z1096⟩,⟨Z2240,(R (R Z6396 u24 24) u88 88),Z2240,Z2240⟩,⟨Z3185,Z7395,Z3185,Z3185⟩⟩,⟨⟨(R u76 Z496 76),(R Z4482 u103 103),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1362,(R (R (R Z5490 u42 42) u106 106) u112 112),Z1362,Z1362⟩,⟨(R u113 Z2536 113),Z6672,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3327,(R (R Z7565 u24 24) u88 88),Z3327,Z3327⟩⟩,⟨⟨Z704,Z4732,Z704,Z704⟩,⟨Z1515,(R Z5865 u112 112),Z1515,Z1515⟩,⟨(R u113 Z2745 113),(R (R Z6955 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3620⟩,⟨⟨Z948,Z5062,Z948,Z948⟩,⟨(R u100 Z1860 100),Z6164,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z3018,(R (R (R (R Z7204 u24 24) u82 82) u88 88) u94 94),Z3018,Z3018⟩,Z3866⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26471 ok26471)
