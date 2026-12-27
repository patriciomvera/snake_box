import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s37094 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8658067521) (lf 1004400584847409194) (lf 57349)) (node (lf 774711505958748292) (lf 1008913530458210348) (lf 7231952416195958210572) (lf 774711505958748292)) (node (lf 1581121) (lf 7600923341861002149928) (lf 882808888305942588) (lf 1581121)) (node (lf 1827031) (lf 1116998268757803072) (lf 1827031) (lf 1827031))) (node (node (lf 1188989886728839174) (lf 3326251) (lf 1004411581171810364) (lf 1188989886728839174)) (node (lf 33538124898341) (lf 878307492936286266) (lf 9002893894868871446548) (lf 33538124898341)) (node (lf 58829979607051) (lf 6863008545114027376684) (lf 1098989367538319434) (lf 58829979607051)) (node (lf 16577781927) (lf 1135030259721961556) (lf 16577781927) (lf 16577781927))) (node (node (lf 14161207443) (lf 3227987) (lf 972891874627551295) (lf 14161207443)) (node (lf 31339638579221) (lf 1080987068958376032) (lf 9002893903664964468772) (lf 31339638579221)) (node (lf 1728595) (lf 119852807651374) (lf 1728595) (lf 1728595)) (node (lf 16577880243) (lf 1004393985764278284) (lf 16577880243) (lf 16577880243))) (node (node (lf 33537050976269) (lf 3441023) (lf 7231871349203642138632) (lf 33537050976269)) (node (lf 33539064487979) (lf 8265069172313467502620) (lf 9002947950159027896362) (lf 33539064487979)) (node (lf 48934106603593) (lf 105558753935412) (lf 48934106603593) (lf 48934106603593)) (node (lf 8389615707) (lf 122605479493652) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 1204363) (lf 17248821441) (lf 1098983323848310826) (lf 1204363)) (node (lf 88859811120682653817520134) (lf 13086818350) (lf 9002902897670079692812) (lf 88859811120682653817520134)) (node (lf 1614019) (lf 7896134297435675148328) (lf 972880880853516348) (lf 1614019)) (node (lf 876645) (lf 8855419045659984740416) (lf 876645) (lf 876645))) (node (node (lf 10403029131) (lf 3506487) (lf 909834883244310596) (lf 10403029131)) (node (lf 103915460059301) (lf 107215269298240) (lf 9003001981259928535060) (lf 103915460059301)) (node (lf 13624713357) (lf 864785691287486508) (lf 13624713357) (lf 13624713357)) (node (lf 7315742795) (lf 105015709261880) (lf 7315742795) (lf 7315742795))) (node (node (lf 10537312389) (lf 3440987) (lf 1098993765584617535) (lf 10537312389)) (node (lf 64325524299797) (lf 8043537106642709839900) (lf 9002983975657512042532) (lf 64325524299797)) (node (lf 133605092909203) (lf 927847081589604398) (lf 133605092909203) (lf 133605092909203)) (node (lf 112434676543674628493180980) (lf 1004413776973873164) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 121508719730829) (lf 107212853280796) (lf 7969822176946659196936) (lf 121508719730829)) (node (lf 9224227823600260169882) (lf 774711499716657192) (lf 7453367409167124955186) (lf 9224227823600260169882)) (node (lf 1794139) (lf 1008919572671742004) (lf 1794139) (lf 1794139)) (node (lf 70926889492541) (lf 1004410480049553444) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 4630814725) (lf 3195149) (lf 1004418177570586674) (lf 4630814725)) (node (lf 31338833158153) (lf 138551552344110) (lf 7969732111551181389844) (lf 31338833158153)) (node (lf 56630151028807) (lf 9298122875837170237480) (lf 9002947964452679057476) (lf 56630151028807)) (node (lf 1925315) (lf 138546787287112) (lf 1925315) (lf 1925315))) (node (node (lf 10537246853) (lf 3522881) (lf 1098986074036666436) (lf 10537246853)) (node (lf 3154485289) (lf 123156241842248) (lf 7969759141945038684196) (lf 3154485289)) (node (lf 100949364644900102929465358) (lf 1135001672419442732) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13429788191944845590572) (lf 860285394489851912) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 14563860629) (lf 3342691) (lf 1098999268176199772) (lf 14563860629)) (node (lf 93696104730989123407757334) (lf 9297933718055750565916) (lf 9002857875967457067046) (lf 93696104730989123407757334)) (node (lf 51133264076869) (lf 1080977167783411758) (lf 51133264076869) (lf 51133264076869)) (node (lf 16712130803) (lf 1004392886789505044) (lf 16712130803) (lf 16712130803))) (node (node (lf 1269903) (lf 819747495654899752) (lf 7674737322161552801800) (lf 1269903)) (node (lf 68723839311917) (lf 963862685005758504) (lf 9003001997752602951730) (lf 68723839311917)) (node (lf 9224371956933029609626) (lf 1117024657037197364) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445872513900345000124) (lf 122606553235492) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 4765048839) (lf 3522847) (lf 909832140437930040) (lf 4765048839)) (node (lf 58827831894059) (lf 136347495456820) (lf 9002812830075578630164) (lf 58827831894059)) (node (lf 8486466157489704943750) (lf 1008900880973807660) (lf 7969939304621831503942) (lf 8486466157489704943750)) (node (lf 16443547845) (lf 8855401038958056620110) (lf 16443547845) (lf 16443547845))) (node (node (lf 14026924169) (lf 3244363) (lf 108858899685446) (lf 14026924169)) (node (lf 63225878470707) (lf 123158389325908) (lf 7969822192339821985828) (lf 63225878470707)) (node (lf 62128917192783) (lf 9150548925446248644652) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584194641) (lf 972882532000006152) (lf 7584194641) (lf 7584194641))) (node (node (lf 3959660571) (lf 3408249) (lf 6567707497755597504520) (lf 3959660571)) (node (lf 66524279119913) (lf 7084387479601361141788) (lf 6936777505910978658346) (lf 66524279119913)) (node (lf 65426781003847) (lf 1135030259721961518) (lf 65426781003847) (lf 65426781003847)) (node (lf 13872496543863466033208) (lf 891794096455729172) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 417827) (lf 107213926809644) (lf 6936714439023520940044) (lf 417827)) (node (lf 139101174472861) (lf 6863008542915004121128) (lf 891813888537444408) (lf 139101174472861)) (node (lf 123709890977949) (lf 1135007169977679926) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105567) (lf 909832139229970470) (lf 2105567) (lf 2105567))))) (node (node (node (node (lf 90119) (lf 8657969249) (lf 1004406082405629994) (lf 90119)) (node (lf 1026915284114751620) (lf 1116999921515298860) (lf 9002839847275296391180) (lf 1026915284114751620)) (node (lf 8657575993) (lf 8265006128515753967656) (lf 7969885255928744820796) (lf 8657575993)) (node (lf 106389051217826615441096736) (lf 8855365002464456196160) (lf 106389051217826615441096736) (lf 106389051217826615441096736))) (node (node (lf 11342520455) (lf 3195187) (lf 1004418178241675324) (lf 11342520455)) (node (lf 59927477723179) (lf 963877535123947578) (lf 7748542319452104507412) (lf 59927477723179)) (node (lf 12175328519691862294538) (lf 8264961094718503436332) (lf 972891875969794128) (lf 12175328519691862294538)) (node (lf 16711999657) (lf 9298140915524447191126) (lf 16711999657) (lf 16711999657))) (node (node (lf 7748434236364146507923) (lf 3375445) (lf 1098992666072973375) (lf 7748434236364146507923)) (node (lf 64325524299827) (lf 1117024662070427760) (lf 9002902910864219226148) (lf 64325524299827)) (node (lf 63228026200147) (lf 138546787024942) (lf 63228026200147) (lf 63228026200147)) (node (lf 9224480056519836713138) (lf 1004400582834143244) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 85835946946058649289785356) (lf 13086818339) (lf 7969759126551875895304) (lf 85835946946058649289785356)) (node (lf 94905178124558541550665754) (lf 1008892084881096732) (lf 9002983978956046925866) (lf 94905178124558541550665754)) (node (lf 66526426882121) (lf 1080969471201902644) (lf 66526426882121) (lf 66526426882121)) (node (lf 8255135803) (lf 860278799299035172) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 1597587) (lf 3195139) (lf 1004403883919212594) (lf 1597587)) (node (lf 1035920284480454790) (lf 13086916654) (lf 8117540246923703418892) (lf 1035920284480454790)) (node (lf 1613893) (lf 9150512894450206359592) (lf 1098981670956924988) (lf 1613893)) (node (lf 942187) (lf 9150593972437638709312) (lf 942187) (lf 942187))) (node (node (lf 11476885643) (lf 3309881) (lf 945863686705791044) (lf 11476885643)) (node (lf 846771849111306380) (lf 1008911880586788928) (lf 6936723459416915230756) (lf 846771849111306380)) (node (lf 14832771213) (lf 8043645201829859950636) (lf 14832771213) (lf 14832771213)) (node (lf 7181262891) (lf 118760074371160) (lf 7181262891) (lf 7181262891))) (node (node (lf 10256777044238822162438) (lf 3293533) (lf 990910678095855704) (lf 10256777044238822162438)) (node (lf 93091568025198314593337364) (lf 774704900902060060) (lf 6936741474914936373286) (lf 93091568025198314593337364)) (node (lf 1089990970752647314) (lf 1008911876090232878) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1135043461982863588) (lf 972882532268441612) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 990895282651873420) (lf 981891931620196380) (lf 7231970428395444469768) (lf 990895282651873420)) (node (lf 35738222026781) (lf 8043555127638289121320) (lf 882803390747803698) (lf 35738222026781)) (node (lf 104576584825608357357961242) (lf 123151745450036) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68726792364093) (lf 1004413778584485924) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 13221568645) (lf 3326221) (lf 1004423675128807474) (lf 13221568645)) (node (lf 12416524455) (lf 107215269134388) (lf 7231871355800711905300) (lf 12416524455)) (node (lf 56630687948871) (lf 9150593959243499175976) (lf 9002956971651933814852) (lf 56630687948871)) (node (lf 1597603) (lf 1008926169741606984) (lf 1597603) (lf 1597603))) (node (node (lf 1286285) (lf 3227973) (lf 909835982755938374) (lf 1286285)) (node (lf 7583686697) (lf 138551552344136) (lf 6789203550022498926628) (lf 7583686697)) (node (lf 131405532717255) (lf 8855364991469339918380) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584210991) (lf 860290892048072712) (lf 7584210991) (lf 7584210991))) (node (node (lf 12416360585) (lf 3260781) (lf 134148204101727) (lf 12416360585)) (node (lf 9076653869361651925142) (lf 864776894657445916) (lf 7674737338654227218470) (lf 9076653869361651925142)) (node (lf 48933972254741) (lf 119852807913518) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577880279) (lf 1004396185324437524) (lf 16577880279) (lf 16577880279))) (node (node (lf 1564823) (lf 92363808899107) (lf 7969903241739952013320) (lf 1564823)) (node (lf 68723570810909) (lf 1134999473395974184) (lf 9002857885863061717048) (lf 68723570810909)) (node (lf 68725987057755) (lf 864791188845625398) (lf 68725987057755) (lf 68725987057755)) (node (lf 1056891) (lf 860280998456541222) (lf 1056891) (lf 1056891)))) (node (node (node (lf 13355835527) (lf 3260709) (lf 1004418177973239864) (lf 13355835527)) (node (lf 102815948431499) (lf 878304194132918326) (lf 7748461254658811691028) (lf 102815948431499)) (node (lf 48933703852103) (lf 819749693805723692) (lf 972886378411655238) (lf 48933703852103)) (node (lf 7449927751) (lf 9150566958536455831630) (lf 7449927751) (lf 7449927751))) (node (node (lf 13959807116) (lf 3359055) (lf 1099000917913403462) (lf 13959807116)) (node (lf 92487031319405306755432466) (lf 981902379597906006) (lf 7305757420083579682852) (lf 92487031319405306755432466)) (node (lf 1513271052884099144) (lf 9150593961442522431532) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 140753663541456) (lf 1004423672310235144) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 10537361555) (lf 3539321) (lf 9002677715489687502856) (lf 10537361555)) (node (lf 11511308765289750364200) (lf 864776895194464284) (lf 7453313361573549899818) (lf 11511308765289750364200)) (node (lf 135804250415315) (lf 864791188308672564) (lf 135804250415315) (lf 135804250415315)) (node (lf 16712130777) (lf 936853735786283028) (lf 16712130777) (lf 16712130777))) (node (node (lf 1466531) (lf 878301994438541356) (lf 7969732107153134878732) (lf 1466531)) (node (lf 1135012671898730652) (lf 819747496795750440) (lf 7748569360841078079544) (lf 1135012671898730652)) (node (lf 16980386013) (lf 8265006138411358617658) (lf 16980386013) (lf 16980386013)) (node (lf 2056415) (lf 945860936248999974) (lf 2056415) (lf 2056415))))) (node (node (node (node (lf 1106053) (lf 17249050865) (lf 909832139498405930) (lf 1106053)) (node (lf 56628540153895) (lf 4496719918) (lf 7969840193544191967244) (lf 56628540153895)) (node (lf 1153027620231151800) (lf 927833887450136616) (lf 7969903270327254335548) (lf 1153027620231151800)) (node (lf 123709890961617) (lf 1008911876090396736) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1384585) (lf 3375413) (lf 105015977803836) (lf 1384585)) (node (lf 7315234853) (lf 1116999922454822970) (lf 9002947938064399990804) (lf 7315234853)) (node (lf 13893197963) (lf 7084387488397454164012) (lf 9002984000946279481426) (lf 13893197963)) (node (lf 16712081577) (lf 8855446081551400173658) (lf 16712081577) (lf 16712081577))) (node (node (lf 46732801187861) (lf 3359063) (lf 972892974609006674) (lf 46732801187861)) (node (lf 33538930286629) (lf 756690502392545308) (lf 7969930278730879074340) (lf 33538930286629)) (node (lf 63227757748243) (lf 100061195714606) (lf 63227757748243) (lf 63227757748243)) (node (lf 68727597867061) (lf 1004406080392364044) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 85837127663780156267462668) (lf 89620667023388) (lf 7305712368694143107080) (lf 85837127663780156267462668)) (node (lf 138001394393267) (lf 9298140883638609985564) (lf 7231952437086679138354) (lf 138001394393267)) (node (lf 66526963769417) (lf 5637734452) (lf 66526963769417) (lf 66526963769417)) (node (lf 16980598971) (lf 860285396368900132) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1409359877) (lf 3318163) (lf 882810542271004722) (lf 1409359877)) (node (lf 2751782949) (lf 119859854393390) (lf 6272631656766815633428) (lf 2751782949)) (node (lf 11953940565910847266882) (lf 1008898681950863400) (lf 8117459212916736180292) (lf 11953940565910847266882)) (node (lf 1990885) (lf 9298276011418640646208) (lf 1990885) (lf 1990885))) (node (node (lf 1206980094170578948) (lf 3506491) (lf 972885278027612228) (lf 1206980094170578948)) (node (lf 846771849111306380) (lf 1116998271643877440) (lf 747687705345048612) (lf 846771849111306380)) (node (lf 114362766885004) (lf 9298023798844391161900) (lf 114362766885004) (lf 114362766885004)) (node (lf 16846250155) (lf 1004379691844468744) (lf 16846250155) (lf 16846250155))) (node (node (lf 1761431) (lf 3440993) (lf 118754504335448) (lf 1761431)) (node (lf 31339772796951) (lf 7084324429206577840156) (lf 9002812839971183280166) (lf 31339772796951)) (node (lf 64327403610195) (lf 113254932742190) (lf 64327403610195) (lf 64327403610195)) (node (lf 138554908754148) (lf 1004423672578670604) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 778273) (lf 1116999920441557020) (lf 846751503984590856) (lf 778273)) (node (lf 68723570860085) (lf 9297933724652820332584) (lf 891810590002561074) (lf 68723570860085)) (node (lf 138003542139091) (lf 1008923970718318644) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852675792886373586534460) (lf 1004418176631062564) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 11074183301) (lf 3211543) (lf 1099000916571226162) (lf 11074183301)) (node (lf 11342749833) (lf 13086916660) (lf 9002776801278559600660) (lf 11342749833)) (node (lf 98531217785703672605851654) (lf 819749693805674540) (lf 9003002007648207601732) (lf 98531217785703672605851654)) (node (lf 7315693637) (lf 1135039055815114824) (lf 7315693637) (lf 7315693637))) (node (node (lf 1171471) (lf 3162439) (lf 945864779774967878) (lf 1171471)) (node (lf 7583834157) (lf 1008919577168183374) (lf 7674647265562168016932) (lf 7583834157)) (node (lf 8781650092566125297862) (lf 981879282807242796) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175194347) (lf 1004410478170505224) (lf 16175194347) (lf 16175194347))) (node (node (lf 101165137297544) (lf 3457393) (lf 6789032397843495747592) (lf 101165137297544)) (node (lf 35737953558581) (lf 819740897712701468) (lf 936839989206581286) (lf 35737953558581)) (node (lf 64327672045589) (lf 138546787287086) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577650871) (lf 1004403881905946644) (lf 16577650871) (lf 16577650871))) (node (node (lf 999903581216882830) (lf 963877533915988008) (lf 945830695786921992) (lf 999903581216882830)) (node (lf 106115557187757) (lf 92363808997416) (lf 7969876246530466807864) (lf 106115557187757)) (node (lf 68725718605853) (lf 8265006136212335362102) (lf 68725718605853) (lf 68725718605853)) (node (lf 1007727) (lf 1004403883113906214) (lf 1007727) (lf 1007727)))) (node (node (node (lf 7305658333200028598407) (lf 3211559) (lf 105015709368376) (lf 7305658333200028598407)) (node (lf 1053936882281627786) (lf 107214598209590) (lf 7969840197942238478356) (lf 1053936882281627786)) (node (lf 44535120437257) (lf 927836086473228332) (lf 7969930299621600002122) (lf 44535120437257)) (node (lf 6912794663) (lf 9298276019115222040654) (lf 6912794663) (lf 6912794663))) (node (node (lf 3422724115) (lf 3178833) (lf 972888576562495562) (lf 3422724115)) (node (lf 133603213598867) (lf 1117010368419266646) (lf 8117414159328276348964) (lf 133603213598867)) (node (lf 1712335) (lf 9298276000423524368428) (lf 1712335) (lf 1712335)) (node (lf 7986896947) (lf 1098983321566609416) (lf 7986896947) (lf 7986896947))) (node (node (lf 12550627475) (lf 3391869) (lf 6789140484234552836104) (lf 12550627475)) (node (lf 136901614297257) (lf 9150449837458353291292) (lf 846770195682263082) (lf 136901614297257)) (node (lf 118211661586583) (lf 1116992771199516724) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712114393) (lf 1004418175557320724) (lf 16712114393) (lf 16712114393))) (node (node (lf 29140078338053) (lf 878307491996762156) (lf 6567806579146423091212) (lf 29140078338053)) (node (lf 1564735) (lf 7084387486198430908456) (lf 9002956965054864048184) (lf 1564735)) (node (lf 1135030266232520860) (lf 1135009369000935482) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2023615) (lf 990896932522786854) (lf 2023615) (lf 2023615))))) (node (node (node (node (lf 1597573) (lf 17249018081) (lf 972882534281707562) (lf 1597573)) (node (lf 56628540137479) (lf 102265520603182) (lf 882782500026875916) (lf 56628540137479)) (node (lf 565315) (lf 1080956277062434856) (lf 936852083834486844) (lf 565315)) (node (lf 1153045214564942040) (lf 8265105220901695832128) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 2885804043) (lf 3522869) (lf 891820491177246788) (lf 2885804043)) (node (lf 33538124849165) (lf 105557948653632) (lf 9002956945263654748180) (lf 33538124849165)) (node (lf 14027415749) (lf 8264979109117012951084) (lf 9003002018643323879512) (lf 14027415749)) (node (lf 136354878750888) (lf 9298276029010826690656) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 10182981059645083369476) (lf 3490135) (lf 1004423677276291154) (lf 10182981059645083369476)) (node (lf 64325255864357) (lf 7084306414808068325404) (lf 945846088949710884) (lf 64325255864357)) (node (lf 102158438020455122562727954) (lf 963872580610506798) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 64328208916533) (lf 891817738975625228) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 121508719730843) (lf 837759151358033948) (lf 7231952413996934955016) (lf 121508719730843)) (node (lf 7010609527555859234970) (lf 774711498374479912) (lf 7231970451485188653106) (lf 7010609527555859234970)) (node (lf 15101272279) (lf 131948912115764) (lf 15101272279) (lf 15101272279)) (node (lf 16846250171) (lf 860290893927120932) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 2483134469) (lf 3227913) (lf 1004413779524010034) (lf 2483134469)) (node (lf 2751782921) (lf 131954482479150) (lf 7231862348601457147924) (lf 2751782921)) (node (lf 11953940565910645915652) (lf 8043744278822639026216) (lf 8117477227315245695044) (lf 11953940565910645915652)) (node (lf 1990887) (lf 119852807913544) (lf 1990887) (lf 1990887))) (node (node (lf 1206988891270258692) (lf 3375425) (lf 1004423676336767044) (lf 1206988891270258692)) (node (lf 3154436111) (lf 113262784528456) (lf 7231889378995314442276) (lf 3154436111)) (node (lf 1695823) (lf 981879282807144492) (lf 1695823) (lf 1695823)) (node (lf 68726792429613) (lf 738665112055087112) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 14429642887) (lf 3539297) (lf 1098997064119607384) (lf 14429642887)) (node (lf 65424633258007) (lf 7895981168451274506268) (lf 7969822193439333613606) (lf 65424633258007)) (node (lf 51132995624981) (lf 131948912115758) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121147447) (lf 1098955282677751820) (lf 8121147447) (lf 8121147447))) (node (node (lf 188431) (lf 92369915854888) (lf 7748515291257270468616) (lf 188431)) (node (lf 35738221977645) (lf 864783491727212584) (lf 9002947954557074407474) (lf 35738221977645)) (node (lf 138003407790235) (lf 1008926169741606964) (lf 138003407790235) (lf 138003407790235)) (node (lf 141304224522429) (lf 990896932388569124) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1105927) (lf 3490077) (lf 882806688410271800) (lf 1105927)) (node (lf 32438747504683) (lf 123158389325876) (lf 7305712375291212873748) (lf 32438747504683)) (node (lf 1035945575865442498) (lf 927836086473179180) (lf 9002920943954426413126) (lf 1035945575865442498)) (node (lf 6778560549) (lf 1008919572671791182) (lf 6778560549) (lf 6778560549))) (node (node (lf 1695887) (lf 3342663) (lf 1004421477447696454) (lf 1695887)) (node (lf 32439284441139) (lf 1135020368882270286) (lf 6936804524210208047140) (lf 32439284441139)) (node (lf 8781650092016033906830) (lf 1135001672419541036) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040911055) (lf 909801897895477256) (lf 16040911055) (lf 16040911055))) (node (node (lf 118759605043336) (lf 3309941) (lf 7969624018563054534664) (lf 118759605043336)) (node (lf 66524816023607) (lf 85767544537116) (lf 9002983976757023670310) (lf 66524816023607)) (node (lf 102762974726248130400518164) (lf 1008926169741606958) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 66528305946681) (lf 882810540257738772) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1335331) (lf 1080971124227833896) (lf 9003001974662858768392) (lf 1335331)) (node (lf 139100906021037) (lf 1008898681950601256) (lf 7674737348549831868472) (lf 139100906021037)) (node (lf 68725718556701) (lf 1008906378532159542) (lf 68725718556701) (lf 68725718556701)) (node (lf 115457138689183988937637950) (lf 882796792805621798) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1188972292462395396) (lf 3162411) (lf 1099000916973879352) (lf 1188972292462395396)) (node (lf 3020251173) (lf 1080963977066709046) (lf 7748515297854340235284) (lf 3020251173)) (node (lf 12101460473106039095304) (lf 1008900880973856812) (lf 9002956974950468698186) (lf 12101460473106039095304)) (node (lf 1892519) (lf 1135024762163740756) (lf 1892519) (lf 1892519))) (node (node (lf 10403094675) (lf 3293521) (lf 1098989372571549770) (lf 10403094675)) (node (lf 1089973376418857106) (lf 1080983770423492698) (lf 7674728330355460833316) (lf 1089973376418857106)) (node (lf 16175079633) (lf 4832264238) (lf 16175079633) (lf 16175079633)) (node (lf 16846332147) (lf 1004384090159480844) (lf 16846332147) (lf 16846332147))) (node (node (lf 14698373275) (lf 3539325) (lf 7969732104954111623176) (lf 14698373275)) (node (lf 16711688377) (lf 981870486714122268) (lf 9002893906963499352106) (lf 16711688377)) (node (lf 9076798002144061472918) (lf 1116994970222805044) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17249018041) (lf 990896931314827284) (lf 17249018041) (lf 17249018041))) (node (node (lf 88255274378863047984037892) (lf 107213927120940) (lf 765688909715030028) (lf 88255274378863047984037892)) (node (lf 516143) (lf 8264979106917989695528) (lf 1098979471933669432) (lf 516143)) (node (lf 778327) (lf 105558754000960) (lf 778327) (lf 778327)) (node (lf 2105473) (lf 1098983323579875366) (lf 2105473) (lf 2105473)))))) (node (node (node (node (node (lf 90117) (lf 8658034801) (lf 860288695306485802) (lf 90117)) (node (lf 1026915284316102818) (lf 1080958479508570156) (lf 7305739392490930634764) (lf 1026915284316102818)) (node (lf 4362575929) (lf 864783493069537320) (lf 9002893916859104002108) (lf 4362575929)) (node (lf 1827023) (lf 1135012667535720512) (lf 1827023) (lf 1827023))) (node (node (lf 1188989886728839172) (lf 3359023) (lf 909832140706365500) (lf 1188989886728839172)) (node (lf 24741897609229) (lf 107214866546746) (lf 7748524305053594992660) (lf 24741897609229)) (node (lf 12175328519692063694914) (lf 7084369473998944649260) (lf 7969939310119389642832) (lf 12175328519692063694914)) (node (lf 15503777959) (lf 1135043453861691476) (lf 15503777959) (lf 15503777959))) (node (node (lf 12013756563) (lf 3277139) (lf 972891881539829840) (lf 12013756563)) (node (lf 64325255864371) (lf 1117015865977405536) (lf 7674737337554715590692) (lf 64325255864371)) (node (lf 50033618231379) (lf 123151745187886) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846315731) (lf 860280996711710732) (lf 16846315731) (lf 16846315731))) (node (node (lf 51129237020685) (lf 3506559) (lf 7969741112153366380552) (lf 51129237020685)) (node (lf 67623924949035) (lf 8855364982673246896156) (lf 7969939289228668715050) (lf 67623924949035)) (node (lf 66526426882133) (lf 963875879145439284) (lf 66526426882133) (lf 66526426882133)) (node (lf 8389615675) (lf 1098983322371915796) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1335435) (lf 9482761497348356702400) (lf 1098971775352168490) (lf 1335435)) (node (lf 100616656707719) (lf 113260637044782) (lf 936825695555420172) (lf 100616656707719)) (node (lf 1630403) (lf 8043708250025619996712) (lf 9002983988851651575868) (lf 1630403)) (node (lf 942181) (lf 9150566950839874437184) (lf 942181) (lf 942181))) (node (node (lf 11476770955) (lf 3522871) (lf 1004413780731969604) (lf 11476770955)) (node (lf 95119232770189) (lf 963875884313002048) (lf 1098959680724369428) (lf 95119232770189)) (node (lf 14832722061) (lf 7600923344060025405484) (lf 14832722061) (lf 14832722061)) (node (lf 7315742763) (lf 105015977697340) (lf 7315742763) (lf 7315742763))) (node (node (lf 85771907383428) (lf 3473755) (lf 1098993770618060882) (lf 85771907383428)) (node (lf 64324987297813) (lf 8264898035527627112476) (lf 990882085223497764) (lf 64324987297813)) (node (lf 1089990970954113218) (lf 105558753935406) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 112434676557187076642734132) (lf 945860934504169484) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 846763051944411276) (lf 927848736091652124) (lf 8117396129536604045320) (lf 846763051944411276)) (node (lf 1548349) (lf 7600833269868454576168) (lf 7674728338052042227762) (lf 1548349)) (node (lf 51133398278219) (lf 1080977167783411764) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727329366109) (lf 891817740586237988) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 9463472261) (lf 3244301) (lf 972882534818578482) (lf 9463472261)) (node (lf 3825541129) (lf 107214597963828) (lf 738671709997269012) (lf 3825541129)) (node (lf 43435608825863) (lf 8265123222106065813544) (lf 7969939303522319876164) (lf 43435608825863)) (node (lf 1925283) (lf 1008923970718318664) (lf 1925283) (lf 1925283))) (node (node (lf 11610988677) (lf 3547567) (lf 1098986069003329604) (lf 11610988677)) (node (lf 4362461229) (lf 123158389325896) (lf 8117333094534983532580) (lf 4362461229)) (node (lf 100949364644900102929432590) (lf 927836086876094508) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13429788193594314358828) (lf 1004400582565707784) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 12416376969) (lf 3178861) (lf 1098999263142862940) (lf 12416376969)) (node (lf 101717107957927) (lf 85765397004316) (lf 7748515307749944885286) (lf 101717107957927)) (node (lf 64327672078421) (lf 1117005965339246638) (lf 64327672078421) (lf 64327672078421)) (node (lf 16712130791) (lf 860278798225293332) (lf 16712130791) (lf 16712130791))) (node (node (lf 1564827) (lf 878301994170105896) (lf 7748524298456525225992) (lf 1564827)) (node (lf 68723839311901) (lf 1008898681950552104) (lf 1098976173398786098) (lf 68723839311901)) (node (lf 9224371956382669815962) (lf 1135039055815114804) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153060609606779068) (lf 1098983323445657636) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 11208302727) (lf 3178789) (lf 1004413779926663224) (lf 11208302727)) (node (lf 90068884532267570048622626) (lf 138549404860468) (lf 6936804515414115024916) (lf 90068884532267570048622626)) (node (lf 44535120453701) (lf 1080958476085477420) (lf 8117513257211776352326) (lf 44535120453701)) (node (lf 16443547813) (lf 9150548944137946316878) (lf 16443547813) (lf 16443547813))) (node (node (lf 14026907785) (lf 3260747) (lf 122608834936902) (lf 14026907785)) (node (lf 92484965266054652776169490) (lf 131954482479188) (lf 828752498637864996) (lf 92484965266054652776169490)) (node (lf 62128917192777) (lf 8265123224305089069100) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577380161132323242064) (lf 972852292678778888) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 6107144219) (lf 3424633) (lf 7231790284410349322248) (lf 6107144219)) (node (lf 66524816023593) (lf 837755298235498524) (lf 7748434245155675324458) (lf 66524816023593)) (node (lf 103367511432038939215151126) (lf 1117024657037197358) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13872528070710259286072) (lf 1004411578487455764) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 1351843) (lf 94568939159596) (lf 7231862344203410636812) (lf 1351843)) (node (lf 139100905906333) (lf 7084369471799921393704) (lf 9002902921859335503928) (lf 139100905906333)) (node (lf 16980353243) (lf 8265105215404137693238) (lf 16980353243) (lf 16980353243)) (node (lf 2105535) (lf 1004413778718703654) (lf 2105535) (lf 2105535))))) (node (node (node (node (lf 155655) (lf 8657969217) (lf 882810541734133802) (lf 155655)) (node (lf 1368103) (lf 1135001675037114412) (lf 7231970430594467725324) (lf 1368103)) (node (lf 96718788228421268288241696) (lf 8855301938875533361192) (lf 891816087560699964) (lf 96718788228421268288241696)) (node (lf 106390194929471084095537184) (lf 9150512907644345892928) (lf 106390194929471084095537184) (lf 106390194929471084095537184))) (node (node (lf 1122437) (lf 3277107) (lf 972882535489667132) (lf 1122437)) (node (lf 59926403964941) (lf 981891933633462330) (lf 7969903248337021779988) (lf 59926403964941)) (node (lf 99740291233317385788735498) (lf 8855256905078282829868) (lf 1098992666073202768) (lf 99740291233317385788735498)) (node (lf 16712081637) (lf 8855446079352376918102) (lf 16712081637) (lf 16712081637))) (node (node (lf 1220629) (lf 3391829) (lf 1098992671106433104) (lf 1220629)) (node (lf 29140480991253) (lf 1135039060579942512) (lf 7969903257133114802212) (lf 29140480991253)) (node (lf 50033483997203) (lf 837769590141796398) (lf 50033483997203) (lf 50033483997203)) (node (lf 2007157) (lf 860288693293219852) (lf 2007157) (lf 2007157))) (node (node (lf 85837127537679366701088780) (lf 136352529055779) (lf 765686710691774472) (lf 85837127537679366701088780)) (node (lf 94905178124558541550600218) (lf 1134992876326518812) (lf 9003001993354556440618) (lf 94905178124558541550600218)) (node (lf 53332287332425) (lf 1116998268757737524) (lf 53332287332425) (lf 53332287332425)) (node (lf 16980599027) (lf 1004393987374891044) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 7158066364012550996100) (lf 3260675) (lf 860290894866645042) (lf 7158066364012550996100)) (node (lf 8486322021408760414342) (lf 117658683621422) (lf 972854492574449676) (lf 8486322021408760414342)) (node (lf 55531042054213) (lf 9298086847040151207976) (lf 7674737355146901635140) (lf 55531042054213)) (node (lf 106994141370981130044981282) (lf 9298167925027583557696) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13624369291) (lf 3359035) (lf 945863680263340100) (lf 13624369291)) (node (lf 103365704237220) (lf 1008913531800387648) (lf 7305658340891777351716) (lf 103365704237220)) (node (lf 14832672909) (lf 8265006130714777223212) (lf 14832672909) (lf 14832672909)) (node (lf 16040943819) (lf 120959097626716) (lf 16040943819) (lf 16040943819))) (node (node (lf 1237139) (lf 3318163) (lf 990910671653404760) (lf 1237139)) (node (lf 93091568025196665124454420) (lf 774704901304713244) (lf 7969759143044550311974) (lf 93091568025196665124454420)) (node (lf 8929206034056095482002) (lf 1080969471201902638) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1135043461982863588) (lf 972854491702034444) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 270363) (lf 1008913529384468508) (lf 7305757404690416893960) (lf 270363)) (node (lf 68723839311931) (lf 8264916056523206393896) (lf 9002893911361545863218) (lf 68723839311931)) (node (lf 104576584825608357357895706) (lf 131948912214068) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672658419804) (lf 936853736860024868) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 10000375941) (lf 3277077) (lf 105015306715186) (lf 10000375941)) (node (lf 11342766217) (lf 4832264227) (lf 7748380189865518874644) (lf 11342766217)) (node (lf 47834057990151) (lf 9298167911833444024360) (lf 8117540277710028996676) (lf 47834057990151)) (node (lf 8929278100447367282850) (lf 1080987063388209224) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1417357) (lf 3260741) (lf 1004413780866187334) (lf 1417357)) (node (lf 7583834159) (lf 113262784577614) (lf 6936777502612443775012) (lf 7583834159)) (node (lf 113813078204559) (lf 9150512896649229615148) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449927759) (lf 1004406080123928584) (lf 7449927759) (lf 7449927759))) (node (node (lf 14563844233) (lf 3309933) (lf 134155384815724) (lf 14563844233)) (node (lf 9076653869361651826838) (lf 1008892084880785436) (lf 7969885243834116915238) (lf 9076653869361651826838)) (node (lf 64327403610133) (lf 123151745450030) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577880247) (lf 860285395295158292) (lf 16577880247) (lf 16577880247))) (node (node (lf 1826967) (lf 107213658587176) (lf 7748569334452799012872) (lf 1826967)) (node (lf 68723570745373) (lf 819747494782468136) (lf 7305793459875714990136) (lf 68723570745373)) (node (lf 53332555816989) (lf 864791189650931766) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056887) (lf 860285396503117862) (lf 1056887) (lf 1056887)))) (node (node (node (lf 11208417415) (lf 3309861) (lf 972882535221231672) (lf 11208417415)) (node (lf 129205167038635) (lf 878307492667850806) (lf 7969822183543728963604) (lf 129205167038635)) (node (lf 44535120453641) (lf 837764092583641132) (lf 9002983994349209714758) (lf 44535120453641)) (node (lf 7449927719) (lf 9298140911126400680014) (lf 7449927719) (lf 7449927719))) (node (node (lf 13959807112) (lf 3440975) (lf 945866978798223434) (lf 13959807112)) (node (lf 102816619585683) (lf 1008923975214694486) (lf 7453331372673524531236) (lf 102816619585683)) (node (lf 1513271053890756686) (lf 9298167914032467279916) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1990771) (lf 105012488142856) (lf 1990771) (lf 1990771))) (node (node (lf 10537361547) (lf 3187075) (lf 6125057697579801018376) (lf 10537361547)) (node (lf 11511308769138242388008) (lf 7600923335263932383260) (lf 7969822195638356869162) (lf 11511308769138242388008)) (node (lf 135804250415303) (lf 100061195714612) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712130745) (lf 1004417076045676564) (lf 16712130745) (lf 16712130745))) (node (node (lf 1351717) (lf 837764099630121004) (lf 738667311950757900) (lf 1351717)) (node (lf 9298023808194401632412) (lf 7896026211044618059816) (lf 7969930289725995352120) (lf 9298023808194401632412)) (node (lf 15101304989) (lf 9298023806540972556346) (lf 15101304989) (lf 15101304989)) (node (lf 2056383) (lf 1004418176765280294) (lf 2056383) (lf 2056383))))) (node (node (node (node (lf 1138821) (lf 17249050849) (lf 1004413778987139114) (lf 1138821)) (node (lf 30239724199943) (lf 13086654510) (lf 846753703007846412) (lf 30239724199943)) (node (lf 140750441922748) (lf 92364614467624) (lf 909830486070214716) (lf 140750441922748)) (node (lf 141302345441489) (lf 1080969471202066496) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 1138699) (lf 3391797) (lf 122608163848252) (lf 1138699)) (node (lf 4094009357) (lf 1135009371618508858) (lf 7969939277134040809492) (lf 4094009357)) (node (lf 15772377291) (lf 837764093523214380) (lf 9003002015344788996178) (lf 15772377291)) (node (lf 136355549855972) (lf 9150593986731289870426) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 10182836931262867980292) (lf 3408215) (lf 1004421478253002834) (lf 10182836931262867980292)) (node (lf 33538930286613) (lf 756690502795198492) (lf 936838889694953508) (lf 33538930286613)) (node (lf 102158438020456222141603906) (lf 1008906378532012078) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 66528306044981) (lf 882810539720867852) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 85837127663781805736230924) (lf 107212853067804) (lf 7969795155348894924808) (lf 85837127663781805736230924)) (node (lf 103916399583387) (lf 8855446047466539712540) (lf 7969822200036403380274) (lf 103916399583387)) (node (lf 12691792317210438565960) (lf 117653516124212) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 16846315739) (lf 1004400584444756004) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 2483101701) (lf 3326211) (lf 882803389875388466) (lf 2483101701)) (node (lf 31338833174565) (lf 123156241842222) (lf 6567779561946705330196) (lf 31338833174565)) (node (lf 11953868501719538221060) (lf 1080956277062533160) (lf 891820485607211076) (lf 11953868501719538221060)) (node (lf 1876163) (lf 963883575726948424) (lf 1876163) (lf 1876163))) (node (node (lf 1206988890263601156) (lf 3522875) (lf 1004421477313478724) (lf 1206988890263601156)) (node (lf 103365704188044) (lf 1116999922857476160) (lf 9002758795676143108132) (lf 103365704188044)) (node (lf 120960239353996) (lf 927836086473392172) (lf 120960239353996) (lf 120960239353996)) (node (lf 15772246187) (lf 666607518017028104) (lf 15772246187) (lf 15772246187))) (node (node (lf 12282159251) (lf 3473761) (lf 122610042896472) (lf 12282159251)) (node (lf 65424767508531) (lf 774704902646890524) (lf 7231952430489609371686) (lf 65424767508531)) (node (lf 48933972369429) (lf 5637734446) (lf 48933972369429) (lf 48933972369429)) (node (lf 138555110105316) (lf 105012756578316) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 221207) (lf 1134996726765027356) (lf 9002857859474782650376) (lf 221207)) (node (lf 33539064438813) (lf 92362466770984) (lf 9002902918560800620594) (lf 33539064438813)) (node (lf 121510733439131) (lf 1080981565829988404) (lf 121510733439131) (lf 121510733439131)) (node (lf 139105067245757) (lf 972882533879054372) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 13221666949) (lf 3375389) (lf 860290895269298232) (lf 13221666949)) (node (lf 12416524425) (lf 117660831105076) (lf 6789203541226405904404) (lf 12416524425)) (node (lf 98531217821732469624815622) (lf 837764092583591980) (lf 1098986069003436100) (lf 98531217821732469624815622)) (node (lf 7315693605) (lf 1135043453861691464) (lf 7315693605) (lf 7315693605))) (node (node (lf 5301985295) (lf 3227975) (lf 1004418178912763974) (lf 5301985295)) (node (lf 7583834153) (lf 1008919579315667022) (lf 7969795170742057713700) (lf 7583834153)) (node (lf 8191291231262545068174) (lf 1008900880974118956) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175194343) (lf 891817738707189768) (lf 16175194343) (lf 16175194343))) (node (node (lf 118757323341960) (lf 3482023) (lf 6936606350433440595976) (lf 118757323341960)) (node (lf 31339772813353) (lf 837755296490618908) (lf 9002947947960004640806) (lf 31339772813353)) (node (lf 64327135043605) (lf 1008923970718318638) (lf 64327135043605) (lf 64327135043605)) (node (lf 9150697582724241866934) (lf 860290892853379092) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 4362346525) (lf 981891932425502760) (lf 9002956938666584981512) (lf 4362346525)) (node (lf 106115557187741) (lf 927833887449972776) (lf 8117450199120411656248) (lf 106115557187741)) (node (lf 68725987057749) (lf 9150449851752004452406) (lf 68725987057749) (lf 68725987057749)) (node (lf 1007711) (lf 860290894061338662) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1122313) (lf 3227943) (lf 122607895412792) (lf 1122313)) (node (lf 8633913990596238000266) (lf 963877534855512118) (lf 846758101054357524) (lf 8633913990596238000266)) (node (lf 48933166948361) (lf 94563637559340) (lf 9002947967751213940810) (lf 48933166948361)) (node (lf 1958119) (lf 981902372551442516) (lf 1958119) (lf 1958119))) (node (node (lf 5570207763) (lf 3211601) (lf 1004421477716131914) (lf 5570207763)) (node (lf 837769598262853778) (lf 1135024766928781398) (lf 846766897147379748) (lf 837769598262853778)) (node (lf 132506252353743) (lf 100059182432302) (lf 132506252353743) (lf 132506252353743)) (node (lf 8255332403) (lf 1098953083654496264) (lf 8255332403) (lf 8255332403))) (node (node (lf 14698111123) (lf 3416479) (lf 6936714436824497684488) (lf 14698111123)) (node (lf 16711622839) (lf 9298023790048298139676) (lf 9002857878166480322602) (lf 16711622839)) (node (lf 9076798002144061571270) (lf 1135007169977434164) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712114361) (lf 972882532805312532) (lf 16712114361) (lf 16712114361))) (node (node (lf 55528894341157) (lf 94568939323436) (lf 6936741460621285212172) (lf 55528894341157)) (node (lf 532543) (lf 837761894499958824) (lf 8117540271112959230008) (lf 532543)) (node (lf 1826911) (lf 8265105217603160948794) (lf 1826911) (lf 1826911)) (node (lf 1958111) (lf 1004423674323501094) (lf 1958111) (lf 1958111))))) (node (node (node (node (lf 1138823) (lf 17249018049) (lf 990896932791222314) (lf 1138823)) (node (lf 88858040197222780681601030) (lf 107214866432046) (lf 9002893890470824935436) (lf 88858040197222780681601030)) (node (lf 581699) (lf 1116985074618269736) (lf 9002947960054632546364) (lf 581699)) (node (lf 1153045214564942032) (lf 9150548936441364922432) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 2885902347) (lf 3359031) (lf 891820484734795844) (lf 2885902347)) (node (lf 59927477723173) (lf 107215269199936) (lf 8117540251321749930004) (lf 59927477723173)) (node (lf 14832771275) (lf 8855274919476792344620) (lf 1098997064119713880) (lf 14832771275)) (node (lf 136355549855912) (lf 105013293342740) (lf 136355549855912) (lf 136355549855912))) (node (node (lf 83418980840616371454885892) (lf 3277145) (lf 115461539594322) (lf 83418980840616371454885892)) (node (lf 64325255864341) (lf 756690504137375772) (lf 9002956954059747770404) (lf 64325255864341)) (node (lf 102158438020456222074355730) (lf 1008908577555300398) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 112434676557187077582389332) (lf 891789698409218060) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 103914386137229) (lf 878304192388087836) (lf 7305739390291907379208) (lf 103914386137229)) (node (lf 9224227824150620029098) (lf 6715389554328785485864) (lf 7969840214434912895026) (lf 9224227824150620029098)) (node (lf 16711885015) (lf 136347495497780) (lf 16711885015) (lf 16711885015)) (node (lf 16846119099) (lf 1004406082002976804) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 4630618117) (lf 3293449) (lf 936853737799548978) (lf 4630618117)) (node (lf 31338833174537) (lf 136350381572142) (lf 7305649324896429572116) (lf 31338833174537)) (node (lf 125357547602052) (lf 8265105207707556298792) (lf 9002920942854914785348) (lf 125357547602052)) (node (lf 1892547) (lf 123151745450056) (lf 1892547) (lf 1892547))) (node (node (lf 10537246859) (lf 3408193) (lf 107764958199876) (lf 10537246859)) (node (lf 25841409253391) (lf 13086916680) (lf 7305676355290286866468) (lf 25841409253391)) (node (lf 44535523139655) (lf 1008900880974020652) (lf 44535523139655) (lf 44535523139655)) (node (lf 110016824881924623630630956) (lf 1004392885984198664) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 14429905047) (lf 3162467) (lf 1099000919121363032) (lf 14429905047)) (node (lf 93694038668630720082395158) (lf 8264916049926136627228) (lf 9002839861568947552294) (lf 93694038668630720082395158)) (node (lf 64327135158341) (lf 136347495497774) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986896951) (lf 1099000914021089292) (lf 7986896951) (lf 7986896951))) (node (node (lf 778263) (lf 107213658374184) (lf 7969876220142187741192) (lf 778263)) (node (lf 35738221977629) (lf 92363808948264) (lf 7969939293626715226162) (lf 35738221977629)) (node (lf 9224371956933029675210) (lf 1135026961187029044) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139104664395965) (lf 1004423674189283364) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 2617319431) (lf 3522845) (lf 1004410481391730744) (lf 2617319431)) (node (lf 32438613270539) (lf 131954482479156) (lf 7674647256766074994708) (lf 32438613270539)) (node (lf 963883583311200390) (lf 94563637510188) (lf 7748569368537659473990) (lf 963883583311200390)) (node (lf 2007269) (lf 1117005965339295822) (lf 2007269) (lf 2007269))) (node (node (lf 13892706443) (lf 3424585) (lf 990900776048754758) (lf 13892706443)) (node (lf 32439150206995) (lf 117660831105108) (lf 7231952429390097743908) (lf 32439150206995)) (node (lf 1712209) (lf 8043744281021662281772) (lf 1712209) (lf 1712209)) (node (lf 1080995317913796814) (lf 936853734980976648) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1269787) (lf 3342709) (lf 630578721870413832) (lf 1269787)) (node (lf 66524279136297) (lf 1116978477548339228) (lf 9003001991155533185062) (lf 66524279136297)) (node (lf 1761367) (lf 1117012562409111598) (lf 1761367) (lf 1761367)) (node (lf 13872528070710259515480) (lf 882786897200971796) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 303139) (lf 1116999921246863400) (lf 1098953083654602760) (lf 303139)) (node (lf 139100906021021) (lf 1080956277062271016) (lf 7748524324844804292664) (lf 139100906021021)) (node (lf 12839492374438441861204) (lf 1116992771199664182) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2105595) (lf 1004410480183771174) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1188989884648439812) (lf 3195179) (lf 882810542942093372) (lf 1188989884648439812)) (node (lf 4094009387) (lf 1080971125167358006) (lf 7969876226739257507860) (lf 4094009387)) (node (lf 12101460473106039078920) (lf 1080958476085526572) (lf 8117540281008563880010) (lf 12101460473106039078920)) (node (lf 16040911047) (lf 1008926169741606996) (lf 16040911047) (lf 16040911047))) (node (node (lf 12013707411) (lf 3342673) (lf 1098989367538212938) (lf 12013707411)) (node (lf 8929061901273685835922) (lf 1117012567442522202) (lf 7748515306650433257508) (lf 8929061901273685835922)) (node (lf 1843409) (lf 113254932578350) (lf 1843409) (lf 1843409)) (node (lf 16443662547) (lf 860277698176778252) (lf 16443662547) (lf 16443662547))) (node (node (lf 8043618171440365453450) (lf 3359103) (lf 738665112927502344) (lf 8043618171440365453450)) (node (lf 16711622825) (lf 1008892084880998428) (lf 7969885246033140170794) (lf 16711622825)) (node (lf 9076798001593970114710) (lf 1135009369000722484) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16711884985) (lf 990873288258060308) (lf 16711884985) (lf 16711884985))) (node (node (lf 88255274414891845003001860) (lf 963877534184423468) (lf 7231925394598193938444) (lf 88255274414891845003001860)) (node (lf 1581247) (lf 8855274917277769089064) (lf 7305793462074738245692) (lf 1581247)) (node (lf 778319) (lf 963875879145504832) (lf 778319) (lf 778319)) (node (lf 8658067577) (lf 1098969576328912934) (lf 8658067577) (lf 8658067577)))))) (node (node (node (node (node (lf 155653) (lf 8658034785) (lf 1004403883382341674) (lf 155653)) (node (lf 8412490009117514285188) (lf 1080971124496269356) (lf 7969822179145682452492) (lf 8412490009117514285188)) (node (lf 4362575905) (lf 7896071247040891846696) (lf 7674737350748855124028) (lf 4362575905)) (node (lf 1843297) (lf 927847081992372288) (lf 1843297) (lf 1843297))) (node (node (lf 1122439) (lf 3211569) (lf 1004413780195098684) (lf 1122439)) (node (lf 59926403964965) (lf 927848738104918074) (lf 7969885233938512265236) (lf 59926403964965)) (node (lf 12175256455500754599946) (lf 819749695013699628) (lf 9002956978249003581520) (lf 12175256455500754599946)) (node (lf 16712081639) (lf 8265123247394833252438) (lf 16712081639) (lf 16712081639))) (node (node (lf 14161240211) (lf 3293523) (lf 1004421478118785104) (lf 14161240211)) (node (lf 33538661834789) (lf 1135030262339436640) (lf 7969885242734605287460) (lf 33538661834789)) (node (lf 63227757764691) (lf 131948911951918) (lf 63227757764691) (lf 63227757764691)) (node (lf 16846315699) (lf 1004396184787566604) (lf 16846315699) (lf 16846315699))) (node (node (lf 51131384569877) (lf 3539327) (lf 747672312182259720) (lf 51131384569877)) (node (lf 94902964506261946789871642) (lf 963856087936303132) (lf 8117540263416377835562) (lf 94902964506261946789871642)) (node (lf 53332287348809) (lf 981890277923356724) (lf 53332287348809) (lf 53332287348809)) (node (lf 8255332411) (lf 1098959680724262932) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 1597579) (lf 3162371) (lf 1099000916034355242) (lf 1597579)) (node (lf 819747502366670982) (lf 113262784528430) (lf 7969939272735994298380) (lf 819747502366670982)) (node (lf 1663171) (lf 8265069178910537269288) (lf 990895279363031100) (lf 1663171)) (node (lf 876647) (lf 9298140903429819285568) (lf 876647) (lf 876647))) (node (node (lf 13624254603) (lf 3178809) (lf 936856487451033668) (lf 13624254603)) (node (lf 103915460059277) (lf 963877535526600768) (lf 6567788577942053109796) (lf 103915460059277)) (node (lf 14832771269) (lf 864785692092792876) (lf 14832771269) (lf 14832771269)) (node (lf 7449960523) (lf 107764958093380) (lf 7449960523) (lf 7449960523))) (node (node (lf 1237015) (lf 3490139) (lf 1098993765584724050) (lf 1237015)) (node (lf 93089501971846011145191444) (lf 8855193845887406506012) (lf 9003001990056021557284) (lf 93089501971846011145191444)) (node (lf 981902380672499858) (lf 963875879145439278) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 139104933028083) (lf 945832893937762316) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 990878240020267148) (lf 107212853379100) (lf 828737105475076104) (lf 990878240020267148)) (node (lf 35738222026805) (lf 774711500521963560) (lf 7748515314347014651954) (lf 35738222026805)) (node (lf 67626072694859) (lf 1117005965339246644) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727329366077) (lf 891802892548751396) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 10000343173) (lf 3260685) (lf 1004421476105519154) (lf 10000343173)) (node (lf 92919941079177) (lf 102265520603188) (lf 9002749779680795328532) (lf 92919941079177)) (node (lf 56630687899719) (lf 9298140890235679752232) (lf 8117513256112264724548) (lf 56630687899719)) (node (lf 1990851) (lf 1080981565829988424) (lf 1990851) (lf 1990851))) (node (node (lf 1155205) (lf 3178821) (lf 1099000917779185732) (lf 1155205)) (node (lf 7583686701) (lf 131954482479176) (lf 765702103854563364) (lf 7583686701)) (node (lf 114912858300615) (lf 8043708252224643252268) (lf 114912858300615) (lf 114912858300615)) (node (lf 1957999) (lf 860288693024784392) (lf 1957999) (lf 1957999))) (node (node (lf 14563860617) (lf 3195245) (lf 1099000919389798492) (lf 14563860617)) (node (lf 7010591510958326464662) (lf 819740897712652316) (lf 7969876236634862157862) (lf 7010591510958326464662)) (node (lf 51133264076821) (lf 1135020364117164078) (lf 51133264076821) (lf 51133264076821)) (node (lf 16712130775) (lf 1004393986301149204) (lf 16712130775) (lf 16712130775))) (node (node (lf 1826971) (lf 864783498371137576) (lf 7969885227341442498568) (lf 1826971)) (node (lf 33538661785629) (lf 1080956277062221864) (lf 7969840217733447778360) (lf 33538661785629)) (node (lf 1810525) (lf 1135043453861691444) (lf 1810525) (lf 1810525)) (node (lf 1139548161054572732) (lf 1098968476817285156) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 13355786375) (lf 3195173) (lf 1004417078461595704) (lf 13355786375)) (node (lf 90068884478223274941366282) (lf 138546787147828) (lf 7231952420594004721684) (lf 90068884478223274941366282)) (node (lf 48933166964805) (lf 1116987273641312300) (lf 9002956972751445442630) (lf 48933166964805)) (node (lf 15369543845) (lf 9298122896727891165262) (lf 15369543845) (lf 15369543845))) (node (node (lf 9530605704) (lf 3293515) (lf 1098987173548294214) (lf 9530605704)) (node (lf 92487031319406406334308386) (lf 136352529055828) (lf 9002839860469435924516) (lf 92487031319406406334308386)) (node (lf 12396716473473078771784) (lf 9298140892434703007788) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 16175194321) (lf 1004421473286946824) (lf 16175194321) (lf 16175194321))) (node (node (lf 6107127827) (lf 3449251) (lf 7748299118475156291592) (lf 6107127827)) (node (lf 11511056563710617616424) (lf 8855274910680699322396) (lf 801734199408476202) (lf 11511056563710617616424)) (node (lf 103367511432038939215052822) (lf 1135043453861691438) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13872528070710125068344) (lf 909832138022010900) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 1368227) (lf 107213926858796) (lf 7305649320498383061004) (lf 1368227)) (node (lf 864795044787617948) (lf 819747495990444072) (lf 7969903268128231079992) (lf 864795044787617948)) (node (lf 14832853149) (lf 8265123229802647207990) (lf 14832853149) (lf 14832853149)) (node (lf 2056439) (lf 936853736994242598) (lf 2056439) (lf 2056439))))) (node (node (node (node (lf 155659) (lf 8657838145) (lf 882798991828877354) (lf 155659)) (node (lf 30239724216359) (lf 1135014320024813612) (lf 7305757406889440149516) (lf 30239724216359)) (node (lf 141300197728441) (lf 9150449844055423057960) (lf 9002902924058358759484) (lf 141300197728441)) (node (lf 106390194929471084095471648) (lf 963875879145603136) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 11342520453) (lf 3309875) (lf 1004421476776607804) (lf 11342520453)) (node (lf 4094009381) (lf 1008913531397734458) (lf 9002920916466635718676) (lf 4094009381)) (node (lf 14698537163) (lf 9150404810258172526636) (lf 8117540285406610391122) (lf 14698537163)) (node (lf 16175112361) (lf 9150593984532266614870) (lf 16175112361) (lf 16175112361))) (node (node (lf 29139004465171) (lf 3424597) (lf 1099000918584492112) (lf 29139004465171)) (node (lf 64324987412517) (lf 1135043458626453624) (lf 909817291930681380) (lf 64324987412517)) (node (lf 63227623530515) (lf 100060390408238) (lf 63227623530515) (lf 63227623530515)) (node (lf 66528306159669) (lf 1004403881369075724) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 85837127663781805736280084) (lf 774708756574732316) (lf 9002776794681489833992) (lf 85837127663781805736280084)) (node (lf 103916399648939) (lf 8265105201110486532124) (lf 1098971775352274986) (lf 103916399648939)) (node (lf 66526963769429) (lf 1135012667535654964) (lf 66526963769429) (lf 66526963769429)) (node (lf 16980599019) (lf 860280998322323492) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1089541) (lf 3285391) (lf 846774592856358962) (lf 1089541)) (node (lf 1035927981061849222) (lf 117660831105070) (lf 9002983962463372509196) (lf 1035927981061849222)) (node (lf 46734143692805) (lf 963862685006069800) (lf 7748524331441874059332) (lf 46734143692805)) (node (lf 1892581) (lf 9150666030031676768320) (lf 1892581) (lf 1892581))) (node (node (lf 13624500363) (lf 3391803) (lf 1004418178778546244) (lf 13624500363)) (node (lf 95119165653132) (lf 1080969474624847936) (lf 7674593222366639472676) (lf 95119165653132)) (node (lf 120960239354052) (lf 8855301941074556616748) (lf 120960239354052) (lf 120960239354052)) (node (lf 16040943787) (lf 860264503768612872) (lf 16040943787) (lf 16040943787))) (node (node (lf 1237127) (lf 3375457) (lf 1004423677678944344) (lf 1237127)) (node (lf 1499191) (lf 6715389547731715719196) (lf 765703203366191142) (lf 1499191)) (node (lf 51133264076883) (lf 1116998268757737518) (lf 51133264076883) (lf 51133264076883)) (node (lf 138555110105330) (lf 1004421473555382284) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 270359) (lf 1080953531236483100) (lf 7674692286165279014920) (lf 270359)) (node (lf 33539064504365) (lf 8855211866882985787432) (lf 7674737345251296985138) (lf 33539064504365)) (node (lf 104576584825607806998102042) (lf 136347495596084) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 114852675792889672658288700) (lf 945860936114782244) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 11074117765) (lf 3293461) (lf 122607492759602) (lf 11074117765)) (node (lf 101716168319113) (lf 13086818356) (lf 9002758786880050085908) (lf 101716168319113)) (node (lf 98531217821735768226848834) (lf 9298275998224501112872) (lf 972885278900027460) (lf 98531217821735768226848834)) (node (lf 1876069) (lf 1117015860944044104) (lf 1876069) (lf 1876069))) (node (node (lf 10537246853) (lf 3293509) (lf 936857586962661446) (lf 10537246853)) (node (lf 4362444841) (lf 963883583041880142) (lf 7231925407792333471780) (lf 4362444841)) (node (lf 131405532717199) (lf 9298086849239174463532) (lf 131405532717199) (lf 131405532717199)) (node (lf 7449927727) (lf 882810539452432392) (lf 7449927727) (lf 7449927727))) (node (node (lf 14564139157) (lf 3342701) (lf 6051162634893771505672) (lf 14564139157)) (node (lf 9076653868811560468630) (lf 1080949679992455196) (lf 9002902911963730853926) (lf 9076653868811560468630)) (node (lf 64327672045637) (lf 131948912214062) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577781975) (lf 1004400583371014164) (lf 16577781975) (lf 16577781975))) (node (node (lf 1564815) (lf 927848736896958504) (lf 7969930263337716285448) (lf 1564815)) (node (lf 95509714830349899919687724) (lf 837761893560385576) (lf 7674728341350577111096) (lf 95509714830349899919687724)) (node (lf 68725718605909) (lf 7896071254737473241142) (lf 68725718605909) (lf 68725718605909)) (node (lf 1056863) (lf 1004400584578973734) (lf 1056863) (lf 1056863)))) (node (node (node (lf 13355901063) (lf 3326245) (lf 1004421476508172344) (lf 13355901063)) (node (lf 837764100167843978) (lf 107214598111286) (lf 9002839851673342902292) (lf 837764100167843978)) (node (lf 48933166964745) (lf 864785690750517292) (lf 9003002008747719229510) (lf 48933166964745)) (node (lf 7986798663) (lf 9150593980134220103758) (lf 7986798663) (lf 7986798663))) (node (node (lf 13959790728) (lf 3457359) (lf 1004418179181199434) (lf 13959790728)) (node (lf 133603213631667) (lf 1008923977362178134) (lf 7674692301558441803812) (lf 133603213631667)) (node (lf 15101206735) (lf 9150666019036560490540) (lf 15101206735) (lf 15101206735)) (node (lf 7852679251) (lf 74774039224328) (lf 7852679251) (lf 7852679251))) (node (node (lf 12550643867) (lf 3219847) (lf 6272631650169745866760) (lf 12550643867)) (node (lf 12953526455) (lf 8265006121918684200988) (lf 9002839863767970807850) (lf 12953526455)) (node (lf 119311441649815) (lf 963870381587218484) (lf 119311441649815) (lf 119311441649815)) (node (lf 17249018101) (lf 945860935041040404) (lf 17249018101) (lf 17249018101))) (node (node (lf 29140078370853) (lf 878304193461829676) (lf 9002749775282748817420) (lf 29140078370853)) (node (lf 1135011022429847708) (lf 8264961092519480180776) (lf 9002947957855609290808) (lf 1135011022429847708)) (node (lf 139103322218653) (lf 8265069188806141919290) (lf 139103322218653) (lf 139103322218653)) (node (lf 2023663) (lf 972882534013272102) (lf 2023663) (lf 2023663))))) (node (node (node (node (lf 1204357) (lf 17249050817) (lf 945860936517435434) (lf 1204357)) (node (lf 56628540203047) (lf 100066497314862) (lf 9002857861673805905932) (lf 56628540203047)) (node (lf 140750441922744) (lf 963862685005971496) (lf 9002920938456868274236) (lf 140750441922744)) (node (lf 9445746397716005191888) (lf 1116998268757901376) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 2885787659) (lf 3424565) (lf 1098983325056270396) (lf 2885787659)) (node (lf 7315365933) (lf 1135014320964337722) (lf 8117513229723985657876) (lf 7315365933)) (node (lf 129207314800843) (lf 7600896322462261133356) (lf 1098993765584830546) (lf 129207314800843)) (node (lf 1117024664420122792) (lf 9298167939321234718810) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 10182981046450943836164) (lf 3424599) (lf 990907379560972370) (lf 10182981046450943836164)) (node (lf 64325524332597) (lf 6715371533333206204444) (lf 9002947946860493013028) (lf 64325524332597)) (node (lf 102157552558725185994768402) (lf 1116992771199516718) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 66528305913909) (lf 882782499154460684) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 86322065875085) (lf 107212853116956) (lf 801715507710803976) (lf 86322065875085)) (node (lf 138001394393259) (lf 9298167905236374257692) (lf 828760195219259442) (lf 138001394393259)) (node (lf 12691900407449987498056) (lf 119852807815220) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 16846315707) (lf 860288694903832612) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 4630585349) (lf 3178761) (lf 1004410480989077554) (lf 4630585349)) (node (lf 22542605918217) (lf 123158389325870) (lf 6789140490831622602772) (lf 22542605918217)) (node (lf 11953940559313576148996) (lf 1116985074618368040) (lf 9002902928456405270596) (lf 11953940559313576148996)) (node (lf 1876131) (lf 1008919572671742024) (lf 1876131) (lf 1876131))) (node (node (lf 1206988891270258698) (lf 3277117) (lf 990899682979577924) (lf 1206988891270258698)) (node (lf 3154468903) (lf 1135012670153392192) (lf 6567806592340562624548) (lf 3154468903)) (node (lf 120959836651660) (lf 94563637723180) (lf 120959836651660) (lf 120959836651660)) (node (lf 68726792478765) (lf 1004384089891045384) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 14429642899) (lf 3490145) (lf 1098997064119550015) (lf 14429642899)) (node (lf 30239992635415) (lf 7600833263271384809500) (lf 7305739406784581795878) (lf 30239992635415)) (node (lf 51132995625029) (lf 117653516124206) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023543) (lf 122604942622732) (lf 2023543) (lf 2023543))) (node (node (lf 221199) (lf 1135014318951071772) (lf 7305793433487435923464) (lf 221199)) (node (lf 68723570860077) (lf 819747494782418984) (lf 7969903264829696196658) (lf 68723570860077)) (node (lf 138003542139035) (lf 1117010363385823284) (lf 138003542139035) (lf 138003542139035)) (node (lf 139105067049149) (lf 972867685841567780) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 13221798021) (lf 3391773) (lf 1004406083345154104) (lf 13221798021)) (node (lf 828755251310133384) (lf 119859854393396) (lf 6936777493816350752788) (lf 828755251310133384)) (node (lf 127008023109831) (lf 864785690750468140) (lf 7748542346939895201862) (lf 127008023109831)) (node (lf 7852564549) (lf 963883575726997582) (lf 7852564549) (lf 7852564549))) (node (node (lf 1171595) (lf 3260743) (lf 972886383981690950) (lf 1171595)) (node (lf 1369155863667114024) (lf 1080977173353726030) (lf 801730900873592868) (lf 1369155863667114024)) (node (lf 8781650092566125297806) (lf 1080958476085788716) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194319) (lf 891787499385962504) (lf 16175194319) (lf 16175194319))) (node (node (lf 118759605059732) (lf 3178869) (lf 7231754255613330292744) (lf 118759605059732)) (node (lf 66524279136309) (lf 864776894657495068) (lf 7969939287029645459494) (lf 66524279136309)) (node (lf 102762089264516544363790356) (lf 1117010363385823278) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2039929) (lf 846758100181942292) (lf 2039929) (lf 2039929))) (node (node (lf 6509830173) (lf 1008913530189774888) (lf 972852293551194120) (lf 6509830173)) (node (lf 139101174472891) (lf 92364614303784) (lf 882806689282687032) (lf 139101174472891)) (node (lf 53332555767837) (lf 9298023804341949300790) (lf 53332555767837) (lf 53332555767837)) (node (lf 1007679) (lf 1004406082137194534) (lf 1007679) (lf 1007679)))) (node (node (node (lf 40134925950983) (lf 3260711) (lf 1098983324787834936) (lf 40134925950983)) (node (lf 1053944578863022218) (lf 981891933365026870) (lf 9002857866071852417044) (lf 1053944578863022218)) (node (lf 48933703852041) (lf 963864884029063212) (lf 7969939306820854759498) (lf 48933703852041)) (node (lf 2023655) (lf 1008923970718318676) (lf 2023655) (lf 2023655))) (node (node (lf 5570453523) (lf 3244369) (lf 1004423676739420234) (lf 5570453523)) (node (lf 1089973376620322978) (lf 1008926174237950042) (lf 9002857874867945439268) (lf 1089973376620322978)) (node (lf 15101206735) (lf 102258474123310) (lf 15101206735) (lf 15101206735)) (node (lf 7718199347) (lf 1099000913752653832) (lf 7718199347) (lf 7718199347))) (node (node (lf 12550627467) (lf 3441021) (lf 7231862342004387381256) (lf 12550627467)) (node (lf 12953526441) (lf 927827290380369948) (lf 7969876238833885413418) (lf 12953526441)) (node (lf 8191327264458147414166) (lf 864793387331960884) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905641107641) (lf 972858889748545556) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 88253503491431971867082756) (lf 107213927022636) (lf 7231889365801174908940) (lf 88253503491431971867082756)) (node (lf 516155) (lf 7600896320263237877800) (lf 972878681830260792) (lf 516155)) (node (lf 794719) (lf 8265123232001670463546) (lf 794719) (lf 794719)) (node (lf 1958079) (lf 105014501408806) (lf 1958079) (lf 1958079))))) (node (node (node (node (lf 1204359) (lf 17248952545) (lf 1004423674591936554) (lf 1204359)) (node (lf 88859811120685952419553314) (lf 105564055535662) (lf 7969885229540465754124) (lf 88859811120685952419553314)) (node (lf 614467) (lf 1134999473396187176) (lf 945859283089244220) (lf 614467)) (node (lf 1153045214564909264) (lf 9298122889031309770816) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 5033517067) (lf 3408183) (lf 1004411581708681284) (lf 5033517067)) (node (lf 59926403915789) (lf 927847087293972544) (lf 972858890620960788) (lf 59926403915789)) (node (lf 14027415693) (lf 9150422824656682041388) (lf 1098999263142969436) (lf 14027415693)) (node (lf 136355549839528) (lf 105014769737770) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 10182981059645553156100) (lf 3359067) (lf 115455969452114) (lf 10182981059645553156100)) (node (lf 33538661720085) (lf 756690504942682140) (lf 8117540260117842952228) (lf 33538661720085)) (node (lf 133605361377491) (lf 1135009369000722478) (lf 133605361377491) (lf 133605361377491)) (node (lf 112434676557187077582389300) (lf 1004411577950584844) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 121506572181645) (lf 864780749122306076) (lf 7674674271766769500168) (lf 121506572181645)) (node (lf 9224227824150620029082) (lf 6862963506918730334248) (lf 9002857882564526833714) (lf 9224227824150620029082)) (node (lf 16711950553) (lf 138546787188788) (lf 16711950553) (lf 16711950553)) (node (lf 2072701) (lf 882810541331480612) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2483200005) (lf 3326217) (lf 1004417078058942514) (lf 2483200005)) (node (lf 3825541157) (lf 136352529055790) (lf 7674584206371291693076) (lf 3825541157)) (node (lf 1630279) (lf 8855401018067335692328) (lf 7748569367438147846212) (lf 1630279)) (node (lf 1892515) (lf 131948912214088) (lf 1892515) (lf 1892515))) (node (node (lf 11610988683) (lf 3440961) (lf 107759388057668) (lf 11610988683)) (node (lf 61026049810471) (lf 117660831105096) (lf 7453250307880231714852) (lf 61026049810471)) (node (lf 61028331806791) (lf 1080958476085690412) (lf 61028331806791) (lf 61028331806791)) (node (lf 13429734148749317144620) (lf 860278797419986952) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 10134659209) (lf 3195235) (lf 122610311331932) (lf 10134659209)) (node (lf 93696104730989123407855654) (lf 8855211860285916020764) (lf 7674692302657953431590) (lf 93696104730989123407855654)) (node (lf 46734814781461) (lf 138546787188782) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986798647) (lf 860277698713649172) (lf 7986798647) (lf 7986798647))) (node (node (lf 86441664369572614215221262) (lf 107213658423336) (lf 882780301003620360) (lf 86441664369572614215221262)) (node (lf 68723839311925) (lf 927833887449923624) (lf 8117540267814424346674) (lf 68723839311925)) (node (lf 8191345281055680184474) (lf 1117015860944044084) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153060609606975708) (lf 105014367191076) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 4764803079) (lf 3359007) (lf 891817741928415288) (lf 4764803079)) (node (lf 58827831877675) (lf 136347495333923) (lf 7969795161945964691476) (lf 58827831877675)) (node (lf 1035941177349128326) (lf 963864884029014060) (lf 7969930297422576746566) (lf 1035941177349128326)) (node (lf 1876165) (lf 8043744299713359953998) (lf 1876165) (lf 1876165))) (node (node (lf 9597722761) (lf 3457353) (lf 1004423676470984774) (lf 9597722761)) (node (lf 63225878454323) (lf 119859854393428) (lf 7305739405685070168100) (lf 63225878454323)) (node (lf 53331750412361) (lf 8265105209906579554348) (lf 53331750412361) (lf 53331750412361)) (node (lf 1974385) (lf 945830694914506760) (lf 1974385) (lf 1974385))) (node (node (lf 1946378259) (lf 3252619) (lf 9002641686692668473352) (lf 1946378259)) (node (lf 35737953542185) (lf 1134992876326256668) (lf 1098969576329019430) (lf 35737953542185)) (node (lf 48934106587207) (lf 1080987063388209198) (lf 48934106587207) (lf 48934106587207)) (node (lf 13872528070710259515448) (lf 1004410478975811604) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 319523) (lf 1135014319756378152) (lf 666609717912698892) (lf 319523)) (node (lf 106115557073053) (lf 1116985074618105896) (lf 7969885253729721565240) (lf 106115557073053)) (node (lf 15101305051) (lf 8265069186607118663734) (lf 15101305051) (lf 15101305051)) (node (lf 2105591) (lf 891817740720455718) (lf 2105591) (lf 2105591)))) (node (node (node (lf 9740205152082650513412) (lf 3244331) (lf 882808887433527356) (lf 9740205152082650513412)) (node (lf 3020251149) (lf 1135014320695902262) (lf 8117450179329202356244) (lf 3020251149)) (node (lf 1663051) (lf 1116987273641361452) (lf 9002983996548232970314) (lf 1663051)) (node (lf 16040911015) (lf 1135026961187029076) (lf 16040911015) (lf 16040911015))) (node (node (lf 14161191059) (lf 3162451) (lf 1099000918181838922) (lf 14161191059)) (node (lf 33538930286643) (lf 1135026965952036954) (lf 7969876235535350530084) (lf 33538930286643)) (node (lf 1974481) (lf 5637570606) (lf 1974481) (lf 1974481)) (node (lf 16443662515) (lf 1004392886252634124) (lf 16443662515) (lf 16443662515))) (node (node (lf 1286173) (lf 3383707) (lf 9002749773083725561864) (lf 1286173)) (node (lf 1116998273120780456) (lf 1080949679992668188) (lf 9002902914162754109482) (lf 1116998273120780456)) (node (lf 1777753) (lf 105557948629044) (lf 1777753) (lf 1777753)) (node (lf 9445854497302812229816) (lf 1004423673115541524) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 88255274414894044026257412) (lf 981891932693938220) (lf 7305712370893166362636) (lf 88255274414894044026257412)) (node (lf 1564859) (lf 9150422822457658785832) (lf 7674728343549600366652) (lf 1564859)) (node (lf 1843423) (lf 1008911876090298432) (lf 1843423) (lf 1843423)) (node (lf 8658067569) (lf 1099000915765919782) (lf 8658067569) (lf 8658067569)))))) (node (node (node (node (node (lf 286725) (lf 8658034753) (lf 860290894329774122) (lf 286725)) (node (lf 1026913085091496068) (lf 1116987276527599660) (lf 828739304498331660) (lf 1026913085091496068)) (node (lf 4362543137) (lf 8043645199630836695080) (lf 7748524327043827548220) (lf 4362543137)) (node (lf 106390194929471084095537232) (lf 8265069192104676802624) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 11342520455) (lf 3162419) (lf 945860937725395004) (lf 11342520455)) (node (lf 33538124898317) (lf 107214866645050) (lf 9002902902068126203924) (lf 33538124898317)) (node (lf 12175328513094792527882) (lf 819749695819005996) (lf 8117540284307098763344) (lf 12175328513094792527882)) (node (lf 16175128745) (lf 9150566962934502342742) (lf 16175128745) (lf 16175128745))) (node (node (lf 14161436819) (lf 3342675) (lf 1004423677142073424) (lf 14161436819)) (node (lf 33538661834773) (lf 1135030264486920288) (lf 891802893421166628) (lf 33538661834773)) (node (lf 47834460741651) (lf 136347495333934) (lf 47834460741651) (lf 47834460741651)) (node (lf 16309182643) (lf 860285394758287372) (lf 16309182643) (lf 16309182643))) (node (node (lf 51131384569869) (lf 10939293742) (lf 9002758780282980319240) (lf 51131384569869)) (node (lf 94905178124558541550665770) (lf 981870486714220572) (lf 972870985248866346) (lf 94905178124558541550665770)) (node (lf 66526963769431) (lf 1008911876090232884) (lf 66526963769431) (lf 66526963769431)) (node (lf 8255266875) (lf 1099000914557960212) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 1335443) (lf 3187075) (lf 860288695843356722) (lf 1335443)) (node (lf 1035927981128999074) (lf 10939433006) (lf 9002956940865608237068) (lf 1035927981128999074)) (node (lf 1728707) (lf 8855364989270316662824) (lf 9003002003250161090620) (lf 1728707)) (node (lf 942183) (lf 8855446067257749012544) (lf 942183) (lf 942183))) (node (node (lf 11476787339) (lf 3277113) (lf 1004417079266902084) (lf 11476787339)) (node (lf 103915460010125) (lf 981891934036115520) (lf 6789149506826970382372) (lf 103915460010125)) (node (lf 14027366541) (lf 7896071249239915102252) (lf 14027366541) (lf 14027366541)) (node (lf 8255266891) (lf 115461539487826) (lf 8255266891) (lf 8255266891))) (node (node (lf 5838921751) (lf 3277149) (lf 1099000918718709842) (lf 5838921751)) (node (lf 93091568025198314593337380) (lf 9297915703657241051164) (lf 1098968476817391652) (lf 93091568025198314593337380)) (node (lf 1089988771729391762) (lf 981890277923356718) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 139104933028069) (lf 1004418175020449804) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 990895282651873428) (lf 963877533110681628) (lf 9002839845076273135624) (lf 990895282651873428)) (node (lf 35738222026797) (lf 7895981175048344272936) (lf 7969876243231931924530) (lf 35738222026797)) (node (lf 104576584825608357357961290) (lf 117653516222516) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 68727329235005) (lf 1004411579561197604) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 11074084997) (lf 3293453) (lf 990896933328093234) (lf 11074084997)) (node (lf 11342766245) (lf 105564055535668) (lf 6567788569145960087572) (lf 11342766245)) (node (lf 47833655336967) (lf 8855446054063609479208) (lf 945863681135755332) (lf 47833655336967)) (node (lf 1990819) (lf 1117010363385823304) (lf 1990819) (lf 1990819))) (node (node (lf 11611119757) (lf 3195205) (lf 909835989198389318) (lf 11611119757)) (node (lf 4362461225) (lf 136352529055816) (lf 9002776810074652622884) (lf 4362461225)) (node (lf 131405666967751) (lf 8265069181109560524844) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584211023) (lf 1004403881100640264) (lf 7584211023) (lf 7584211023))) (node (node (lf 14564139159) (lf 3244397) (lf 134153237332076) (lf 14564139159)) (node (lf 9076653869361651925158) (lf 837755296490569756) (lf 9002893904764476096550) (lf 9076653869361651925158)) (node (lf 64327403610181) (lf 117653516222510) (lf 64327403610181) (lf 64327403610181)) (node (lf 16712130743) (lf 860280997248581652) (lf 16712130743) (lf 16712130743))) (node (node (lf 1237135) (lf 878307491728326696) (lf 9002902895471056437256) (lf 1237135)) (node (lf 68723570810925) (lf 1116985074618056744) (lf 846777892263657528) (lf 68723570810925)) (node (lf 53332555817045) (lf 7084387493895012302902) (lf 53332555817045) (lf 53332555817045)) (node (lf 1153060609204125884) (lf 1099000915631702052) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 11208351879) (lf 3227941) (lf 945860937456959544) (lf 11208351879)) (node (lf 90068884532266470469812234) (lf 138551552344116) (lf 7674674278363839266836) (lf 90068884532266470469812234)) (node (lf 40136939708425) (lf 1135001672419229740) (lf 8117540278809540624454) (lf 40136939708425)) (node (lf 1892455) (lf 8265123242996786741326) (lf 1892455) (lf 1892455))) (node (node (lf 114358739894408) (lf 3342667) (lf 1098987168514957382) (lf 114358739894408)) (node (lf 92487031301390908245950482) (lf 138551552344148) (lf 7231970443788607258660) (lf 92487031301390908245950482)) (node (lf 1513262256791076936) (lf 8855446056262632734764) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 17248952529) (lf 990896930509520904) (lf 17248952529) (lf 17248952529))) (node (node (lf 6107389979) (lf 3506553) (lf 7969660047360073564168) (lf 6107389979)) (node (lf 94300641436780481776877608) (lf 9297996768450533867548) (lf 7231952432688632627242) (lf 94300641436780481776877608)) (node (lf 119311441748167) (lf 837769590141796404) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712130805) (lf 1004413777510744084) (lf 16712130805) (lf 16712130805))) (node (node (lf 1400995) (lf 819749701120606252) (lf 7674584201973245181964) (lf 1400995)) (node (lf 1135012671898730668) (lf 7600878305864728363048) (lf 9002920936257845018680) (lf 1135012671898730668)) (node (lf 139103053766813) (lf 864793388674187322) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056431) (lf 1004417077253636134) (lf 2056431) (lf 2056431))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17249050873) (lf 1004411579963850794) (lf 77978150488493595035746308)) (node (lf 30239321546759) (lf 10939170862) (lf 7674692288364302270476) (lf 30239321546759)) (node (lf 106115624304824) (lf 9298023796645367906344) (lf 7674755365147364638780) (lf 106115624304824)) (node (lf 106390194929471083827036192) (lf 981890277923520576) (lf 106390194929471083827036192) (lf 106390194929471083827036192))) (node (node (lf 11342520453) (lf 3326259) (lf 990896933999181884) (lf 11342520453)) (node (lf 3020201997) (lf 1080966176089964602) (lf 7748569341049868779540) (lf 3020201997)) (node (lf 15772278987) (lf 9297978762848117375020) (lf 972892975481421906) (lf 15772278987)) (node (lf 16711983273) (lf 9298167937122211463254) (lf 16711983273) (lf 16711983273))) (node (node (lf 29139004465157) (lf 3539285) (lf 972892981051457618) (lf 29139004465157)) (node (lf 64324987412501) (lf 6346436651858344083484) (lf 9002920925262728740900) (lf 64324987412501)) (node (lf 63228026216531) (lf 927841584031383598) (lf 63228026216531) (lf 63228026216531)) (node (lf 68727597867093) (lf 860290892316508172) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 85837127663781805736280076) (lf 878296495806578716) (lf 7231925392399170682888) (lf 85837127663781805736280076)) (node (lf 103916399648923) (lf 8265123215508996046876) (lf 6936804531906789441586) (lf 103916399648923)) (node (lf 66526426865737) (lf 113254932742196) (lf 66526426865737) (lf 66526426865737)) (node (lf 16980599003) (lf 1004396186398179364) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 872488965) (lf 3293443) (lf 1004406082942500914) (lf 872488965)) (node (lf 1384489) (lf 119857706909742) (lf 1098955282677858316) (lf 1384489)) (node (lf 55530236715013) (lf 981877083783987240) (lf 7969885260326791331908) (lf 55530236715013)) (node (lf 1925349) (lf 9298239982621621616704) (lf 1925349) (lf 1925349))) (node (node (lf 1155085) (lf 3440955) (lf 972885284470063172) (lf 1155085)) (node (lf 103365704237196) (lf 1080971125838446656) (lf 7969741127546529169444) (lf 103365704237196)) (node (lf 990906280788394124) (lf 9150449846254446313516) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 16846250187) (lf 630578720997998600) (lf 16846250187) (lf 16846250187))) (node (node (lf 1499287) (lf 3408225) (lf 118760074477656) (lf 1499287)) (node (lf 31339772796967) (lf 6862963500321660567580) (lf 6936777503711955402790) (lf 31339772796967)) (node (lf 48933972369477) (lf 1135012667535654958) (lf 48933972369477) (lf 48933972369477)) (node (lf 136355885498596) (lf 990896930777956364) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 270351) (lf 1080971123422527516) (lf 7969840191345168711688) (lf 270351)) (node (lf 33539064504349) (lf 9150359772062875484200) (lf 7969885250431186681906) (lf 33539064504349)) (node (lf 121510733439179) (lf 138546787287092) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672121417788) (lf 945846088077295652) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 13221601413) (lf 3326229) (lf 1098983324385181746) (lf 13221601413)) (node (lf 12416524453) (lf 113262784528436) (lf 765693307761541140) (lf 12416524453)) (node (lf 98530627489893313900199942) (lf 94561490026540) (lf 9002983993249698086980) (lf 98530627489893313900199942)) (node (lf 7852630117) (lf 1135030259721961544) (lf 7852630117) (lf 7852630117))) (node (node (lf 11611119757) (lf 3342661) (lf 1004417079401119814) (lf 11611119757)) (node (lf 7583670313) (lf 981897981551394894) (lf 7305712384087305895972) (lf 7583670313)) (node (lf 131405532684431) (lf 963864884029325356) (lf 131405532684431) (lf 131405532684431)) (node (lf 7449731119) (lf 882780300131205128) (lf 7449731119) (lf 7449731119))) (node (node (lf 14564139145) (lf 3285391) (lf 6567671468958578475016) (lf 14564139145)) (node (lf 1515577) (lf 1116978477548290076) (lf 7969930279830390702118) (lf 1515577)) (node (lf 51132995510293) (lf 136347495596078) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577781943) (lf 860288693830090772) (lf 16577781943) (lf 16577781943))) (node (node (lf 1826959) (lf 107213658685480) (lf 7969939270536971042824) (lf 1826959)) (node (lf 95509714816837451367415836) (lf 864783491727261736) (lf 7748515317645549535288) (lf 95509714816837451367415836)) (node (lf 51133398294557) (lf 8043645207327418089526) (lf 51133398294557) (lf 51133398294557)) (node (lf 1007735) (lf 860288695038050342) (lf 1007735) (lf 1007735)))) (node (node (node (lf 13356032135) (lf 3162407) (lf 1004423675531460664) (lf 13356032135)) (node (lf 1053944578930204834) (lf 927848737836482614) (lf 7674692292762348781588) (lf 1053944578930204834)) (node (lf 48933703852101) (lf 94562832252972) (lf 1098987168515063878) (lf 48933703852101)) (node (lf 7986798631) (lf 9298167932724164952142) (lf 7986798631) (lf 7986798631))) (node (node (lf 1204243) (lf 3490127) (lf 972888583004946506) (lf 1204243)) (node (lf 133602945163411) (lf 1080981571400237142) (lf 7969840206738331500580) (lf 133602945163411)) (node (lf 16174948559) (lf 9298239971626505338924) (lf 16174948559) (lf 16174948559)) (node (lf 7852679219) (lf 122604674187272) (lf 7852679219) (lf 7852679219))) (node (node (lf 14698127515) (lf 3375485) (lf 6567779555349635563528) (lf 14698127515)) (node (lf 12416639145) (lf 8855301932278463594524) (lf 7674692304856976687146) (lf 12416639145)) (node (lf 135804116164807) (lf 1080963973643681844) (lf 135804116164807) (lf 135804116164807)) (node (lf 141303956283609) (lf 945837291984273428) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 29139809902597) (lf 864785697394393132) (lf 7305658327697637818380) (lf 29139809902597)) (node (lf 1135012671898615964) (lf 9150404808059149271080) (lf 7969939296925250109496) (lf 1135012671898615964)) (node (lf 16980353181) (lf 1008908577555513402) (lf 16980353181) (lf 16980353181)) (node (lf 2023647) (lf 1004421475300212774) (lf 2023647) (lf 2023647))))) (node (node (node (node (lf 1335429) (lf 17249018097) (lf 1004418177033715754) (lf 1335429)) (node (lf 56628003266567) (lf 107214597963822) (lf 7969876222341210996748) (lf 56628003266567)) (node (lf 1597507) (lf 1008898681950765096) (lf 7969930291925018607676) (lf 1597507)) (node (lf 1013431976714764496) (lf 1135012667535818816) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 5033271307) (lf 3506485) (lf 1099000917242314812) (lf 5033271307)) (node (lf 7315234829) (lf 105564055601216) (lf 945837292856688660) (lf 7315234829)) (node (lf 8634058124478159274122) (lf 837764094328520748) (lf 990910672525819992) (lf 8634058124478159274122)) (node (lf 131956832239784) (lf 9298240000213807661152) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 10182981059645553156114) (lf 3473751) (lf 990907373118521426) (lf 10182981059645553156114)) (node (lf 31339638464533) (lf 6862945485923151052828) (lf 7969939285930133831716) (lf 31339638464533)) (node (lf 102158438002440724053245970) (lf 102259413696558) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727329169461) (lf 1004410478438940684) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 121506572230805) (lf 878301993364799516) (lf 9002812823478508863496) (lf 121506572230805)) (node (lf 138001394393243) (lf 774711497971826728) (lf 9002839868166017318962) (lf 138001394393243)) (node (lf 136904298930391) (lf 123151745351732) (lf 136904298930391) (lf 136904298930391)) (node (lf 16846250203) (lf 1004403882979688484) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 1409392645) (lf 3211529) (lf 1004411580500721714) (lf 1409392645)) (node (lf 3825541159) (lf 131952334995502) (lf 6936714443421567451156) (lf 3825541159)) (node (lf 97926681115941660810297348) (lf 1134999473396285480) (lf 7969903274725300846660) (lf 97926681115941660810297348)) (node (lf 1925351) (lf 117653516222536) (lf 1925351) (lf 1925351))) (node (node (lf 9887652997285959254020) (lf 3350935) (lf 990899676537126980) (lf 9887652997285959254020)) (node (lf 7449468971) (lf 1135014321366990912) (lf 6936741473815424745508) (lf 7449468971)) (node (lf 120960239304844) (lf 963864884029227052) (lf 120960239304844) (lf 120960239304844)) (node (lf 68727060930605) (lf 860277697908342792) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 12282159239) (lf 3514795) (lf 1098997069152944216) (lf 12282159239)) (node (lf 65424633258023) (lf 774704903452196892) (lf 7674674288259443916838) (lf 65424633258023)) (node (lf 64327672045651) (lf 123151745351726) (lf 64327672045651) (lf 64327672045651)) (node (lf 8121147479) (lf 1098983321835044876) (lf 8121147479) (lf 8121147479))) (node (node (lf 778267) (lf 774711505823563816) (lf 7674728314962298044424) (lf 778267)) (node (lf 68723570860061) (lf 837761893560336424) (lf 7969930286427460468786) (lf 68723570860061)) (node (lf 138003407855819) (lf 1135024762163740724) (lf 138003407855819) (lf 138003407855819)) (node (lf 141304224719069) (lf 1004421475165995044) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 7231862348606289805445) (lf 3440925) (lf 882810542673657912) (lf 7231862348606289805445)) (node (lf 1400875) (lf 123156241842228) (lf 7231925398996240449556) (lf 1400875)) (node (lf 118211393151111) (lf 94562832203820) (lf 7969903275824812474438) (lf 118211393151111)) (node (lf 7852564517) (lf 981897974504915022) (lf 7852564517) (lf 7852564517))) (node (node (lf 1171591) (lf 3293511) (lf 972886377539240006) (lf 1171591)) (node (lf 1466419) (lf 1117005970372755534) (lf 9002812838871671652388) (lf 1466419)) (node (lf 8781650092566125265038) (lf 1116987273641623596) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040943823) (lf 1004411577682149384) (lf 16040943823) (lf 16040943823))) (node (node (lf 118759605059720) (lf 3277173) (lf 7748263089678137262088) (lf 118759605059720)) (node (lf 35737953558569) (lf 85766739230748) (lf 9002956955159259398182) (lf 35737953558569)) (node (lf 102762974726248130400632852) (lf 1135024762163740718) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 66528440393785) (lf 1004406080929234964) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 6510092321) (lf 1080956280485314600) (lf 9002983960264349253640) (lf 6510092321)) (node (lf 103916399599773) (lf 963862685005807656) (lf 9002893914660080746552) (lf 103916399599773)) (node (lf 68725987057693) (lf 963870381587365942) (lf 68725987057693) (lf 68725987057693)) (node (lf 974943) (lf 882810541465698342) (lf 974943) (lf 974943)))) (node (node (node (lf 40134925950981) (lf 3309863) (lf 1098979471933562936) (lf 40134925950981)) (node (lf 1417261) (lf 1008913531129298998) (lf 7305793440084505690132) (lf 1417261)) (node (lf 12101460469257547055112) (lf 981879282806980652) (lf 8117513259410799607882) (lf 12101460469257547055112)) (node (lf 1892551) (lf 1117010363385823316) (lf 1892551) (lf 1892551))) (node (node (lf 10134659219) (lf 3260753) (lf 122609103372362) (lf 10134659219)) (node (lf 1089971177395601554) (lf 1008926176385433690) (lf 7305793448880598712356) (lf 1089971177395601554)) (node (lf 16174948559) (lf 105557411659822) (lf 16174948559) (lf 16174948559)) (node (lf 16577896691) (lf 860268902083624972) (lf 16577896691) (lf 16577896691))) (node (node (lf 14698111115) (lf 3506557) (lf 7305649318299359805448) (lf 14698111115)) (node (lf 136902151184553) (lf 85767544700956) (lf 882798992701292586) (lf 136902151184553)) (node (lf 9076798002144061571222) (lf 102260219002932) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17249018073) (lf 1004421474092253204) (lf 17249018073) (lf 17249018073))) (node (node (lf 88255274414894044227608610) (lf 94568939421740) (lf 7674611223571009454092) (lf 88255274414894044227608610)) (node (lf 516151) (lf 7896044225443127574568) (lf 9002983986652628320312) (lf 516151)) (node (lf 778331) (lf 927847081589669952) (lf 778331) (lf 778331)) (node (lf 9445859000902036996286) (lf 122606687453222) (lf 9445859000902036996286) (lf 9445859000902036996286))))) (node (node (node (node (lf 1597575) (lf 17248952513) (lf 105014769844266) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 107215269134382) (lf 891789699281633292) (lf 88859811084653856798556166)) (node (lf 680003) (lf 927833887852838952) (lf 9002956967253887303740) (lf 680003)) (node (lf 843877) (lf 8265123235300205346880) (lf 843877) (lf 843877))) (node (node (lf 9597722763) (lf 3424567) (lf 909834889686761540) (lf 9597722763)) (node (lf 59927477723149) (lf 927848738507571264) (lf 9002983966861419020308) (lf 59927477723149)) (node (lf 14832722117) (lf 9297996777246626889772) (lf 14832722117) (lf 14832722117)) (node (lf 1925227) (lf 105015306608690) (lf 1925227) (lf 1925227))) (node (node (lf 10537312403) (lf 3391835) (lf 122609640243282) (lf 10537312403)) (node (lf 64325524299813) (lf 7895963154052764991516) (lf 972867686713983012) (lf 64325524299813)) (node (lf 120410953375891) (lf 105557948629038) (lf 120410953375891) (lf 120410953375891)) (node (lf 112434528969722038816768052) (lf 909832137485139980) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 121508719730837) (lf 878307490923020316) (lf 7748461248061741924360) (lf 121508719730837)) (node (lf 9224227824150619963546) (lf 7084324435803647606824) (lf 7305793456577180106802) (lf 9224227824150619963546)) (node (lf 136354476007638) (lf 963883575726948404) (lf 136354476007638) (lf 136354476007638)) (node (lf 68727732084845) (lf 882795693293994020) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 4630683653) (lf 3178765) (lf 945860937054306354) (lf 4630683653)) (node (lf 2751766537) (lf 138549404860462) (lf 7748371182666264117268) (lf 2751766537)) (node (lf 47834058006599) (lf 9150548923247225389096) (lf 7969930296323065118788) (lf 47834058006599)) (node (lf 1990891) (lf 136347495596104) (lf 1990891) (lf 1990891))) (node (node (lf 1155211) (lf 3506497) (lf 122608700719172) (lf 1155211)) (node (lf 91277957943849737030778894) (lf 119859854393416) (lf 7674611236765148987428) (lf 91277957943849737030778894)) (node (lf 61028197556295) (lf 1116987273641525292) (lf 61028197556295) (lf 61028197556295)) (node (lf 13429788193594314407980) (lf 1004393985495842824) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 12416376981) (lf 3309923) (lf 1098999263142838335) (lf 12416376981)) (node (lf 93696104730989123407855638) (lf 9150359765465805717532) (lf 846767996659007526) (lf 93696104730989123407855638)) (node (lf 64327135158293) (lf 1008919572671741998) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986667575) (lf 738671709124853780) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269911) (lf 819747494782369827) (lf 9002893888271801679880) (lf 1269911)) (node (lf 35738221912093) (lf 92364614254632) (lf 9002983983354093436978) (lf 35738221912093)) (node (lf 9224371956933029675162) (lf 1135030259721961524) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153060609606975676) (lf 90167202013220) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 2617434119) (lf 3490079) (lf 1004411580903374904) (lf 2617434119)) (node (lf 32438747488267) (lf 136350381572148) (lf 801722104780570644) (lf 32438747488267)) (node (lf 1035945575395639430) (lf 981879282806931500) (lf 9002947965552190685254) (lf 1035945575395639430)) (node (lf 1876133) (lf 8265105228598277226574) (lf 1876133) (lf 1876133))) (node (node (lf 14026924173) (lf 3162443) (lf 108864469827654) (lf 14026924173)) (node (lf 32439284424723) (lf 123156241842260) (lf 7674674287159932289060) (lf 32439284424723)) (node (lf 62127843434569) (lf 8855401020266358947884) (lf 62127843434569) (lf 62127843434569)) (node (lf 8657969261) (lf 1004418174752014344) (lf 8657969261) (lf 8657969261))) (node (node (lf 1946378251) (lf 3375481) (lf 6051198663690790535176) (lf 1946378251)) (node (lf 66524816023605) (lf 9297978754052024352796) (lf 6789203553321033809962) (lf 66524816023605)) (node (lf 65426915254343) (lf 1117015860944044078) (lf 65426915254343) (lf 65426915254343)) (node (lf 113643749955258445950812216) (lf 891817739512496148) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 352291) (lf 94568939110444) (lf 6272631652368769122316) (lf 352291)) (node (lf 139101174472877) (lf 1134999473396023336) (lf 8117459206319666413624) (lf 139101174472877)) (node (lf 139103322218715) (lf 1008906378532257846) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105583) (lf 1004411579695415334) (lf 2105583) (lf 2105583)))) (node (node (node (lf 9740205152082650513412) (lf 3309867) (lf 1004410481660166204) (lf 9740205152082650513412)) (node (lf 7315234859) (lf 864793393975787578) (lf 882786898073387028) (lf 7315234859)) (node (lf 58829979639883) (lf 1135001672419278892) (lf 9003002010946742485066) (lf 58829979639883)) (node (lf 16577781959) (lf 1117015860944044116) (lf 16577781959) (lf 16577781959))) (node (node (lf 12013723795) (lf 3195219) (lf 1004418179583852624) (lf 12013723795)) (node (lf 31339638579237) (lf 1080987066810892384) (lf 882795694166409252) (lf 31339638579237)) (node (lf 16175079633) (lf 117653515960366) (lf 16175079633) (lf 16175079633)) (node (lf 16577880275) (lf 860278797688422412) (lf 16577880275) (lf 16577880275))) (node (node (lf 33537319477269) (lf 3408255) (lf 6789149491433807593480) (lf 33537319477269)) (node (lf 1531963) (lf 1134992876326420508) (lf 936842188229836842) (lf 1531963)) (node (lf 53332287348821) (lf 927847081589604404) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056315) (lf 105013293449236) (lf 2056315) (lf 2056315))) (node (node (lf 125905692598437) (lf 1008900885470511148) (lf 6936804511016068513804) (lf 125905692598437)) (node (lf 1564855) (lf 864783492264230952) (lf 7969876248729490063420) (lf 1564855)) (node (lf 1827035) (lf 1080969471201968192) (lf 1827035) (lf 1827035)) (node (lf 8658067553) (lf 860285396771553322) (lf 8658067553) (lf 8658067553)))))))
set_option maxRecDepth 524288 in
private def p37094 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c4ae55249a4924d5aafed57f12b157ee037868308c110de20c8436abf300643198204abef18ec00f8228abeb0ffc3a3812f06914d0e2fa880d0c15492e92585310a96151c93c524ba49614fc29d927aa4974a4c2a994428a4f109c2935249a492492c2a99342a49314fc29d9248abe714fca2255f182ee03540e855ed900a17e4af28503123a247c4be8973125a244caf69574abdf05842fc95e50a06247448f897d12e6214c489818d2bdb06b42b155eb900a16342ea95d32bd30754af3c939031a216e461885aabcb059c3c485030b51578e3c8839a8c1f17d4307443b8b1a160c61d4049809210eaaf0c6010bfa167aaefc6790d31577636986d10c95576e1ff812f068957660ea85d52baf17d440295750eb65756498896392ca258aae9c5f503aa17543054c07980630142818c06aba34a04a2785332891573e95094510a7a524aae6c7dd0fca1ef2ae5c419007e0464abc84368a4f1c1c29355c990221efa9abd24d26ae14f49a355c79f0e449c29e90c4ab8b49d4a0f853d2805149e0838526aa672044a99867d0c95570e31d801f04550e761fe839cab8306fc0a84881916e2202adfc1cb02a156f607e8528ab7756ec29a852d25f956ee98b854125f556e6031822aab6f17fc30085228cfb1a0433e87f685cf078417355b58a6614f48dd55b3884e03f429355b18f220e72a99c8112a6556be2138526907724ac41d55ad825e0d2aad5c4230cee1172ad4d435287612eca2055a783ca19e411355a587b617bcad0439f87fa0e7aad1c3fd0f220e7aad0c16d0351567e35980ad04e556763fd87110f59566e06380e8881f0fec207420983c6198c1045599ab26565a8fcd1f923e609fc90951f9852a09ec8fc54b9852652e2219c4190865565e0ef809504cd21e61458878ab2b208420a5593a9c220fa3fec7fd0f5956460988576ab1f00ecac3558d837e054aac5c1df013a099aac4c1e3054e55f2ac3c651087121e632886a30832077c04a803b04ce21e421c48cd92562332ac2c1bf02ad560e3328055040d5606079803d064614fca7d94f5a9ea0462abfc92b109908060268200aafb0134104557b8f761cb2abcc8cf109f22dc427557782220632abac58d0c1555ce1fd8821082155c61f0956f902a104aab6c801081555ae20c86510869549632780332a49537e32794deaad35384431480faa86203c3fb556790421872ab2c76b0ef21fdaab1c09d04c9221e4b58886aac3078c0288206aabf0364073555daaba195c3299452aabb4bfc3279300aab7041c295433f87ee0cfaaacc035086a01ecaabc837118d555632f8204aaa700d421a54c78686531aaa8c02b02660bbc1a4554f8cbe0a8caa6c04d0409552e30094cd005605a40e8488392fa220aaa4c5f50c1a062caa3c92f2a8b25cc42a55438f1a1e2c32555418d561b6a102c1e3040908a60f28228a98f0794a63553f87f61052a9ec78f0bce1f0aa9dc1630b5554e645f8935926e24d2a9bc78902ce0e22a9ac3fd0f3254ce36887f6aa6317fc1fe879b0fed54be383810705ed54b637b864b0e861cbaa89c62b2a261b02a95c67100c2114aa94c0a90c7a18ec31b827502e200aaa93c865106f25b441b552583b6548e18f829b03f954860cd8122aa3f017403f551d928e219aa8dc78f0f7954663d186c0aa2f209c46255158d7a18aca89c94312d624eaa88c7a30aa21c82a87c1db00720a740fe550d81c64faaa85c4352a131b04a83c8c9128f25744a35505863e54063d2872090f3540443c55038ea204ec1a4550192d6231209ec13d03a153fe32a803f0aa610e2a7ec53f01e6046aa7dc657064607f2a7cc1d5037a182c42e897d125953de08d94f590d2212e4a7884a91bf237c4b5883ea9e71d9c3b687f6a9e313bca77c6d50dd153b63c785bea9d7197c101514da29a0a44147915aa29b453414b917a8c3b17f430e54e98d261b0e3b487770fed1afe36186210d7d539e35086c081ef03e407b81d08f8f09fc00347c58f8a1f6c3e354b583d252d226ac60309a9235e49588d6a9b3536443c48d192d6237a413c82711a1539609781d0a9c7129c98954e192d621e2003c00700061a8c13254df8f4a1b02481c13103a120b64168902911720b444554dd8cca5342438c87112da2222a6dc6c111be53664b58942a9af25b443848e58cb61974980483190622392a6ac87112da21ea437c96b10dd534e210843a90fb257443e54d183c60822a67c0fd0245533609a8139005504ce09b81330055532e096812b0055104e1fd8412a9931e3c0b785bea98f01bc11554c587a6104aa61c8ab12fa25ba399c0fb05ed021e043808d00551cb639986310e595306a60835f06a20d745f754c1a982374c1a98c0ca9830d541b08be2a97f0a44147827923f152f698f829723d152ee993829723d952e614b827d26e152dea5b852d0a824f3aa5bd3d10a6a4fbaa5ac0fb0dfa0bdaa59c12f02ad52c60b6816b295552b60f2801f0c7608b20fcc1db03f152a60f2863905da08b29cbd397295252b497a82ff27394e5e9cb831505fa0c4496b54af8fc61f6c0b6839ca95b0c0c18c92caa9534e5ca5454ab81f600ac32282f8a72f4e5c184831f25914e5e9728305272d52a696c938f061a4f22a53c06700d60742a52d4a50b1a160c74254a59d2615fc74354a38096048aa50c4190a9210caa4fc1d70815) (ReplayFast.packedGroup 6 0x18348c191810d9e24b423288e9098505765ad84771b7a37146cd8bdd02ba0cec955d57518f91cee33c95b8867707543ff80770c1a057e27184dd1b8253bc6d2415d83aa37143ff8bdd09b6183403b8c7d059e13f46e04077925e551449688ab07460f446bc81610f060e2c0c78257015e0ab203ac1d500e608e403a807702ba182c23a860c82bb0fdc5308a5d126224bc44f95452c0e054c085818d036605840ae815f06760d04417873b111a0ba223bc4771b6a13ec30e814f01d936d6153820088ef0db46b88d9b255613ec30e857d029e05342cc8db5024e1cfc8af872d1b5a45f4ac0855322ea158c48b88dd08ee197421f869d29e23692955cd9b17ba01cc11c84fb0c3a03ac2cc80d901ae36d46d2845b044a10fc955561b905a232ab0cc3d105f1585e3c085a8ac2b24c448a8562ac27255c4a0560992ae24baacac3fb2b29580606481a4abe317ac30d48819102217aaf7c0512bdb197c10355e5927624b2aecc82f10b9575e0de893eaba31b5426b55ad8caa5802ac3c781126d56068af853f22f955d61608d06aadb22ac1c45563820e1c1c17c55598022007409155538f5a193c3d7555183aa5822a99c1e52a6555262e795eeaa770ffcaa854f98bea53e2a85c4192a15546639b95ecaa231634aeb550587fe56b2a7dc1d52a9152c620c9558a9571634aec54a1a4965742a4fc8052ae9261632795109307195ca8249818c9e54624bfc1e9296125f60f494aa92f717fcaf849738bee57924b8c3f32ad925b60ed958092d71064ac349658832554a4aec6a92ac5254e40f86e8926f17dca9d4415903a1052495c03d29f50b8e0f082e283eb076c0fa426383be098a133c1df04cd09960ef826489171074245460d8bea1832226c41b0899114e20d845286830fdc1a0422183ba088210ec1dd0439087e0ee821e8437077410d4487883a121a19ec3f706790cee1fb833a870f0fd41c342bf87f20afa0fdc1db03f507de0ed81f683fb076c0fe42e983c20ba2172c1e105c924961f9949e88170fcc2054435883210d2461c03f294110c620c84308873106421c4517883e145a227c41b089d114620d84508a27107c289451b883e146a28ac41f0a2916ae2fb85aa898317ec26045a78bee169a428c8c310a1230646188c09167230c45948a39186228a44cc8c3113106f649b81bc90b324dc42c48ef926e23ba45bc9371249003e45b800e90db22dc4364849916e212241ec8b71079223e45b888e905f24ac4174929925624a247cc92b11f1211e4958846920b24ac482495192a62542476c95311d923764a988dc921b2594486489592ca225248ac9651229236e4b288da92af25cc4b8491f92e6247a485c973121522b64b988ac912725cc449493b92fa24ea419c97d106524764be891c922325f448848e992fa23a2455c97d1155226e4be889a929f253c4ab4927929e249a48dc94f123522d64a788b4914f253c45348f592ba23d2470c95d11c1210e4ae8842825325b409448f392da23ca442c96d110921864b58860904b25ac41248fd92d623f23ecc9850fb125064bf87d8927f260c3ec493d93021f6249dc97b0fb118ae49e862a90c324ec315485f928218aa42ec93f0c5506f642f81bc90a321840de483390ba06f2094c8510251003e419800e905f20bc007482b9056003a414c829001d2096412800e90ab07542fa860d125e25cc42a8161031a25c43c187ad125a25f4455830f0711548e0ed864f2a450e161fa838487130fd41c4438b87ea0e2a2d6c5f70b5916a62fb85a88ac717e42b145658bf21592261c5fb0985121620e8484891310742444483883a120a28cc41f0a31182e2fa860a8c0f17d430346098bea18229a1c1d72685578e1fe95e28093108402454ed8bfe53b2adcc1e52b7156463009590ab630ff4ad855a581925692adec4272b79531e34194c6aafb078cabe420183c60802ac5c6a92b15556e383955aa9ff1064a7f550f8ca6543aa9bc3f52a6d53ae0f194eaaa57106ca9556118cba534aa64c5e72991239632f88e4840f078c103420383c6080a26cc60309b109b60f3826c84e3079c138426f83ce09ba2ddc5ff0b75125e21284968e6707a439944d38c06134a268c60309a1135e30184d6868f0ffc1a3434b87fe0d2a1a6c3ff0699148e213852287430ff41d0439b87fa0e6a1ccc3fd073108ae0f2822a844f0794113422d83ca08b2139c1e704e50bce0f482f285ef07a417b452b884e14aa292c4270a4908960f2822488bf108c22f457b8c0215ea2bcc6010af115de3008576868b0ffc1a2434987fe0d22a62c3fd29890bee0f482fa85eb07a417a42f983d20be213ac1e704e91186211846088bb108c22e44598846116222dc42308b514a621385288ae718042b945758c0215d2208c3fb082118662fe86188b8717fc2e145bf8bfe16fa2dec5ff0b7917062ff85c08c2f17f430b46158bfa185230dc5fd0c3557ee21195faab870dccafa55b7884e56daacfc1e72b3d192632495c2ac1f198cab0558383c6560aa97c1e92a5d540e1ff9502ac1b196c395560b81d6019c11456098bea182c497897310aa0fd40b094f9031e034405780e4ac0f049409781311ae236d439f8340aaf355e421b484d9256213408c4919926e246244fc965113d58160b681a2ac07089411380110c5a081ab00c71f086e57fe4668958a6af)) (q (ReplayFast.packedGroup 6 0x5b41cf56c3903e53c2b5bc7db0dd158de26d96372d865adab62c0c901d95b0e26d9626abff195421a95ff0e355a6e093969aad7f5aac9cb56bb84e2029c05180e8ab470f6cad156b7ad7e5adcb5d957105865b067148e0109ba382ab5fcd5f2d7b34ec26e8d42ad7733a465f84dd19955ade1f196b6ad7305b4ad8568d8dfa1cba34ec1610f12172c1c5968d031d1a6e34d862d0d395ade2f795a1019e06a415782b30f8a05ac331872f0c7e09d2450c1270e7e06f4450833ead635ac40b982f2ad6354bcb5882f4ad6b1ac413956b38f021ebab58c7050b7d5abe4768932ab43033c1eb95a0ad5b0b64a9b56a1824e5a82b55c0fb05e55aa609d8578ad4f04c42bc56a58c165a8eb0487acad4317e41fa873f05b20cfcb4fc8a30fb15a7621384250b795a6e39f833ead271234b4956998e2e04449504d079a0e23aab4bc17303a15a56410861aad271f6c3ef85c12d23070426a568f82ba063ab46c8591161366e6cd818e90ab175c42a568b82c616a2b44c1c10b8136b66d683a0ad0f162c65f56858d0601bc22f4dc18166362e42488ce97bb20bc43f407580ea2f746e096611b155a0e064955ead035824305567f838203aab17c78f2c5d552e14091e6a6a303540744d8b9b16552c9a84d7184e209b43598d70acfb197cabe554baa9601d406580ed2cdf59bc52f82b2acf724544985679923e24bab3bc36d2ae559d60c7967390b222fab38cdc5086d59be12882b2ac6f204cb1b566d8cbe093cab0563f811600ac0b4811f0345552e27e963e91170304aa5482b911620aa0afc16102bd59ae0b4816b005559a6098857d0af158fe6e08bdd97ba58fa0afc3b702bd2f7603a840f06ea2f72b33c0850055568e0b695a2accb21244a656638d9e1302380c7010fed598640f841284130144104565f80a25342b2ec8bf126a183ab2dc1610752063a366c3b70d995966a9785c2acaf175c3ff860c882b05840afc783071501d620a815f00ea03244bc56558cc2534a20ac4fd0829240e3008902abe32074af8565392ae22eab28c8b70b51593e46e8932ac53048408f802a9b7b2044a784d7984b20e2a683c9150ac931f60b7962e882b3704b1f815f07ba31f41628d0682bf10540af8dbd14c3204c2f4918082bf10545308d791b8220440af4d79ac5229865308d791b164d4663e82c31a0d35e620a964f1b822044530807507aa54fc6bc881118fa13f49a886e9049e1b44683826f04b20a4495f564f80ea298463e82d11b16216c5308c7d082a20541688d8aac9b1964020843103f6371643688ce94c329846e2564b81223694b24c1c702a158ee408963aac8f13e430d562182660d2a6e2c41507be58fc6e04b5b81a6130a3fec0af1b4910566e28b5b00ea10546de87fd18fa0fbcb108dc12c8b207c42d56438f36170ab10d6290746175c35b87ff03aa1834497893312ae25443d787d10dc51ff63fe8dc114c313f45305553818602f40154a6194c201d239ec585087e1cfc09385648d9b1e0c0b083f50bae1ffc0ea85f5125a24bc455954512ae0e2c1c4818d031e1ebc3d69553012a1a8c37780f10d7a250ca70888710c20994173873d0d9a24ea3fecb5b1b8a10546de87fd2c7d369604880e48ffb09dc03a83d11af21ff4530c0cb12f3024407647fd8f0605841fa85d70ffe07542fa83a309b61834496892f115655144ab838b071206340c787af0ffa554c04a86a30dde00dc078897894bb04bc1a4497994c2297427880b31b4a20fc363888710c224ec39e82e6882b01d4b108dc1082a01d427c881d230217744bc5621ac4258fe6c582cb1a0d588603a882110b54d4637486d10492094c683935101d60ad406a827126fd0bc63ca82f09b6b035c07542f182e20bc41d04dadaa5e16fa6cdc91d10a535c60bc85c0882b0fbc1fd8375082925e6a7880cb0dd203b407486d10d1a035402484970961216e1ba953e82bb216c4bc407582ba01d20afc15f1b3516ae0b385aa867309d4156407580ea0ce203bc1c702a501d66da963f1ae236f46e287ff16b607542eb860d2c42207c03a81eb00ee36b2b20c063045158feb10881f1ae236f4a788da509ba366ab1ec6c50dd158ee27c96229ae335c419c56398cf208a26b8cd7109f25882b1bc5ed0c35588e2f4861a9ae3588440e807503d658846b88c7d07a2588c065895301aa0ab43688274ac6b05bc2e056338382039ab18c7810b5558be24685c0ac5b0a74a87962baa3a1b02b14c4e31b3558866e08bddac422f72b03d6070981589e06c80c901d158960a7953eac47032c07456218592341ab0fc0d901d158760238206ac0f11f425a5603aa8e063a03ac15d00e94aaea9c860c82bb2f7495583df02ba362aac0c161031d1c8eaff8722aaeb032c25b55518d8e10fc261518189f6186a03ac33900ea36d61ee8dad98fa35c6aba8bdc88ef053c0d080ec80eb01d419c433b82c61e0428185a880eb54fc03a83398672362a0afc4db02bd0ce65ee815d858e341a03acb5b1b8a01d42ec8dac80eb2d6c23b8dbd02ba36d40ea8dc50ffe17d41b68d7107ee366c5ee83a300ea15f40a7860b01ca24b468380d911560b046d28c7d0d9e0f446bc81610f0655441c48339127501d66da81d50ffe0db46b8834f17ba0e8c03a833b14bf011caf6433bab0635c45ee8a5f01ca03b4683960301a2036426d820d1b4a) (q (ReplayFast.packedGroup 6 0x3bfc1518fc907021a8cac582671fc20034049833301123e2433183ff07fa5aac7e587310dd62d7a199c7eb0fc6128c3e141879fa602247c480510cc6534413b83ff07fa5aac7e581871fe25c847e483330bde0ffc1fe96ab1f960cc4117872d0eaa0dec7e782fd08060daa199c0891f12014433194d107fa048c0108275066618fcb92c79d0e615c861c086a32b2d0cce13b80891f12198c19883fd04ea1a7c31f86c10e5e19441bd833296bf02247c4866306620ff4396873106f618fc7e7827505fa3f241c082e8830f02bc3f583fd0fc6070c1ff85c5030e1ea40d487c316be2d9c16c8b5cae3b21244a680891f12014433194d104ee0ff41fd82a11fea3f24351971d07d21e74b9086c0ae3b02247c480510cc653441f1872d2c2a5c72b90c65129a63f5ab8ec0891f120cc40e4970b84a25bfe3b88156ac2b02247c4824f06613fb642188669e873f84359827481135c2cb7f8fcb01120bfc7e7830b1e860cc411781491d7a00cc7f6886b2c2a07e2b85d6ff1f9602241828fd306163d0c1fe83fb04ee0f940cd970a9fdb5bfc7e5808906163d0c17f8fcf02923af4019814d1fda2334b908fd70cb25c72b90d6ff1f9602241858f43061a3fe47eec0532ca90226198822f0112094c75e80331fba3f5c32e972110d620ec42394d3009e3bfc14780b3001201e2b91c0532c215c86044833104a63af4019822f2c2a07eab8fc1c902a53f76044833104a63af4019822f0cb207ec435957f119a3f747f6971d88e610d27eec77b029a3f747a1571b833a528ab8ac1a303025c165aa8b5307562d727f4c0a304d90226044833386663f5a446c03d11190cce32e81c906650226198822f0392196402081fb10d655fc0448f4302aa5c5408c85531ff21dc40448f4300820cc4117865903f621acabf8fddae2a04642a98ff90a7a3fa437d808f8cb61cba044c331045e010432c81fb10d2229c43588cd03d602240a5825481133f3c3f187f11fda02247fc877d0eb201d2044c3310392055c044808f1fda5c1432d872f0c721bec7ee8fe90a5e10dab87c6f501ea145ab82c3310392055c044808f1f9e08bc3aa836b0d22196c3448fdd1fcb33e41658d989fbb3fb40e487eb03861fc423784651fca3f7422f845d0aee131437d80fd2b7a1cc409185e70b815bfe198822f07fa0ffc17a82f32a5e5aac37e80ef1fd23d0c7fc853f064600f432b888da9ea07ea198c3fd07fe22347c497051f960bd4a9796ab2dfe1bf47f48f4306623fe413b896cae1307f438f894f10d15c164468f8907fe0fecb84970486630ffc1988cf307fa359c4468f8918d209647e4826d01465c2e7fa829d1dfd5c161ff833107f65c2a446c33107fe0fecb8297111f96560c7eb83311ff257bc7a19715007e154cb8786ef109b0b9c426888cae230ff41ff82f505e618c400a8206ae1f5bfc1878fcaae1b014ca695705ae0a5c2e6b48bcb058e33cab80c57d02a558563298ff486635c34b878f89066258547f6971102923d0cb8d970b0cae5c02b8dc5490a963f5c7fc97198cc20122b85c3312e2205247a197152e1e3e2401e970d0eaa5c2c08c957f12b25c647e5971b1ff21bbc38f571b86621dccb86571987fa0ffc17a86eb0dfa1c7c7fc571587fa0ffc07780f105e63f2ab88d70f1f123af411f83ff07fa58541fd83310392054cb558fcb2e1a3af43b98ff90dde5c3c7c4865700663fb43aa970b179a2f3c0fd8869129e1c7c38e85430f3a0eac7f88fd3033e0fa2b0ac3310ef65c32198c1c906623f5c32e8333a9a65c4c029815086630fecb858fcf2e1a1f8c3f897110efa5c542ce859b0afa3fe4b878f8907fa0ffc2a9853b0a9a3d0cb55814b1f963af4198833304822f3c5eb961517b15c565ea83571b015c4e32e8048ae233f3cb878f89047a5c44b8581c90fc65c4c7f681570cb65c545ec861900922f547eb852f1fd21774b8bc6fb2b795c567f6970b17aa162c5e857138ee25c32b88d70d03921dc40aa5615ac2a4d0ab87d70d2bde5c3c0e4877b0cbe58740a9570fabde072432f8207008e0542b86d70b07fe0fec03a837d1f9e0d641ad8bceae175bfc7e5970b1f125c147fc830f2bde3d0ab85d6ff1f960ffc1fd970985fe0c347e78ff92e0f1dcc1be5705adfe3f2c0e483ff07f6583c3318f43040e0c040238fcf06fa1dd40a95703808e198c10356ff87fa0ffcb7f57018ee63fe2b7fc2f505e65aac31886fd002a3d0c1038ff906463e22ae8c4f72ba15bf61de8970adf70fd43c1893aadf30eac093873f05b20d4419f8971113622e2b7bc041086237140fc56f58c721174290857a8e031c1438056f38e720b641aa833cade31e0c3d753eda4ce4fb419192deac8f2074b2356ef89fe207430e56ed837e170ab31c0d32cc55a8e2e487810ffe0754b2b83c92d455bae06481a8add3016c01a807f2aaf555c21956e782f21e6c2df56a58ffe5a92b72c8190ef95b8e06a80d700555b8640c8618adbf05ac0b496678116599ab11c8132c455b761bb96d0882b0f2c12c8414adb7175c0c756d9913e22bab6bc8ad12815b56436885eada7196421b5609ac121ec2b68c81b2a7d5b3e080802a9707138c26e8b8296fb13845be56cd83aa058c2e59603ac06182a34ec1d50d3952f6a5e8291051e48aab65c13b0af5041639b875e8203041408081d0ad930ff40b681d0ad8f) (ReplayFast.packedGroup 6 0x1a8c35e4115ae920ff41fd81fb03f20c7413b909507ca05f408a51238a9214f488787712245260e7f889830a7a154cba79122930701044c1975f2eb25d7c020951d07fa0ffc18b9752aebf08c4044575d8872541c35e498387fe0fec4c1837d2e9e01041178eeb03f209dc13c8fc92041260e1fe83ff13061bac17a498387fe0fec1be832300823fc41fe83fb045e07ecb958869129e1c843ce911b13062614843911503420fa2baac3fd07fe0bd47f88f6d2e9e3e0c29d863f2b4e3d1c0208089046209e4baa574981de5d22badd74f1e6d5d6619181fb10d65d5e46694feaeab3bac0fc575386d641d2b95c3232e5607eaba7c3fd07fe0daa4b6d7271e2625b47ac572b8a7e03cca7a496d807a3fc485482d7011208c44b6827703f2219c4a3972b20160a94ad3907b21761a7c18e86c10f5242d4044823109523b4c37090a4aa0314fc3769500ae570224118803d05ae3fc4854896d04ee07e4434894f10d655fc43188fd29c203cc0ee82b512ba427cb9483230a7e1bb4a7e87210a32174425190b4ae530b5cb9e496d9f92402c13c896d2e795c9e1fe83ff2d55098610a826110c15c7611881faab4f0ff4b9d551d9dd607ea7fcc53d08713bae7fc886a9dcf0ad48054edb853a07e24c0c6a313013b4e0fb8ec9aa3a1af2762cfd703f13ab67568035005e3c4a756cecd00763ab246bd10f03eb03cc08c408987fe0224ad3824b039209240a883ff0112569c11782490496091cb9581cd03ea3b2432b8eeb11ae3b347698ec52ea20c640fd886b119a10d421c84630a9a3b6c77396bf8952039246bc1f51d92195c1ff80892b4e08bc12480332d7e07ec0fc831911ad5afe764803301120ffc33c822d00b2569c117886b107601e2866c24b02ad3bae04483ff0cf208b400896109d9307d404483ff0cf208b402c80112b4e08bc12582472e563e8c75b96111f3a1954ba884672e7d07d61ff80890cf208b4008961103e93b063d4972683eb3b0404483ff0cf208b400e80112b4e08bc124824b048e3e747669057218200ccb9494b520620bfc0fa886b108e415c1fd812302fa3b24789819b019e41ec2018c6c9d935d1c05a4ec181120ffc33c822d003a0044ad3822f0492092c123972b2ea25d4c32c8eeb219a3b4c7628ef11d9252d4760812305fe066c0fd8ead051e5d3a866c0890cf25cacb5f846708e6433486a90e50ee2196c349872f09f25c72b5fd7530cb20ffc04495a7048e092cba88679045a0164117973e9dd75d4c32c83ff0112569c123824b2ea208bc124972b07fa0e8c7758ef121ca5afcbaa4eebaea619641ff80892b4e091c1259751045e19e4b9594ad03ca196c775829b03f221ac43388cd128e10d4bab8ed308ca118c7708edb0ee21a4c36e84f90d7a5c7434f864aaeaf0ffc04495a7048e092cba897530cb208bc775829b03f221ac41d8679045a016403c4eeb8cb20ffc04495a7048e092cba8822f04925cac775907121be0c44baac4672e875d0c0fd50cd88ce11c4866575387fe0224ad3824704965d4433c822d00b208bcb958fa31d6e119c03e883d119e25943288fbcaea3010401a8eb6ae9f219c4a3886b119a10d432d84651dc21dc4349872d0dba1e7435f8eeaae9b0674894572984ee09e4b94900aae971dc4349574981e60ff41ff8ff105f61bf48915747812a025c8059739213d5d160fc974390d6233421a48d784ee09e4b94900290bb235c42e48818d522204ac5572987fa0ffc137972904d94d5e2a993569fcb3f946be5735ae6a10daba0c6fb2b655cfeb9a8434ae7b0ff41ff90c106d640c2b9dc0a304e95ce61fe97378d6602b413a5735919e20f403f5733aafe046ab98c6a9090d5cbe412886303f55cb648c856491ab20b446a5527aa4e07e2482c90510d55cae1ff868300de08b2b94c637003608b2b93c65303fa5474a73571d83921fc437d87712e1715ec2cf56658ace5856032845eabfb025c05b4ff9919a10e27fac1a30956069a7f8c3fd07fe3fa6083870705f53f5e7f680b29fa713dc0754fc987fa3fa27c4c0550cca534a75ec35906630464afe871e830f13f40744089830e00b40448f890662094475e80352c223f5a0c3c1871f913f2e0d087bc9f9302247c4833104a258547a1c1c902a10dae37e82f4830f3fd47a181871ff20ffc1fe96ab1f961fac3f183fb06d63f4c3df83090f4a36345ae8eff875235ea1b5c1871ff2193c7a183ff07fa5aac7e580891f120fec1f483e50f3a09dc1b582a71f923bfc3518fe1812a1b047e7c94b108e02ca7a1c18707fe0ff4b558fcb01123e2402887eb0fc60fec7e794d10c5e09bc7fa8fc91e86067c3de83e69f9f3fd41ff83fd2d563f2c0c3836b1f920cc40448f8903fe09dc0be8ff90d463d0cac4819f1dfe3fc404a89812cca02da7a1cff90fd60ff43f18fd30f7e0c243d283811af50dae7fc80891f120cc43f587e307f60a847fa87bf1fa60c243d28d8d0806093c7e7418787fa02247c480510cc6534413b818706d605f47f08fc905463bfc05b8093012e3d0a7f0c17d04ee2d7c0678efe96bf025405b436b81123e2419881c906d60decb85436b81123e2402881230042061c33194d107fa1cbc31f82751f9209dc0658eff0667025405941879fea5c74424894d108a229c41f888729c23f4c0448f8900a2198ca68827707fe0ff4b558fcb030e)))) (q (q (ReplayFast.packedGroup 6 0x1a7c317863f083a194c6b3886310da221c133879d02fd099e04481dd0e62430437787a510be0b9c10a8d0882ff00f41828ea50ca60a6c6b3886310d2219ca708887116a251c0bf900b2246569a0bfc0f101120fc41c086a304c6099c17483cd079e0b8c35d82bd0576026c37886f3101605fc19a95d69acf5c740444d1184ee2d6677581fc85030ff41408b591e960c146bb83811df52d661fe83fb063a35dc6c083a7075231cc0678b58850334447a5853d0aa6152481f904f20861bec1408de7204d0a067a58553209e14f42a49043063a19640208089046607ec43389471ace0a0479e879d20963e3635186c09e7b1dc43964d67a09e40fc37d8fff1f92569c82582770d3e18bcba987309a2302241fe83ff07f60c146888efb0a7a154c2a785491e7a0cbc6b38d6916a20e9c0678c689e7b19640208f911f1a0a6c0fe8867128e3cf27c6d14720e2446c897901f0df61dd47c695a69e7b1a8479e4f919f225ce4ad390f921de4184317863f0eea1cba7c8d01b094640427c6c62f0e5d3cf6360879d1e7a408480190190eea1cb279ec6c10f3a1af436e95a70c6e18bc31f873120ea44dc3bd86929df719640208f471f92569c13b8f7f0d3e18bc31f81fd10ce251ca6f86c12e4a3e0a688c30516c702241fe8dca92db23044b4411b822a3e447ce8efb12da3e546888b631e7a046c29e85530a923eb47e18fb30df6379e3ba808e82373e641838f9d01120ff408d8f8d1b970e04ba8411b9f320c1c078811a96c704547ce8efb12da34447cc8f951f220ffc1fd9735029a3ecc80a8b6305b20e946e54b639f3a05347d990151f320ff41fd8de707760ee45b180c7192d4056025852f0a824052b9ac3fd1a223e6408a8f911f3a3bec4b68f952e6a3e341c080892ea30ad467a573580963e6420c8fc92b4e09dc7de869f0c5e18fc32897352e563f0cba4c7730e5d5cd63f186ef0dea3f0c7d680fd2b7a1cc4a9e8122ae5702240ee87eb0fc60ffc38587a50f7e3424a8982151ae5046e7e4827702353ade174888f10bd046ead38fbd0d3e194408d4d11822a3e744b68f951df60ff41fd8d1107ca066cba48f3c9a2325b47ca8efb1a223adc79e803f1df65cacbaa4eb79a223ef4328814d1f6602240a48eb72ea2016c23982392e695d26688974912960ff41fd97551f920f9c7c6879d1f7a1944351827f0d815d564a583fd07f609dc1528fbd1f1a194435180cf07d25d4e3ce86c0ae9300fcb95c8cd12d63ef2b88c30f20a7195401f9053119e10e2829c0f11f73213c08c4d119a223eb41fe83fb20a63ee40d083e90f763f0c2a98f3d01fa528a688c53d0a5e3cf40a68fb292db3bec1fe83fb1a2225b4b88972b1f5a14f479e819b07d15caeb88896d07fa0fec82983e903423ee2b88d7111f2125b67c8896d2e233e6417e8089065e0ffc1fd84031ad125b67c897111f5a022419783fd07fe0fec8298fb90f7606847e183e506060a944b650538a9e3cf40259052ae2314ec29a8fc30f763ee280acfad1f7203f480a51238d3e1b025a8c3fd07fe0fec6b38d6907522d42829c19b299d40560ce81229d7b168c28c484d81e200fc4264d119f223af477d8f3d202a022419783fd07fe0fec17e8f9903360f941528f8d056a344280ac089065e0ffc6b54ebd9df6042c1a781c91d7a038c0a84fcb843a189c1734ebd9f563e441808089065e1fd43f183ff1f7a1ba43708d6e92db3e3438ec2b519e5045608a896d0e3a3af477d411b807e0ff41fd8439119e2324427894702361b041e183b71bcd3af67f88f9d07fa0ffc1fd82f32d560bd40108f3d0c7e1bf413a8fc31f1a3af47e583e907ce068480a8fb90f463ef27e5cfc31f3a3cf43f583fd0fc60fec3ce90151f960f9280ac2771f7a1a8cbab894b0d813af61fe863f04ea3e347e18fad1f3a3cf429e80891f320c844c1c2b519f91c7604483fd07fe5c9cba782f305ea5c44010863f0c6209d438e8f831e6e4084ac49095056a260c127907493070fec18989828e3b0ff41ff82f305ea18c431f802104ea1bac07791232e9e5c9c4b6808920a65d2438e95891e263af4781471dae4e5d3c89183ff07fa0bd4318863f05e6008413a90532e921bac077896d1fe21fac3f187bf0e3a402c80a972b200d1c7618d80890d461c743d2907b1d7b0ad42a9803f06360ffc1fd8cf31d7a33da38ec08903ba0ffc1fd8d091b1a35cc532821506b221844aa871cae9302243f587e31dee3d1cac487bf1ea60c54b995053ae225c9c829824f1e9d414e1fe83ff05e60bd4318863f004209d4077971122465d3c4b68ff101121fac3f190531e26402cac487bf2e9241eab99c7a5056a3422829c0890fd61f8cb9995890f7e414c84390152e930ad419087a51a115cce1278f0aa0a71fac3f187bf2e56093c829572b8aa600fc1fe83fb06421e94a808d7b1b1a25641d49732a2475d3c8a397271efe3cccb9590710636448ab9ec2a31f91448e04483fd07fe0fec17a863f0c62569cac4901f22464242b95c24f2e215ca6437821ea2470ad44c1c40319ed25b64b686550c9e42ea4b6c3fd07fe5ca4328836b228d045616b81150cb2195cb9e4115ae4e25b408a975b12da5c9c08a8ef71fe23c8c020975f2e550456baa89830082022408a832329fe233c436971c822b01047f88089224610e4467884f10da5d3c1188114aa3b) (ReplayFast.packedGroup 6 0x199402894d2a28312ec825512382fa1e742f85015833e17f42ff9014a23705347cb51159f1657ec7d350f99b1610d2857c6010c063ff4afd90e89f0718042ff8f82a12b3fccafd90dca04f19840249026a11f168c14050878dfa420e07d82f8a0eb052483748718cb221c2838cb5f1b1625aa830c75b209f258c49e504b80c219c42285047abaa1d8a81fc6a1120220b447088cb0912000c4b5502b854e400a813d5bf0eeb1dd4af04fb98c02180c7a549818516260273ecfb9119d2e2e2fe85ff171639f42e58e80a0430abc104501f8bfe180c80dc0ad0d66125a80ac7bb0be1404637e82f8a00f258c3b150038cc655f27ffc6010bfe3d7a722c2352dd138ce7198e44816301ec058884310713f2e4b58fc39b163baa7d6c0cb1b493a2e3c496d72d5939860d6860e9c8b17f430086031cbe3a2c26f8e429c6718043018e330c02180c73084dd1c8938ce27084e31c653e462978f6d1e4d3e0e07e852a9edb18042ff8f6c9eff14ec7934f798df656da7b6c0fd0a493d967938f091ebf109caad4f53864607ea7a7cf1d2bf63c027a5c06508b53d1e40985ed0c312e1e2e48b869e7b1e6c0bc839e9e6f1a84328975c9e6713e4af84b8386f254fa5bec5f50ba61c3ca4f95d50ebd2dd65c18b7d16e93cbe1b7834a9e4720648c04f1f80c2087a78cc6791a213c3e14e892a9e173c2c186830f22bd3c2e8b0832322dd3c1e04b8fd69de30a647784f0391ce2344436894303f21af411786dd0d2d3bee18f829903f93bde3c785ba9de30c740c094f703f93bae04b80b29dcf05bc2e14de7871a0be26e5c0970d42121a6bbc3212a0206044ac957f29f935ae351828b2b2d34461a1822a90530884a6b8828942353d4a8749838ea25b2a438c04103f9202e04b86a129b6121a38ec03900664552378c0f5060a0ba412f81fc879b188c0fe433787fe0fec117970685c3586c21c4261846207e212ed4d710c9096e1fe83fb033e0f32108c6fb02ff16bcade411b82a6094c0aa405982360454044817f00b240c47898f590de600f418580f120160844857825b04ba0ad410e425f910e218a12ec089046608d482b814f1d99087612e886303f6188c30f82e710e2087212ec86f110e3f2a12dc11b04b642bc78986f320160454818830b007a3a9404481dd07fa0fc41ff83fb065e0cdc82b825d04be43043ba8a1119ea33dc1be807507060b84117880721761d7c32986a312be07ec49d88630cd6218212fc0890de6402c0ee8551216a068412f82771256218ca70895d0946427a12fc3fd07f60f9212ec0891e261bcc773425b9e26097c08a9031061633f2108cf13022a40c47ac830b0422097c67e420f84ba096c107425f8de6084e80582b5011108467ac854b0a8a430437890b480b305fc08d811501120724020865904c23c1c77b830b01e2084c78182111e160cbc11981fb10c621bc44382e70c4e1bac37a82211e4601640308f1902aa0ff42b3845f2b5e18dc0108274842308442a785490aa63cbc79482e31e6d084608a8f070616196402080891dd65c72107c1dd041e0844aec421381e20c2c12f808907fa0ffc6b58d77042633f212fc0f106161964020853d0a9e15242a98f231e5e3ca479b86fb04be3c2c171c7752af5097e044832f046607ec431886f110e234417382e30c52189c10e822104be01640308f190ace116c29184b90b4216bc2458f1e84c3098438e8f4b0a9e154c82386f1209d1c76130871d0a9e153429a85411f063db46888f728e3b09844c1880b0a7a15242a9871d228244548948d118cb61bec3b8872e8e3b154c2a480f10616260c32c8041083202240ee975f03f6218c37891370e3a053c778805b104a027425190f88e3b02241ff9075065e1c72405c0891ef21bc44058f830462151c7b9853b1eda1964020808903f6344443186250cce19c44688f5f0ace116422f84b9003a14942d085af1eca02742454d118cb2010420c808903ba1bbc18681fb10c6218435484a31ec9260e3798f470a9e154c80d86f12041098637982611e8e1bcc7ff830b13060fec6c08cfd058631ca4c1c6f31ffe0c2c32c80411a211bce1528fc884c31bcc04482611e96413c19189828de70984405865900821bca109c25f0425202e186830b1f05084e32c80410832077410682132e5d09861308f7f20961964020830b0de73bac13c81fc84c31964020828504c23d2c77586f2850303d414046f38cb201041ff83fb03fa07e417f822f2e0e3d3a130c2850cb2010420c86f3061607f413088628de7196402083ff07f610e4467886d03fa07e418b822f2e0e409a378c3fd07f606841e6c7bb07d10a0637a851882ff046c08a817f205641ec7a98f0f008219641858d6710d62334848896b2122010432c902b1ea60c2c6b38867128e14f42a99087212a1bec14090072e723f24ad3908304ee18bcb9294e685033d4c84880410cb240ac1858d6710c6538404481dd050a0a0484182b512b9098604481dd07fa0ffc6b58d7719fa0b8413042818a9e128c847417f823604540e1817f1e0e068c182828107990af604481dd07fa0af21e6c2b305750af610a821310be209434f809304e90aee1fe83fb18d631b41d48b2a85030a6c799417f82360454140817f1eb1099e7e4900a82ff0454818830501120ff40bf8dcb201505fe078803d060a5ce4ad3909f2176)) (q (ReplayFast.packedGroup 6 0x1efc32f8fcb080a1e94803530f8e721d8a803c2952f8902e64988739200d02d639c8c8e800702e400180b4880b1b7c37091ed052a0d3c98a88e504a61a3c8be930f196233c4660840508e61d944b389350c1e13ec675530fa3da094c8be88e50d1e1b8436f8295069e1f9c3d497e1264a4c546578ca108e61d9499089670c2224d43038caaa3db0a543ef97b7052a1f7cbda87a511ca104c37087df052a5ed43d293150f524c948f683bd05a62e628f6c4a909f6126c8f68cab0d363284987803b1dd61dec4249321119e162cac74fcb8cbe1f9c3ef87bf0c5e4bd47e5827f2f8f5f04aad92b6ae7f00d4b9f52f180ca56aa7e5c65d25ce3f2c1299173006a5f7c6778cbd2f8e1e8c2388f3725e24bb424d92eaafbf1b8497697dd8c5e18b4be14fcb8fbe3f2c67797b597620b4c2098cb09f971f7c7e58bad2f6a5f661638c629f97197497387df08261b8497687a325e25f641698fcb17315f663d192f118da3f2e38b84a909364784975803b1f955f1665882cb2f755efe06480e492a318bc3ef97d90cb62544208865f25c6100cbdf827b2f82556c96257bfa5c64c9c18a8c6c92a35f643f387df0f7e197c4a897df2f7e0b44be257bfafb25efcbe049518cbe4c9c3f387df0f7e254467797c719a92546bec87e70fbe1efc4a8865f264e1a3c12997df2fba5f8616597e10c5e18b436d827101b2028c07257e1afc25b1c59483c318cd5f8663383ab18a55f7e3ef8412afbb32c4657871118d95efebdf8d8d078a03245b957bf87960f1c0648b54af77313c1de8c6692a31f9c3ef87bf2fb2254432f97c52f821f7c16780c92f7d25463f387df0f7e5f64bdb97d912a20b4cbdd8bb092a31f7c20997da8dc724cc4a886e2afb72e7c1648c54afb3197c97957d798f61c441af93c89ac75f5c71682c31ac55f5e16882c51a595f56bea83bd074a327abeacc91076232c2be9c89b2f715f4659482cb16615f3e38b871519e15f360e080e4af9700d4467883d01055f26032845caf8f1c5c63d57c5af8a0f1c1e084131b115f166e183b9082638babe1c4f10db55f06be08295052647aabe0d1e1052e4bca00dc62f0c5a006abdfc2d108265ef660783cb16315eee1de8b98af6f33bcbdb8c7b077a0f2465694c516795ee64af875eaf6f33bc64d83ab2f6b104c65657b38f4a33ba00dc229003609c2bd8c0a904e15ebe1648cbcaa4f00cca934eb7883e3ada769c6531da51bc637a86f0942300e45084881883a2202450c5f911415ade3f396b6aa771914a9d550b8ca2542abafc5c72ebd3fe601f8ff8aa030c84a804ef180723bc25bec7fb16f935de3278d76adef1964b7b56db83aa5b6ab4cc5d92d3154662c3951890ab0ec442a57a18a8e5e82bc1c1d52f052d6632c8b58aec3172cbb04edb80723b6a75ec5391d793c3e0ed8f0eaf5b00ec21c54e78ca2539ab90c2892e41554626f95508677173c19d549f8bea527aa6dc65929b55e8e14597a2af33092cbcc4223903e54fa09bc13704455a0e27896829e5f04bc797471d80821c72b2bc1d52cad58be2f1962e98fb179463e558f8832563a4aec1df12b924ae0ed892a924b20344925791808e5e42bbdc4ed2ef5574606c95d0a99317fca6457ab838203a24d9d7ab2f5a2a4c1d489b2af5b0eac1e18998af5729fc55a83b713395ea6146827926dd5e9ebd382c3058e26dabd3c9c5058227babd2c1e903ce0f9c1f7816d07415e8e04a86a304c95e8632a8473086d5e7e028979d833e048abcdc0f702455aa63a896a8af33196c3b895deaf2f19cc33a87f696fb16345be57958e720cfabc9c65f04a95e461289554af1f1fb43f387092bb95e3631d86330d255bd6b7a847108d650bab7ad1c508c646ea09ac01d026a5bd2355c6ab092d5e2e33d845ca77301a40e8422384460d2a9d9d3b324ba0c1492053b3863a0c1c969525ba4b60c2c19193b8a4b74a44186925aa4b34964186830b250d496692c832327655e26a1a830d273d297e1288a5eaa4f08d4a938078af0f1c0417c57858c0603640e857838b96182abacc5872eb13a362fa85f91d195e0616c8328aeff0f7cab7577d8dae192abbdc5dd2ef35a4c30d57778fce1352bbac8210c312d660208b58aee7028c13957718fbe1f9c3de576f92f65a5cb33576d82c20ebc40281d50b96182c498892d125e258c45595450eca54dc187818cad2f17fcb4b576b90362e0abb4c4ff01d15d9ea658150aecb14cc2a58549218a3de4856576389fa1ba2bb0c1632eb55d7e2bf89732cf21822baec1d503195d6e0ea818eacb7074cb2d4f7f9efe3c5abacc80502095d5e87e901f20495d5637782e6aea70c8c1878f929d7b03cc75e51818d3e1a848c090f2aea31574b875743985a161c618573592c61d7ab97c6fd0e555c96488895eae3b2014b665707ae0e3e4c18e902eae0f0c2c1838f9aaad3076c495956912b915162a2853922255c060e59700a22b18043019114add3042cb65c1cb02a557c6ab4958aabb303ec09155d78022534aadfc6010c0640dcafd8fccab4f042c0aa55978c02180c82f95fb1fa13d3e30086031e9d556e0518270a9ef53dc17f8311205d53de82a83052051236641e88d8a9eb0104ba154db808210d28c0c5ff0c06029424b51619ece407c7a4515f9ee23d7c7a65147904e54aa75bc0f50dea3ada4c0c4190a9a2604a83958e8ccb) (q (ReplayFast.packedGroup 6 0x9e4922584198d20eec59641b98372130a8c2c43f24b1131e8c28c0b098d60fe2c8983d89ba600ac1dc041087160c626f8e068dc72024371860e803718d400d8091306160e608181d0b0670eeca9c57f599560b2c630552780b6549abeec13b06955f6e12e81f6af8701040fd5729ae52218abdbc58f0e1e1d92badc9630eb95d1600386c0ad670104ba254d58d461af4003c943129a5384436800703f13c7e3388f1e8037006ca6a560791360d02a6ad7dd2f6d4cb6317862d0db5497e3858764835f24d447786070c1e17140d79606910b040cbfa4865910a21940fc519783a60f0c4b85185981660ea7f6c4fb01d1064e01c81930665101601c800303273fb40fc401b880a064c1488279230a08c411f801b0c5e18b4aad9641265946168c2862f0c5a465c8c28405032609e414894d50fbe104ca9f862f0c5a032406286db2ab60364278937f0c5e1fd43f98c1917b65acc9bb86612f36497ab59c46f2eb64e1aa6ac193058a101413c82910c5e18b436d955b178613c49bf84e3177550ce0b1968f2d65462e8c5943308da51328c5c46708e651a28c2cc0b0325006e8c5801b2309465e36d87df2a7e13d4bad95669e1707ac78591690616465a0c9c1930fbe5354a9f575b8ef61a6a0c9c193098f5f6c2634193975a1f7c0c9953f2fb5527e0888190832760eca4f8bab0c5e18b436d97c309ea60ca0c8c1910356064aa4fc0af3076032458787df08260e8c0ea983d07aa2e740b08379175e60e4bad9545125e527c5d2583d8fbe104c319862f0c5a1fd41f686db01b213c405f80c501d6532cbc281712ccd60eebed8bacb07317545d2582d8e1e2e92c10c43d0af1603638896572baa1d72b4fd69f2de557ae08895eaa7870584af5536585220a3c90952a385b24d9292fd25f06460c2c9c6980f2785497e951924f061a5dcc1c6925eb003175cb2b9547032521564af875c8f431ffc42a4405880a02443d0516d83420fba202d80d080a1f7ca9f8c0a8f4345b43d057b58cbe47aa8b6d80d0fbe54fcc0684050c5e18b4c1097930cba197cbda98011a56556c8b64e219c4e2dbcb8e8e20b043302c202516da2da60b423392baa2d7090c11b916aa3d760848f5580db0726034c185839880a60c41298c0aaf6f18bc31697b701d14b3e1879230a4774c2491d830f259d60b6c1692fea5774aec13f9306b06f4bfc14b91e2b06b0a5c9835833829e559a8f3d313052e479ac18c62f0c5a1b6cc17c0d909e203aac16c27f257134ae69582d1058a347ac15c7393053201482358278bc61ef2605cc0b05a20b141678bb89a5734e41618dfe981734ac60582c31789609603782289c13382426e8e26b04745e411c92aea5834c7c13f92c0a3d74b1413e91ea913b224c44e516da2f609fc8b6517d8cb62394238917cb0430a5c13f91deb03f3c2c8be581da62609fc95f4763881625b43b1581b8e722df2c0cc17902de0fb2c0bc06d0ada117ac09c8990fb15fd61c782f8afc7389c1618d5cafbf2034b6657d99b120b0c6824d2b859a0b0469557c78fce1f7cbf157c389ea5ed2202c65f2f861014bec80910c5a1f7cbec82550d1e19746768cbd2f8e45c496d97f508e2600496f57d98fbe604cbef4405880a0244bec58158ff61c443af57d9af861a6c1bc9814898f5f6465644058fbe101442d94d4880b0d3cbe1865f080a0e8c317862d195a197465e86db01b203ac26d84c709ea45d4673857d300560566569813afb22eb2bfec4a701d55f0e3ef97c32ffa54fc04897daaffb5f0c3ef953f080a197cbe1862f0c5a1fd43f697db0d1e5ff4beb87a1302204dc52e812f0db65e140a880a1071e012c4be5811afda32341a88caeaffb5ff497157f5a5b65fd48b8580f871a5dcac06c25329a95f0ebe1980b86ea53561bc869a843f535410f58099b16563ac03c2b5172d5f0e317862d2fb6094cbe197b4afff11949815175affe601c8ba846522ed601e236847325ed60160a781430af1600e0eb965cb003131c037845cafff45e497e846726095ff632e92db045e45c437092df0c5e193431686db098e4b74bfdc05d08ce5cfabfcd7f3195d5fde03795aaafeb119c96e57f385963192bf7cba32fde2e82ac9d5930665593eb27860eafe32314229c82708a55ed6317862d2f695fbe21f8ba6afdb0d541af8c82afd7075c82357e983aa411abf3c43f0ac95f6ebed82cb05a62e5abf2c7390ebd5f8e2f487bcafc3075c2c8965caf8f31ec1af97c6afbf54fc65657d798da0b2c62757c790b632b23d0c7a12f8b071c07257b781b21b6abdac6db01b203aaa9cd3432a722492b2ec80d2cba2492bd9cca10596315aaf2c05d2e7d4c963c495e4a3db31cc66c871119ad254606483ee880b18bc4a88405052a09fc32f97c6880b1f7c4a8840508221f9c32f91ed195a4c94201865b0f7e5ecc97253258fbe104465687e70cb61efc6779325175a1a3cbeb8ceca64b4b643ef8411195a0d7463d51ed8fbe101420887e72fbe196c3df91ed1f95411e2c890470c1d47b632d87a50dc25f7498a50078bde048a7e5ccb10596319a202c65b08091e86317862d0fea5f34bc286da880b0d3c3f387df0f7e197c7e5829523da101467787a10f521e9499288e504a61a3c8be8ced197a11c4239931526421d94308896719ce24d430344058fce1f7c3df865f1f9647b41ba87e70fbe) (ReplayFast.packedGroup 6 0xe8c1a7976b2c8a0fb459396472dde13fc2e2857d029e1cb407682010f612c9e38887fb0fbe104c1d1953f06da0d3c3fa87e70d8a34fc68985fb07ee1ce43ae895f12c224ec4498781064e356416b98190742556c13880a712f6050c07248e5803659145938bd117662f7c5ea88e4964f02e43ef8b27298a18bc8c34477ac8e5bbc27f8476964f006c8be96590fbe54fcbb596450daa18b4b4a985f189630ac59396ef0e5a16640a684591882319cab68c36ad2b02e400d917d2cb259143ef953f2ed618bc38888e52d2936b64b3843f024e5cb2472c0b9003618b4b2287df2a7e0db4113841307460d3c36a862f09fa5aec32d865d0cbe4e046d685c50f6211bc472829128a55a5660b8b1b2dde13fc396814f029a5aec60980ed0222080492856598fbe54fcb2286d5178659647998b10acb359145e4871117762ef4bb5862d2dde1cb42cc814d08b22f045df956d887e4b1aa5fc2c103da350c69d935389ba491a0d5c96f035655b2923c62f09fa5aec32f981ca3db226cbca517d8fbe02e4317917d298a461e13780c9297e5ed28bec01b0fbe54fc1b680b90c0a104c36a862f0fce13f4b5d865d0cbe36b48f585f130f6128cc0c965898cf1c543888c368173006c31696450fbe54fc1b6822708265dac31880b918ce55c41ea82f522fa31946748baf00ea323459f8c9d19ae5bbc106811105b20534923517d8172319c8be8a6118f145f63ef801b2a7e0db420980b918ce0f548be863105ea18b4b2282272c7631846448c9919a6083416c87150cb64cc28bed6452c762eaa633c0b9003618b4b2287df2a7e0db4113976b0daa319c6328ce9197e33c45d78075191a332cb77820d0b321cb422c8ce119ae10fc38b934c992b053c8c34c678172006c31696450fbe54fc1b682272ed618c46338c79189e2e6463496472dde17741068599029a1cb4639865d0a464922633c01b2c8a5dac3ef953f0c5a0db411380b9069e104c36a86310d8a1cb4633904f192a53147998c9905ea2eac64482d9041a4cc264ad76b209e1cb4b22862d06da089c31883ed192a136c32e865f23da5a54ab385dd0b32053c0a684590a464d4cb85917d046208fc8c3570b990a32d41069248a6a72e9458797ef258f044494351ed99762eac6448cd3167608342c7811126b205349264c958c5a59141b68227192a13e4ab39381029a197c1c6925aa09f1c548f64c9597563224c26820d09fa4d4a633cc6118b2316c6288c6718ae13e4b4a85dd0bf60fdc39c87fb2f6e413c62f4c9397362e7439c87832df625bcace40b59262258c38a875f30f202d259ad8790c0d0b5626d86068173006cbb587df2a7e0d3c1b698770c0a18b4b22822708260e8c36a862f0fce0b54ab883d504de13f432d87bd0b8a178c96380b930a62cd40888c930b1613746628ccb2eda325259acb3509ba2cca05cd381017232fc59f80750b1604440ea9800817320142c687150c0e02e463452c7996a335c6398b37192e33442c8976c85ab006cbb587df2a7e0d3c1b698770c0a18b4b2282270826100436a86dd0c6218bc32687e70fda1cb427e96bb0cba197c6d6987d30f654bc399980d2e16492416a82b530a208c4963580d99b232d46618c8719ae31cc59b87ff09ba1ce4c06587d8192179407484b101aa125ac3dc5f107da60641d0570b85ee54bc399801d0256492cad5970a9b5b1f9c25684b7014a032435583ed303236b2c3cc931125e258c4ab875f0f9e5672c3bc5f50fbe1b1462d8c6518a2313c2c68715100a0fdc39c875f12ce257c49a893b2ba62ca4a62957118a61e0c633469d84b21a72af3c4dd0b1607542ea95e6b0eb029c1384e53858e54e45d54e419c82394c16182c1181d394e69782cd179139066338bb1058e32c26cece531c821c546ce53c38b8606fc2bd4c93997e32d465d8b332786324ac2fccc1058230729bfc29126fd4b06c2f92c0b0e7316426e8c60b0e3351469e84dd1ac15cd60698d07824e341aa5dc7392e691ec6a5d87b082bb1eb40ae818ca9770a44a5d586f9a460b345df5215a5ea485413c955b26e561aec358d4f30db1c5c03a537fa6fe09e498947b18ff61ec43b24bd58e221c3c5ea586b8e221c3c67e586988fa598ac32d86905826192c34cd29059a2f0ab40d6812de1619e13c829126fd52eea5d827f2ab64b1ac32c2c31811341e21f873f1a0d618ec3182cd058234b2c31cbc705863032c30d861059a0b0468f586197760b0c5ff585f84f20a449c3585d877a54e2c2dcbaf195e0b1c632585998c20b1c65558579742615665082c718ad5106388870f18e5219662782c717310b56a20931526a60104118886505a9614e63884dd18dd61465d184dd1741610e07691872ab60ad48c6560bac82582a8f5d4bf23d558d62f396348f63610c3d852a384b24a8abdcd6fb2f71613e1c6826eb03f344c16c8d1ab003335c64e85d502c2579eaf38608ac130f24c005215a42a0a3c97a5381a7020ad49a95547900a1c44aa355e9824e158aaa3c5d72cae0f24b044e8b87ee3a2a306d5e90c194b46aa3860aa4b7496c98a923d061e4b42785cf0b303d613663c871119d5413e3c0904e9a0f341c261584b8bae0f0ca9c584989c65ecaac0c1d507665602c23c5c10b7605ccad758458772600a955c80d25562492c21c95712c149664048606a477496491d5251a4a2))))) (q (q (q (ReplayFast.packedGroup 6 0x17742dd40b98e7e049c3f387ed122a227c05c4ba9825e0dcc0ab4b47861e4b4a3b2c76519d2161467047658b22162466e438b871616242c08cd68717333c2c78ce08173158cb4d850105ae1c2202fc7650f961d8200dc01b0d1a2ea41c584db0172017c00d86d50c5e18b4c3296ef2d7661842cc859d08b2618c5e3865b0cbe2d1c16682c317822ef421f97c725763904148870f28dd2d1e00d865b0172017c5d498652dde2f1c2ce98630c5a1b542cc845930c2591c31897c70bba3904291870f168e0b046008c05180e10fca324b479a423494693843f168d2f1ec3782c10586300a5d4c01b0d1a18c400d86d500be02e44df964730ae5bbc2cc862d08b21674c2d865b17aa5f1c2ee8e410a462f7c1638ba72fde2e945e38ba897bf316462e8c5b18be10fc5e34bd59946329c65297c70bba10fc6588ca90a462f1e3878b478a0651924e0c2c718b50e2e05c805f00361b54317862d0716196c345868d0cbe1b94b5d960b0c56616cc2b89bf2dde166422c89c12c4639024e0c9c1058e60b49c049c198b2317462d843f0e1e517a4dfd85917550e2e05c805f00361b54317862d0d1a197c37296bb2c160e2c315d37f30390e2e6558ca319422e7cb77859908b2329c21f930304624d2205cc05f00361b541c5862b00361a3400d86d500be0e2c4e080b90d16618a1c5c38b00361a3400d80b900be1a2cc2d4787887a5fbc098859b0af102e602f801b0daa02e44df862b8f0e0b34161862a8f0f25843c349bf8172017c00d86d5138226fc1608b359a42137468f49bf80361b5402f80b9137e2706651889189ba328205cc0b90717224400d40b981720e2c4e08b27858e313a4e0c05f017231b21c5c01b0d1a2e6405cc05f00361b5405c822f0716258416682c130c2137469049618c0a6154c3984dd058e328a1c5c01b01720e2c0f692468717017c05c8361100a1f9c3ef98550b220e2c16381d72fc2183c1d197bb1262258c92f87be871702e4117801b00be3154317862d09fa5aecb05865b194a1c549c040b980be006c36a80b907160b0c4b089bf8d1a618426e8c0092c3006c448838a91cb03ecbcf48918c5e13f492396bb30cd0e2e00d86d507161e1e346985087171e1c1c588910b1a224e2c88cb491230d7c3f387df30060e8c32d87be8f0f006c36a80b900be18bc3f386c50fda0e2c1af87852fc22494c018cb3117e15f42c388ef196e2d6c09898208f0b0e8c1de97d507762ec45a096c708ef556c13880a71b490e2e00d805f0d1a2e7a094c711100a2cd205cc05f00361b5405c838b0c5611dc68f8129308918ae31584dd0d1a2ef2315c68d30c10e2e1af838a88ef1644c22838b8d1a2ee2094c58d1a6502e600d868d172d017e00d86310c5e1f7cb22976b2a7e104c1b680b908ee0f5413782f500be18ac1c58129058258ec6af462b8c560b04b1d8d028c575914b1d8bd88717017c3ef953f082611dc00d80b907460d3c1c582c103da18ac3c28787064f0b6439c8327112622440d991ec8f0f58ec3c34893864e224444988ab12c20e243e4875c8f0f1c546a5478588260f54b1d8d1a8c570db4b1d8d12871754fc318836d08260f5417a862f04de59141c5862b164e58ec5fc462b86da5914b1d8bec87175914b1d8bc280bf1f7ca9f863106da104c23b83d505ea006c317826f01725dacb2286d500be01d4a5f812980ea2f1c5f78b2717f9017e2fa87df082611dc1ea957101720e8ca9f836d0036591436a86c5100a23941fc82c100be2f4c5e58b13179a034c0ea816104b22f442c884dd0c1e24b444188ab10660afc19a838480bf02e447282c1100a1f7ca9f863106da104c23b83d505ea006c317826f2ae20e8cb2286d50c9a1b145a3859100be2c9c5fa801b2c8a1f7ca9f836d017211dc20983d50c5e09bc31882f511ca2d1c26e86c50c9a1b541d19571100a0b042c8805f0e720d3cbf48b1680bf0fe42fa8b1517c22f9c4e089bf03aa09640b080d309ba183c4968883115623a441982bf07160e145ad805f0f0e1e1416d8441087e04a43154b4785822f945f98b2784b20b649518291052e4ad410091f091cb20143ef84772ae254fc1b6834f00361b545938cfb19e62d0c39c81d511ca33e2593c0b900361b543ef953f069e0db423b957108260f545938805074607b45ea859117be4c3c4b3895f126a226c5a3860b0b8a196cbb84b47835a0754bca82d9168d2f7e9a98d0e97ab343468b873905b22f54193889312c21d725eac7151a652c9e4029645177a2ed4588873903aa2eec472c4dd208d11de05c801b0c5a59143ef953f06da089cbb586d50c5e45f423b807511ca0b046248c29189a306cb7784ff0b321cb4b5d8459187e30d421f8717269a0ad49be48e580ea357c5e38d651a8634ecb7784ff03da16640a7872d08b23554c3580ed087e2c9a23bd17d01721f7ca9f836d069e006c36a88e5058211dc67d8cf31a12340c67c87390ff65bbc2be8599261e36b467f4477803645f405c88e505821f7ca9f976b2c8a1b5431681ed08ee34f46a28d612dde13fc2cc814f0e5a11646ab8d5101da10fc38a8b2784024c2223bc01b0daa1f7ca9f836d22fa239405c82c103da104c1d1834f0d8a2c9ca6284770e221fecc0f8d1b1a7e344c19383f50f0617ec39c9812964f1c44317801b0daa1f7ca9f917d11ca02e416081ed0826) (ReplayFast.packedGroup 6 0x2cdc1dd9246816b05a436986d50da2006c3ef96452a7e0db41138203016a33a466b8ccb2d0e31945d7953f06da3234106807519ae104c19e8b3f2ae25314678872d04de1c5c9598cfb047e325219ec07519ae0e8c0ea8111067a0f54c0084dd197d0d0611f9182867b01d466b8cf10e5a1c5c4fb40b58fbe54fc1b681692c8a1b543628385016a55c4a62833d0b1a31846638bab191231e46758c9907f217ec39c820d0ff6228219ec7df2a7e02d4ab8904f298a05a41c2841307460db41a786d50d8a0d0419e8c7f0ba64d4a1a0ccc7191233ac64c85fb0e721fecbdc433d8fbe54fc36894c504de55c4396904f2c8a1b4c1b682270036080c67d814f08260d3c362880530ee0cf45d88c8f193e1ce410697d32de50cf640285f50746174c649812909b603b4c2181a104724d6a05ac169070a591400d87df2a7e080c369836d044e104c36a86c5016a08262c6858f197502d61b6834f016a2cec5948b0f165a2cac402820d0e721c543af895f11365bcc1a08b2f035a0f545be8b40816b0db41a780b518f2313c6388b9918d217d440295d303aa0fe4069820d0e7224c44968b7d113e220c49d8209067a0afc1c18c6a816b0e8c1b6834f0e2a044405a83d5167a31845d58c8919320834bc0889d2de52cf638a88052ba657ac498816112c65f9464040b582221c541a7872d016a31845d58c89041a27de7e5814d26b102d640295d30baa02d21c2c7df2a7e0db4b2286c519a6316c5d28c8718e617d440283f9041a1ce41c29571298a336464b88a18f065a7a1c2cc5b0fbe54fc1b68c872c8a2e9410686d51986034c00d86d30da227dc1a78413166e224c0ea8c870e72316c1fc88050bea31cc1d187e70d8a1fb46b08cd907aa325c0b08e8b05b25bcc1c288a119a2226c3058ccf12be171428e875f2d622ff20b4c0d10fbe318c6768ce719aa2eb42638cad0122326c59e8ced19aa16345028a0318f60d7c9c08cef019205a407683a309b6600a9c0c5d330b9326e3ef8c63175a32b42c685d518f6322e1af9832975b1634402953f10b60d3c1b68bad191631ec10687390e2a1d7c4b3895f126a226cae996f3167a531464d537f83a60f0c4b8896d18994d4e3fd8c4f18e231ac63483f90bf61e0c39c96130f594d3631c863f0db505ae4e08ba482d303242f796eb02d605a404397cca69313f406485ef096e5c4c07642058bde5dc2023d54d040a011c0764d179a2e4c0e9818b2b075231aa68bc3a30da61b443f3925f13f6345c984c3bb131d345e3fa87e70fe61fb4aee953303ce07a468b530387760e9459752a387460ebc92f8c90a4ff0f9cbea93c8a4bf0bb41cd97b107394936c1e8cc0938327046525247b07a32d28f8c1c701d53f2e9228231249934fe0e380e89a2f4a8c1a64cfba7124c849ac8231300d245e27e80ec84130f5463f415d8bb205720c8c7fb261103463f686dd1a2e131c04880d103220dec2ce96e502b2055c5d481b5841204b433981b4922355f4b2f964a836b08b412a41918dba062e00d8d0c81a3345cbfa8cf9032206d4beb8d170dba131cbd98bf51a7e1604c24837b101202443f380d12fa2062c92f873f024e33ec2b18917122223b44968fca99f7140428194c924fd062e3f387df025e2ea40a887710f7e067c3de40d18b02202468b86dd098e024400d87f50fe607542ea95d3022224b449788e92a8a03446d280af2afa53ec12a815b29ca062a068c0d101b255448f841b58322345cbfa81b52fad062e3fa87e70fe61f7c33e822d00ce04b46d281d102a202bc0ad810b031506d668b8cf92ff2163440486dd098e02443f3871519f6491c9818967036a345c36e84c700361fd43f387f30fbe1fb49a65303901224d44778fcb8c1e49640eb930299f7345c67c97f90e2a163440486dd098e006c3fa87e70fe61f7c3f697d12ba624c44b1934d036b497cbf697e48323345c67c97f50dba131c0488fcb0ba633ec5fa8d3f2f6661242c09259125a24bc4749545036a5f440c897d6836b5fd42e997b30b02496449688e9252e47c4bdf80d12aa106462e986dd098e075408883c92aee06440da80af2aa2369406c91f099f7345cbeb8d170dba131c0488cf91f965fe42c685d300361fd43f387f30fbe1fb49a4924724b224c44b18cfb2fda4d36797867d0d254d267e5870f0b1a174c40497d103aa574c1e489312d4a258c3e7875a870b0b64498892d113e22acb7982b50709345e3ef885b0fbe54fc1bc86dd0036345a984c1d51ac147c68f88ca2a60731542e38ca918fa58d4c348ca2a57705841d79576a54706fc1d0529781b2032427880e8a4ff317c1658ca8a4bf31441658c82a09f51048278c7ea48f136cb6251f1859631628f6c1e503d20d1a8c3c6ad2ab545f6aea805e9ac30f242eb871130f2182a6abc5f906761e046a2c91f128134fe62e82cb194d345e33986949a1f5b8c0e84d0d8ce61a4a67dc70f00bd33e662d82cb194932ce069955098cf1b64bbe4c4d8ff61c3c3af4c29a52e14bc93f4c0787922cc21c5c38b196e32fc2c18cb4820b049cbf340b992c602e4385810493f727944f1864a93d3109c21189fb130627a25fec70b0e112fd6098809106f6166c0ab41398aee15cc09c845c97df109c211857297cf07a421387070c952f865038a090c952f7e4ff8a010c9527de4fb89f90c952f561ac930e978f)) (q (ReplayFast.packedGroup 6 0x22c46e34b3d8222552259cd6bb16512cbe2c88864965b16440c84b29811a18aa504c08d13824bb4aad828f241d2806014802705e257720b5c6d10da61b543f387ed0382071c06b816b07411a766e38dd10d3a373a4fdce051bf2137470849f796d62da426e8b6c93835ea4976827b257d0236a68957d011a03b209ac6d50fea1fcc3f695dd299a04d468747b18e221ec24dfc3c5079636324b0c7151aa122c62eb841512c222c414b88592b0125861e584151143530cb7847878bea4c94bc14761884e5b9c57e45eda46209fc92143858bae4b44b6d4227a5825dcca5e41b584fe4ada0b4d4b923f103461488279249d02d605a80d10d2205a209dc7ed026e540c09d816baf162f9c2bd4169816a5dac0b580b52ed6034436a86d3041226fc2f698570d8a1fb42c581b5044e0e140b481310b365a9cbe48156870b1b143f68b9f172e2e8c3c381d7101a1d82113c6d30fda04bc1a586e52c1508262ce96ee836b006c05a820301a21b4c1b982272ed6615c36a86c50bda162c0da88a102d305a41048385058e075c406873f18b2183cb3d81049143166c3728890836b02d4bb580d10da2615c2c586d50bda0d3c5cf81d70dca06d244ecc4f058e31b2448d31104624d3a0dac605173e2e6444e93812cba39041d296bb2b462e72068c0b501a21f7c3f68c632ed6131c1bd80911122339c2ce8ba902ae05640da877c91232fd466f8091197a5dac65686c503ae16144068865305e3322432c4dd087e1d863b0860e8f0b19cc34b42099946328426e82088ec35abc5ad45ed92c261420d5c6d30d3105a66538ba7058e3172094c0d309ba341a05cc091025e0dbc0ab40b581a202d405c8c6519da04a4657985b058e13fc04880eb038e03b405796ef0b3233842be96470b8a32bc36a8ccb197e1b4466b87e70fda01d419e8c8d0e7e041448995451e66298459f8785293d04a605c80d1025233b205cc0b5031602e42be96ee817302d40c584ff02d206ac04880eb01ae071c36a86d32dde166422c80ed0da211dcb23822f00361f9c3f6957d067a08b412a834f029a02e443287611122017c4b3895f12d2246444d88c10bda31c46348c750e7204122f6c80709fe03ac0e096ef0b32591c17688a113820b5c16c83a1131e2cbc2f6872c9383201c176969b2f2a2ce40d685ed0f0a102a4c7d25b1e1611ac91d48a19e662cb2448c70b2f8e413a3b0cca3194e31b46418737020a1c54b92876090cb330c6528c87199e201c39c8dad17a902e66508cb513ea32dc4f98c8518de201caee8737024e02e45ea88bd12ce0bb448c8b330ac617842818cb8867b0dbc52e815101f65c6a176c1d30776102a104cc551946329cb9a8c828357062c369801b0d3105a60c581298da6006cb228698816b05a405a812919d2335cb43801b0da21b4c5f0985b04122cfc23b8caf1412281c03a81ab30224e0444896372b46600c1d28c9c84131fb403a8caf101a075c2ea95d3077624bca9c9545069e604495d8a5d05da3272094c0b502d20cf41048128870b31441638b9a840b07940f18254825305a405a833d0da61b54368801b0fce1b143f6812918c227fc5008cc717be31e46559859137e0fe42fd8715100e0d7c1028b3b0356322439c875f12ce257c4b48919113624ec46093490e7231e4655835f100e1cb43c28ceb081632ec3c081ad020a338cbca8cdd05ae1474384420586be201c38a81d30776224c205412982d202d419e86d30da2006c1c2812918da278c62789e513f6075c1638b99035631a439c934906b22df463f41ab81221fd43f987ed025e0dbc1a48151026e0bbc090897f1a1d04a61c28169016a0cf436986d100361fb4094834f06be5fb48f68a5d13e20b5c32582ed0dfa0814648871519625f542e987832b3a06acb524129825205a405a833d070a006c432938126922242449c8a11179224611786d50da21f9c66687852499219638a88050daa328c4328c830e721d7c4b389352692201465885d31122181a432c9ef0da61b444f8864b0fda04bc1b783490dfa0bb4102927e825305a405a833d070a1b4c36a889302520df41138865112631545cf8c8312c2083427e93368253224c19e812910cb4e049a48e4082531b4c36a86d100361f9c4f789f1173e192c4b09349112639042e981290746497cbea4385900a05a405a833d0da61b4400d87ed10ca0e1463689fb165602442ea95d31262258c4c7834f06b231a40978a5d0dca054417794a301d9263e59588050fce1f7cc25953918fe0e8c68b98410e721d7c38587be870b1b4c36887e70fda0e141a7835f2fda29748f6813713e22cc4797864b254652a4af5816119210e1638a88050fce1f7c1c2898f13822cb45988b410e721d7c4b38969126a23049a189250b8a0e8c3e149c18e2a20142ea8b292ba5263e1c287150da61b443f387ed025e0dbc797834923da04dc16b89c113ee263c598864b1a2e1bf4a5483e5279127de38a88050baa0444ae98c8b126227c444a864b25460ca24e0c3ef0e5a32c45a083bb279121964e0886518d92706449889d138227da594cc8b126252ec64149f796520b1c59849c18e2a20148be95d29143258c02f489d961e2e7c5cb85d50776394a449c36106be2e7a1c2d38103222cc219eccd31382224c36886d50fce31cc6528cc306be0cf49a48ca50f0a491a19ecca506be) (q (ReplayFast.packedGroup 6 0x160c7214069a3e259fc075978500d12eee5dd8bff059630626b0c59f1abf04c42bd4d5b9836305c2c38c14867b0cf42c485911875355632897fa9aa75f2c4b24d519aa214bc2a394949aa3526c29d948e992707a46494d4f80ba016c8f74d4b807e154cad64c91a3c6119c8f247078e0e32426a3c4f12abd350e351828b1fc134ee328955c9a5f479c1489223051e479a68dd6af2cc53466909937105064bca68bd2950a7649f268ac1630b965d72689c5a3157d343e6898dfd1a1e37fa689ce0909c660c2687c4e11bed341e24684d283270a0c0c94cfb838e039a677c0cb09612da63f3817116d20e82673c8952f01338612782b296cb5d6c45e48b38fea1fcc356827516ca029c0e848a387ea1ce41aa82d90fb2228c4598cdfaf2a0e260d98388997b1c3c2c685d32d4925b64b698148553079c0f182a8995b558c4c14ca780c2088264fc3af07622dca5d4c807175132760b189609937526ca458611293932662be8bfc992b075c3074c9396d200aa648c1070a5132068d3846727ad31d6b11872c98d724ec3cf875a8ec71ce41ac876298cb1964b594c63900e5faa62ec46728d5315615a956897fb5dd42549566879f1ea41e74be78fce1fb49e142bf81a60afa5eac6a11da52eb60e9876297531fec7154b7d884a10845b8c4fd09612db617583e896d7175cb404b698fea1fcc07f983896cf036427a80e896cb02a459a4479ac9e11e25adc041007a49ea5a7c80708152d2e06c84d2968b20144038e268ec7201c3b14b3f80ba016c9a54b3da316475259cd44f061a4e9a59ac6ad04e92cbeb7a91cd287e119ca2e4b298cba3432554c67b08b11ec6c0187b0826f04dca9d4a9d874a0eec1de8b66952f079c0f182ac93f71ec46fe49f793f627dc54b8587157927ee4fd8b02952f16444fb47b18f62392a504c5851c01280606580ec93f72bc42c28ac693ef2bb42c48ac2922303ec48849c18fea1f9c3f987df2f2e343431786da937f0ad4924491192225b8a4bec6512e7d06260e983bb05da59cc0c4496183a60eecb3a82ec9223191417b48eb9c2238ac6c3969916d9216e1dd83a516c91ec61658d368da72a6c4d083bb14991a7621f84c311d623a448a892d1cc25f9a23bc0a1013e0742034c06908b906e639b843f037215920d5c6ad04e1062e16c969a811b062c00d808d03550cf66248585187d089ebe4980482d702a40e8413b8582349209ac1d52c1102360c581350fda024427f964701d603b40e3833d026a13fcb7785990afa591c36a87df10b602d4046813b0586350c68a8d3b1aaa353c39f81051226588c79985dd123e35945a7833b1ab504ee6e98e011c16386c70a873f020a244c48f96231e6617747188b710676388a046c135044e298400d84ff01221b4c07580d7045a5bbc2cc857d2c8e171436884770fbe216c05a86c5011a1cb409d825507ce0d3c3d883f3100e3ccc2ee816b1a1233cc67f8cfd1a021a745a1416b877205ac4b092148f6334bc0b58cf6844f04d453080b505860fe400d84ff01221b4c07580d7045a591cb7785990afa1b4423b87df10b61b14046872d04aa0d3c09d85c51e6617741138d8d1ad2360c6c08b551b0a1fec34ec7391aad089e0b58e1d1c2e37ac5b98e250e6e0eb459e416b878e1ec209dc7e7140226fa09ac6d10da61b5400d813501720dbc09d41358daa1f7c42d80b5026a01d40b58d431a5a357c68a8d3b07720d44c1e858b1a9d05ae09a87df00361b4423b86d510b602d416196c109fa2ca209ac4fd0fbe006c04886d108ee244436a885b016a023407580ed0382035c06a95ab167205ac1138a33146a34dc0628d4b29a604d42c7859f2de9089e06a81c100361f9c06480c5044e28041d082f703d21914b7142278da202d400d87e70fbe0f943df872f0c8a191c09a859f044e16342c38d4682d702bc06a81c10daa02d400d82c3019203140b58aab155237f409a8e1913f6534c2cf85812de905ae36a89f70d8a2a740ea869d02d6280454b96e28d3b27dc4be83c503aa1f9c3ef83e50f861efc2e285e30e1627ec34e87392a2125f66bf84dd1af9244636886d30daa006c048897d1222095437280eb038e035c0ab822d027704ec2cf49bf81d603b40e080d701aa0e7c1d083ef2f4a0bdc0608645005525f63ef801b06de0d3c4be80910da211dc36a885b016a1f9c27e8b2f011a03ac07683e70382035c06a80af019203144e095ab30e226fc1e08b3514125af259acb4b146628d468d8d131a06074c09a96f91aa528263fd86c50fda249445e88bf1172258c42c8b3517aa59a45044b35968a342c2eb965a941317d43fd873917aa5bec2c38d18937f2cd4694497d81221b4423b86d30fbe216c05a801b0fce1fb44df891104aa1b948f580eb038e035c06a8151045a2cbc062897d14b926fe05a82c301221b4423b86d50fbe216c00d87e7137e01d471896c1078e13f459783e7141126fe3ef80910da211dc42d87e7137e2cbe27e80eb01da070406483ef073d2a8e1489370937f1f7c42d83e700360dbc1a780b50586024436884770daa1b1427e808d01d603b44e081c101aa032406289f7137e38ac5558dd11b0e2aa46f487fb026a1e0cb508e18937f02d416189bf07ce1b4436a880503aa2cfc39689fb242a606c38a8d8c953b2a7c26e8a9a952f201454b8aa3165e2a7259fc2c31baa) (ReplayFast.packedGroup 6 0x3d8247ac32311e923de2fb85f511ee25ac46288cb11a2249c2ca90c90946436c2edc7a30bb523de2a988f582963d8246fc65f0c5a4bc4b0a856711be3ebc47a855311ed23d6020862d2c2a159c032981712d6231446788d110da165487584cb11ea3c9478788f782963dba47acea70c6a18cc2fb85f50086029401585992d2e39ea46fc64d0bee17e429d86ed0a2620b4465843929fe01040a58f3e91a7197c326862d0bee17e48708fbf1dda44c4b0a80410ace447429d86ed0872113eb0d8512889b113c861844d2e263bca275c6e109c9113627585fb0bea139c226907709d623ec41e8243010116562fd85f70d42120a226c9451f0a237c779803109d617ec2fa844d045e09247fd805b09ce01f441e88fa889b13ac2fd85f5089a234c47a84e6889b113c861865d09d617ec2fc85f5089a1b7427288f71236165499286991ff619dca9590e68b2b17e42fa87550ef6165489c444d889a1a5c33b90e691bf113cb8990c2889f25147c2803f09d65442226c5fb0bf21134227952b0cce01747fd869704963bca275c9451f0a13ac861803f08e211bc2318ef32272439c33b96150ace449429e8515105a232c21c864d0cb23f14128859b0d3113ae4a28f850bf65c4c779846b08ea00c487391390cba19dca698011009e015422f8f391f8a159c89284eb0a2a14e48a1849f229243ec14e88de89d71974a6980551f8a013c79c85fb0bea241c47f886d11e613ac36e8697045e3b6c8a454fb8bf617d4a8045158bee17e40798514928b2514a7d55018dc213aa4a2c9451f8a54647799501269d5466aa489451f8a4d3e2fd85f529b6231c47984e6a04717ec2fa934e928b54eca998f39128a5e44a8c8ef2928b17ec2fa82770546408c8a486a30dc2194435e894509c954ee238846f2a763bcaa99d5191de654ccaa4c46f2a77052c89c553380765442a8cc0352a0254462fd85f509ce23cc463956b2291540623894fbae46430aa7ac6f505cd5396350848884c3196413054dd80aa5372a62d4eb2f22197cb2f824f02b1530e2cd8082a97f58743169640a557075c95554bb8e4a1c9c63354b987fe1d1c3fb54a78d161a14325549f80361ba292bd4a7045948e691c8323061a495aa4ec74d0af1522e1ca96b4a47348e418792cc9c7f18dc31786989b3b36749e18d910e2238faa20c6572e1150fe8c9919108ca463aa03d40715ce2c3438a8a66a80f4f0c572871114a14f0e387986c8dff1c0c37f87f6a69f536c9a784e4a6b70a849acc24f29d54d4e3fd878302be530c3d6534f91ea23229a4c6f90dee1fda992c2492bbd4c6e3b9957aa5f7198c398506b8f220e823d5c7810b9a1eaa3a1d06d20d607423a0c7430e82192a968d3ef27ee14ec9e852cf86e6541246fceeb11be372a95cc3e12cc112ce27e84b2a54713dcb135295a59e4ad293fc0af0fd601640ce819b0f8549f6057805881071d142bc4081810600040405265809e5842554c6390c621a4a33fc459155219fc3fb4fed819249947f65269a4be09d2932c5eb019207040d280c90bd613ec30b814b01d93176a278c5d23ad320664093e2a4bf18dc3178692a4b7197cb2f524f8b9a140ca49524d825e0542923c65b0d2618e4047523f884a108425652318c721a4a90ac63d0c6a1a4a907c58115c947e639b85892fcd27ce4f989f500550e26281843f280d0cfe45e88b9113e22ac1c4833ea3eb1a2c3429542a3e71674446c8190c39047632c853d01e6223208bc11d000a045a8f7c3790e5d2c9633b8696963308fc76d4b1196222c941658b188ce719ccba5467b884619ea717cb19181e0edc5f84d5d90121ffc7174c099aba30228f3c64f2a0135de01b8d76a3cb171ca8c4ba9900a2ea25a2c8031689478e01a97a09db7194c76d51e18f1e58d28e6c7512fb91a0e34198249e070f6cb5c4e4d8c9e5caa723c6531e05376e042963e9acb47346b28e4d0afe391a60dcc1b1bb60d6c1b18dc89ab70cf46ad4ddb9bb60d5c70051dfa68a08cc97e467b8cf6192a7f0c8050c15251647989449a333f8468c4d65a39a16346b251cd9c7638fc2c38e36a373038c159518ba3160a7414592b8a31747d414291e2a2fb2bbc57c850315c53f867f0829f05120a6c8ef4fe19fc2478414291f29fc30a747f04dff80ca5e2a69cd4a124961524297929897772eec8be8d39058e37fa8bec2c905a6347a8a3d147118945a632c94f49bd345a46f49244a2d314ec2a9923e8e47195401f85530e45459616382d31a9937b637280ec9b8f23cc4a286be89eb13d4aaf4d5d9b8e0b1c1698d5c9b5b2e041d48dec98372ffc60d835917c930266d68c08a2c719cc32f8696a09f00eca854fe185160a7c95b4fcbaf8a055a745d7c502a539860eb81d51631394e04e97309c97371443847238e4610d2718ccd519a613846614c3383ce078c1554c03977e300c1658c329c4721c432c80412ce1387616482d31439382e932926d0a7649a2641c36306b6320a704c0f30a7a572a2b8c5710b85381670285530a7a4fc2702d3d70a7e4f3a6f5cdeb22c6459429d91689bd737ac2a9853d23a537ae8df853f237137a629e931a9bab40fc1404dd38dda1c826e8d2fb247214fc9804bbd85862ef26e7c53b1e6d371e71382c91a5136b662382cb1785361e6c38dad155e0b2450f4dad85a60b1c51c4d8793b226ec16589c69acb)))) (q (q (ReplayFast.packedGroup 6 0x23e426d844d003a144c2ca88e10e2e17d43c9842311f6295c3cb48fb8a261654470844d09b6124c47c87930fce170c26787f508ae15b438b85f514ae05de0b98177084600ac062976f2abd23e626d844d0926144c2ca88e10e2e23e42b38b4a91f317e42fa8db091ef134426987e72d1116f62dd85bd0fce5a4247acf072a1d23c60bc964291c3144c2ca844d0bea17ec2fc8e5f0b36238473648df8bc616ea384c5f70bea39ea2cac5130bee17d473d85130bf617d472c84db003a124c28985950bea1c24268842315be1e5a384c7e70fda136c00e84930a2616542fa8adf15c2319c28e8be70b861c2406c845702ee324c062955f009212c2442c51d18cd165628985f90bea39d2289c5130b3211342ca85dd0bee17e474385e91ce61c3c74445958b32165426d97790b3211342fd85f91caa17ec2fc8e630e1e237c73244e58bf617dc272479789a213542b384550382176c2e1479397ce13422edc7930f2e192a28ac6570a6e1e9c18f8dd2892717ec2fc8493110a123428a85db1cc617d472f844d11be39943878e548bb717e42fa85fb1cbe144e26d91f2892722142468515089a17ec47884930b2e237c72d93c31ce1124e4788885091a124c28a801d089a17ec2f985f515a239b43bb8e590bb63aac28991170a7614fc85b97231ef5144e21285128bb717ec2fa8885091a23c47368e591c6a1ddc5688493084a007422685f30a9a14dc2a885db1d4a42ac289c5b70a3a144a478c8850bea17ec2468599089a3964470c7151b41237e409951a910b14542ca85990bf617dc2fa8e67110a007422684db11be17d42fb8e9311c23a543888db891c317d42fb85fb1b7a399a46fcd0d0d2619dc447c0d909ad221628a859b0b29176e02497231d663dbc23585671ec116562fc85f709b611342ca8e871ce617dc2fa85f91d0a1c3cb118e888b2b17dc2fa85f91e463a1228ac5fb0bee17e42fa85150946165472e8b671d0916562fd85f90bea17742468e5e8a2b128c28a85990bf617dc2fa8e6709b6587a2c9c7ed099215ea28ac44d0bf617d42ee85e3091a396473787171b41144ebcb864a89d719d43a4864a89cf204437444e59cd21c3c735444f809e534a0bfc31f16b1007632e801c81431164be48ee30ace3b7200ec17f0142113400e85fb0bea42f422784e511e213aa272c8d10b2a128c850444f814242f42268f15003a17ec2fa865f1f3e113c7ad8f0f10d623e4273444f8cbe3e7c00e863100720a742fd85f509ce23ec424886d0666543ca91900d061a41f481980fb1bcd05fe050844d003a42f432f8f9f216e1e8c2fd85f50dc20a446e384e481b71a8cb1540a1889a0074050865f01b6231c47985fb0bea139a06dc64d12ca3bb475c80412ad50286226801d0cbe193405088c529b610c4a7f85471e7e052c7da40a191fa028429d80da8143028446885950c621934227814b02fe10c428988ca82ff151c2a6817e8a27249c48d85f90bea164c289817fa25644440bf90f0889f028432f85fb0bea113c79f94ff118e23cc27545138bee17d42ed444f81421b8481140a1a69e028206dc5f70bf21bb428940a18cbe3efa00ec44f217a007484d846908d642c476780a110d623e4a7d40a1a17a197c7cf82911256052c7ad401d889e42f432f8f9f003a42ac37680a11eb614fc1918515120e240447e886d11c225547878595130a3c5444790a08143113c00e90ab217a197c7cf862f0c9a18b40508ecf08ea00cc8589817110a3c5406d806f1fb208d446f88632a4a07e40fd907d04ee0a14186900d301e40ca46fc6ed0bee17e446888fd0b2a144c8508537111f128c85b488580661bb42fb85f9053a2214431886b11fa211c28d800d01652216a878edb06320c34117823520b240cca638fd881b700cc3768ea50c6a18cc32685f30096237c43180db08ee00aa06dc6ed0bee17e407780fb0a3640cc4838901061a223c47081fd05d2165413b828506fe4284acf900c81431bb485e865f1f3e3a9431a86330bee17cc2fc92f100ca01144428f15014200ac07780f90a36240447085952142132c09e40a1a5e23a942f980db0141237e31a86330bee17e446888fd0b2a146c85080ef11a7029401548858dda17dc2fc88d310c623f42898531029642c200ec44f217a197c7cf8ea50c6a18cc2f9801d216211d476792f100ca22147ad804501fa00ac04980db01423c5414e80391fae234ea87831902924162050c0a102792216227865f1f3e42f444282911255221622790bd003a42c42a585f70bea21ac44289290bb642da442c65f089e3e7c19190bd003a42c42a5862d08ea3b3cb0a92f11d4a18c4326886310d223444a785952142132c2518f1511a61e9483e8a1101e240cc442890291a71c84314962c803b18c4316801c889f197c31a86330c6219342f9847108de118c46988df1dc6435c7548fb525e20194020844f222223d421c94ff0a9a3dd4ade912b008a03f42d9802b01b604f247ac0650c6a18cc46288cf11a221b42ca90f1099623d47ba804501fa124401548f59d5218d431985f31e1e3cac02180a52d9d237e32f86310c5a237c75c8ed50082113c76e801d8ace117c00e95ae889f17dc2fc844e91bf197c2fb85f911be3e9402088f521a2113e29d86ed089e25aa47ac0410c6223dc78d829d11ea21c45ac8f070a9a154c86490db02fe) (ReplayFast.packedGroup 6 0x178c2fb85f50bf23a143c7848d308e1bec2de41b7810e007438587d30bee17cc0db81b10f9a17e42fa848f1d0a2bb45758e8d09962e346d88111099a0e8c0ae8e8f0f1e52ec39287270f76144cc239741092a3a6c26945138f1e52ec39287270f7653b4c2381c3092a134ea9687f6899b123c2fc80870bea132c5c68db102223a342fb8e85003a17cc2698ea31eaa5d0426685f70bea17e47428de3296a40b416c8df309cb05e43cd839c899b1d1cae1812f0dfa420c0bc88f12a6213340e844d786f21042269c3c907763a3c70c87250e4e47bc20844cb810e123c2fa85f90be600742fb8e8515da2bac74684cb02ee1cc437c85f50bf2123c04385f718fa3a12267c65b0e61132e0b7878f29761c9c8f094c90bce1254ba0952d034e06943fb9589094249fa247d77b091d132633b9614891f021c2fb85f909b61392043c0d9010d113626d85990c3906fe3f2856f08ad0286396801c810f028426d84cb010e02840df8567003a136c22684c90b7a178c396444d8b36021a0dfc4db1a0d028626d8087014206fc26a84d30b321b5c00e85f70bea2bd432d867a837f109405084db010e00740df85290ace009c22684d6837f021c2cc81be88ab1b6422a84d6837f17dc2fa81bf01125ce474e82b51ab106fe00e80a10bea17dc57a84db0262164c26b8455010e15ac21285f30fee1abc32d864a8143021c050801d037e1bec37e85f70be617d42cc81310b264d241ff80891d3e3a6c6f2832f029a3a820dfc01d0df617cc098859326923a9c29e85391d4a127c75540a1810e136c26a86d5003a18c43394087803a021c05087ed037e1becac841bf8fda2fbc00e81bf089b196c63340a1810e00742f984db09aa135c0508455037e196c21284ce837f17dc2fa84db0c3a2bd2043c4db010e132a050d3490df61bdc0e48576810f05dc00e84db01421bec3f68bef0dae1b64043864a82ef196c00e40a18fda123c2bb84c90a41021e3f384db010e06fc246857109a5021e00b86d50fea1fb42fa84db0af215dc26494d32ef62bfc51997850b6612bc06582c513fd007626d8177010e00742ee861680ab18e431e84550e9100760bb801d0bf617d402a8e35014204e630a8049027211a423a8ed48273435c2358ee2814319dc2fa85fb00aa38d42fc8e5f02ee0074226845d0022028409c87451cda17d42fd8e351cb2534c2c791110a7642c2050c45d00225f240bb801d0a02534c2b680a108e242c202ac08702ee00742fa84db0a26109c2ca851d00aa2b04633874908aa192c24a86fe8e93319c26884d7092a071ca4e864a80ab144c04385950a3a109c0bb801d09b6015430a94d3091a005c63384d08c2b1854858846321ad1856234846f21350156043848d0b2a115428980870a3a109c0bb801d0bf617dc30a804929a6005c016804f00aa192c34f888508ea43c47958fb50e9244c2442c5fb0bee3b647578eb91dda1d26241829d1c8d185626d85950a2615bc0bb801d0e9218542b6474989b61654289856f02ee007485884711dc6185630a86ff81b2135230ac7df0daa1e1468682530ef9165604381770bf217d4721848d0c2a165433b96150ae51656043848d0b2a185626d8b4a8b2b007433b95d708bd144e043848d0a2515ce2b690b108e23b8a2b6c47508de3b3a289c5f90bea144c043844d11f639d438b8db08a4306fc0e397770b85144e043817709b6123c28987ed0fce1324b7685768a27136c0438513038e132a289c4db02ee123c04385770fca115c265c48d09a9115e0e084cb0b85021e2fd85f70bea115c733851301b2021a289c4570ad9021e2fa84570bee136c0bb80870bf23a142fd8e67091e115457a8af7003a135428985770e92133a289c5f70bea17e40988e84891f15d42b981c70fda135a22bc5f70bf2136c22b848f09cb47cc743448f8bf217dc24784571d1211343878e7288af144c0bb84db010e187440e888d0ae6123c00e844d09ca115a289c4db02ee1f7430e448f89b605dc40985e90c29021e043848f02ee00742f984db0c3a5bbc3f18819020248c429444e588aa1a4a247c177089a136c446861d1026036422bc5fb0bee139472b40878bf617dc2fa8e6701b217ec2fb85f51cce136c2b684d50bf23a14289856f08aa115c7248af5084e05dc00e844d0be6123c248864b0e06148401580870b2a3a4c40b86910fee52e462180891bca08346ac45958bee17d473d85f30e1e163c74a8ea910221bfa043c4db0d2e03142fa85f715ea021c076456d8bee17d42fc8e850bf6399c00e86d50f0a2fd468645138bea17dc2fd8e670bf23a14213817709b6144c26b87ed2d4d144e2fa85f715ea17ec73385f91d0a05dc00e84db038e52742bc87ed0e921344267c48f0c9505de2fb85f50a2605dc2fc8e850b2a11346dc87150b363a4a249c4d109a61fb40e3857a82ef23842898493003a17e42fa88f902ee109c267856d1d1e2c14442456d91c2124c26d856d0bc623da2b6c49311c2144c47c8177099e1b643fa84db2cca01a2267c5f90bea136c26a84d10382159cb178e8e82ef23e44708513092600742fa84db11f61e4c211817709aa1e5c0e08b050f1e170a0bbc4930fce170c26d88e10a2623e447d8793099e1fd422b856d0b7a17d42f18b0502ed23ee26d85bd0bf217d42f18e8e91f31654289844d0bf217d438b8db10926)) (q (ReplayFast.packedGroup 6 0x99e85d8595052e09fc1338f128b2b16cc2de859520ae02240e683ff18a20cbc81887fd022916f60e682131f9236922d9c7f50fc60fecbb184c68b2b0ff41fd85952b3e3f242d98b71098d16ce2ca8fc9039a094c0724595a1760ff41ff900b042609fc6298c510b2a313cb5582d9206116561ff8c5107fa314c7ac859520620b64627459587fa0ffc7f4974f2152430429f8c5a843b0874431800b10de086a10fd00b0112084c118821e8af319dc128865f0d2e1a642b8c8170dd1065e022979b032e04f22a4c549253a513429e948e8a9330a42a48533288d14ae36797348a231644402835b041a4c3c823895f035a581a269d53f103e1a6a24ed13d0a5642e42698fbb0cbe127432885791e62013437085111192251ca6884d31f7609dc151951d2039144629590b90ca215c42698fbb12ca14422bcc49d0a56136c05784b68ae3134c7dd849d09b615c47c490b8893b1274883457383be0254412449d893a44f22b6c7710b3d127624e852b2172134c7dd8a5f1dd200d42b9865f0ca22594467883d0ada081c02684b48adb15e4117807e893b14ac85c84d31f76297c77480350ae6407c24e901d1e6244f404a86510516164a295c4d31f123eea288ca5f1dd1134e29584d30a2242e425090f50ada180c25391070ade437425d913d01961b84664456f8c02180c09c452b8a2242e426984a70a431fcc3f086e88a23144477485730cb215b411f96b28a23134c0718571220e1964020856d0a2243d480f901d227a10d446489470dc25472288c571220e180c97890dd0cb201042b684bb086a5acc46288cf045e209c436904b10e23fcc0318679047a41bc0a48d110ade3df2269cf3109a63ba428890b90a4200e42b68595045e16cc29586970cb645145ac8323063241d47be452b8a5616522d9cf310dba44f4ac78f37119e43d4424901f06664072288c5110966165432e822f0d2e14ae33c82311fe5144679880390ada407c80e913d012a194c28886dd1f9e5472288d01f203a44f435186531e6202542698ee9007215b42ca8499220e197430192f121ba106c11781db0c0217fc34b86370c72199c33c84971fe602cc0108061107e14ac719882510c2144488c459589a63ba42ca9713217116562698ee91e6200e42b6865903f221ac46684390a4317f43f786030a4245147bc91190a5e44b497887711ac114862a9853b1efa3db488c44d39e62134c8a286570a4243d411f901f032640722c9cdc112c9148626991450cae3cc411f8097007215b476244d39e6200e42b681db047e134c86e841b0cb6164c87a80970b2a42e40598579107e2094290970d1ef916562b685948b27407c80e81930ca644f2269c23f0af200e42b686010c0657ec7f9859321ea407c80e82b509a5165632c85732d65164e04b80390ada02cc423886b163244f22bcc6010c06016c02e90948ae718043018467027243722b8c603220e118c23890dd25e23ba22b7c30b209115b6148913c8a4303cc07890491ffe446228ed46b0a765182289c65908e65aca269c095043d05ce0b98108843f134c310861f043e0992269c1f9099a218c31294e104c91336b9481f889970d5416c87390f061fec3888855113622ac66f449599ce22ba22bc5d703aa5a9222ac5cd12e506fe2e7968a83771f2c3e485030ac616a40d8c91f122505de06381a880ab0754b01401d89b6015400e91f318e904e633b84588143010c4694055827217e42fa85fb00aa397c71a8455037e15ac2be97f701422e040bb85f71cce007438587d7036206ec3e68e590ee219dc73686990d261d6c797964512be3774703889b06b21d8cbca848f074636b416b8e6f02f256c222ac055027205dca6980112b5504e60bb85fb0bea015471a81390bea01542fd81770bf2397c00e84550b361cba22ac5f50bf617e472f86fb0dee357a226c3dd2cc106fe02a857325e21852050c0550bf617dc2fa8e670bca01542fd85f70bea399c0bb80a1089e05bca6980530349028606484db096d021eb4787ac80ab007432d84db00aa0284043801d2d261edc39840a1837e17d42fb80a1089a115470f835f1b71115602a80a10eaa021c00e88152c1911360508457037e01542fb81b10bea11542268e9088ab204440f8e9508aa387a22bc01d0e161f5c3e6875c88ab25a446096fd1b7111362fb85f50bf23a140508755003a136c36e80d908aa196c34941bf80aa204c0508755010e06fc00e40a180aa021c00e84db014247cc40981bf82ee1ca2050c0550fc61f7c3ed801d0bee17cc2fa94f31d25021e02a80871026206405041b78f5a594c5a74087810e007437d80550fba17dc2fc85f51d0a564402a801d0ede2aa43b788110e59021e00e86fb00aa1f7c3ed84db091a134422b84d480ab007426d8087036e113402a86310df21bec37b81bf09261c2429084570aee135436a8672837f06dc04385f70bea123473d4055889a06dc04385f509b6132c0df805515be05dc633848d0f2d01560bb84db089a132c0df81b7010e17cc2fa8adf00a906fe213842508461e4a02acc6700aa1d242ed864b092a13540e681bf0fed132e0db80870e1111360db85f90bea021c73a41b7889a021c2fb85f92ef639ca043c4db010e186c0db85e9010d123e1ac937e836f00740db87550e59021e0db8755003a1cb42fb85f50bf2021c742801d09b6) (q (ReplayFast.packedGroup 6 0x96c79481a3053e025c10c80b71f6620fc424960f11a2233c24484390b42093cb8b87430aee443c19782fd0a0635b212dc3fd2e6e43bc057973d1f923ecc02c8277060a3b04ba6421580760104794973d1f65044e0b2908b07fa5cdc8778115226e194404481c9039a070c08982151e5208647d9960f049e1d0c19782fd16a1086604b829f0d420c14a87962d10c621ac4688847091202dc2d083b72e2e1bc4887421582ca422c1fe973721de1a84044973d1f923ecc13b83051d8244a41188ed30dc212a4881411382ca422c1fe973721de10a47b980f1060e044c057973d00b1044e794829f012e0604089416587fa5cdc08a913708521bcc0b2817f0f7612d20b2c115226e0ff4b9b90ef0de63ca40b28f73039207340e183fb02fa06943dd931b0e86085413b83e6842b0c0407880970076044e05b88451096044a0bfc3fd07f60fa20b2d0ef022a44dc3f581c304b617048949717221e168c29a8dd4822b0ff408a853b0aa615348878f7322523fc407e904302ca05fc7d9804105ca422c10a90192e6e1bcc87782831e5108560bf8fb3008204542a98f730a9a44a429d910f01fa3fc482181650dde194420c808903ba1a8c14281fd10c653844438861042a5d5400682b504c9085604482152f460862172c17f1f66010408a85531ee61534894853b221e03f47f8904302ca1bbc3858651083202240ee87eb07fa1f8c1d187a50536548c3df886310ce221c4a394e721de5ce480c86a307020b9443082151a3905fe08a853b221e154c7b980fd0a9a44a40bf8219ae363ca20bfc1150aa63dcc2a691290a76443c07e979f21161e947f890430ca20a7c0bf90ef2e7240647c694d92e4105fe08a85531ee61534894853b221e03f4bcf908b053e3fc482181650dde10643508e4c82cb0c3418487251f650456328841907fa0ffc08a90192e6e43bc350817f1e5200ecac78097118a233c46588d1109e21b44a784891b9612e40b28f731e1e3ecc10c830f0642410c84582f5054218fcc2742198d42022410c90431fe2235a10cc88703ba1bbc0788861104a0864baa416590da02240ee8ea907e219ec7d980512e4e410c37788610ce219bc33590d525e23b8402d800f01ea059436f871f0e421fec3cf87a32ca224fa36fc65f039207340e183030daf081c12787428cf70ff41ff950f061a1b5a0bfcfc90de65cf413b908b02fe3eca08ac1150dbe19ec88741159ee60454ac787090dee410a08acf7308520454b8890428e130c3c078803f1cf91b7e36f8fb30e4e1c24794472781fa3fc4821898110f244a41c08725af3e422a384c6df1f66197c32880890e12250c4a594e1119a0ad43e384388cf71b7c7d986f720861bbc32880890a0203d433d87250872563c79482b50f8e53844a187088e4b1a8c32884190112077446288c929c221844a387091e520254bd1821700762092384c6a304fe537c37cd58921151bde35186510852106404481dd2e4e3fc408a8f73221e00ec04a958f01e61bb4462882529c2218410b97a28dbf0ff41ff828516b21b66191830d1ee61b5eb5590428cf7443c29d83fd07fe18bc318865f1f6619ec5ac830d05ea410a33dc3fd04ee0a1413790188ce718e431886988ccf0f7cb3041878192061a30fc81d09fe1ba2198c6ed01e60cc21c7c38f05f5186e32b8efa8c2f1964bd645598c161564485892e8c2b297c156416b8762132a053c26d014e05aa172c6ef07020b922f3c5b10a4516f67028e0a8b6703d4a7a451d8d121a3c32544c583d648e49d5830b250110762978547244d000e87c8002870f4f449f7853d24d50a0e14e88f484cf0eac4508386843f1474a17421b8c7a18d434a421386be0ef438883288137462c9bb92ff0506486204cc08907fa0ffc133841d2016084c2628f13022a40c42d98ecd04720264153907b0702342c5db832f049e415a04cc0890b663b3411c805b098a04548188f132176107480586a30426099c13b8ea507fa0fc41fd8f9d00b20aac32980070066066c10f81f9099a0fa404d809910c619bc335879d29c221bc35d826304361b7c1c1833505b21f645a18cf703a621422d9c5b3083a084c1fe85bd0c2a094c2f38bb68c2b3e7420e84c5022a40c4109808907fe415c19782ff19e5179e20e84c5022a40c410983ff176a0b645d945bd8b66131408a90311e261074109900b04ce0ff4153825120f60e045db45b3811208c42d944c5883a099c04480af055a131411c8a5f1d99131620e900b2176084cbd1887b29ae022478f90990b7a427c20e8267015e0ab43fa85e70af2131497845e7883a402c85d82132f4621fc4239747015e099c13b8ead016516f620e900b2176084cbd1887f1062211c057826704ee372c25c92f11d5a3baa20ec41d011208e41188ecd0b67297c7ce45958ca63b2476d441d8b2a3c4c1fe9737213e099c13b90bb083a3e7476d80391e0d10761fe9737213e42ec2ca8f130d42099c13b82a120f616cc8188a5f1d5a107477590c110922534a6f45b387fa0ffc7f4974f2e4e42a48608d771eb110761fe9737213e42ec2ca8f132e8e10741338277011207747668ead00b63bac41f88d1104a539407a80f10b4242a4b8b8f588b2b022413382a31f3a08c4379907b015e0454818830504ee42ec32981f710ce251c1fe9737213e1a8476986c10dc21ea485284a92169) (ReplayFast.packedGroup 6 0x85e91c8216879f019426280e901b23d2c22e862d0c6e012469f82bd01d2035406c84c719de0f3c25b449189222f3a262c0cb098d12e64eb89b905962712248cbdb05962eca04fc0430042008c04f448db0ca2eaa133c78304cd122694f9241061a497220ec5f1096d10363ee953e87e316bc2f843cf8b5e125a1b5d48b081a1fda1add51d29b2257204fc065084600ac050809e866f4bf498b853d24810b962c6857f187d0b7e9e7853127ad0b7620e92250a7648b216dc03b086909361269702859f564c08942bd8e8a15da132c2b504c90aee8b28d230592384a13ec27d00760cca04fc09f09a90ac6151955a854f45a4a6d82cf1c95099601d8095016620fc42494e1119e099431084348513036436a84f709a90a0e09887450b3615da131c35b1ad1096e06c86031b1a11f42468d850f02172412d892d123a169cac385ab16aa35d4b648d810a0604c46c1425b9b1a12346c2849109e203643ff825b2f06566c5aa425b9b1a036430187ff1492291cbc18b552d060324b338ddb02565b241f34117aaf2045a10cc3a3051a5f0210bc4c5260108461358799074107ae1d882d92d5a5b64b4d41a98292092c39d95f50d31069e186831f064649520c1c18306160c749ce4183a4ea0c1493041658e8e4b3a08ac375081d036e2e89432816f206c26b4037995a540a003d12f03523ecc01b908b000e3ca43799019016e026404484a722060a143298231056a1b84a6a4007a25e06a47d9829d0072001c04483fd04623b6c431886b29c2211c08990192e6e57f48774007a25e0fec01b908b07fa05f41f2827707d21e74044816503523ecc32980071e521bcc80c82b504625d12003c1a91f66194c3f5800707f60ff401b908b02fa0fa43f187bd02ca44a41f282770f3a07240e681c307fe060cb1686c11ee62534b55886d20863b6c17f83370e85001e1fd803721160ff40be83e504ee0fa43ce80890f7644bc89b864f000e3ca406d81650d76250c4a694e110da04547d982a10226406208ac1152a1d05961fe86a30d424064b9b90ee81b744bc06d86e1220504561fe83ff0db1036e05b84a50131001e1fd83fd006e422c1f487bb226e44bc32783e504ee1e7405b809901121bcc15390191f661a8c11882b5000e1aec37084a7220500de05b809903860e8c08a8f731fea00dc0c0818501b63ca201bc1a707461fac3f187c302ca04547b983a3016e02641fe84ab1e5244bc01b829f057606a47d982b12a1e5cdc43590ef108e57f20d4c0b71f1202620b2c165022a3dcc183974f2085069e08a8f73074602dc04c83fd03860fec0d384ab1e52068c0c0817e834f04547b983a307fa070c1fd9129034e06140bfd705153a327c5b04165822a3dcc1fe83ff226e0c840bf8fb3007a195c0d48d6710c621a4436894f225e1e948f38d7b14ca35cc684910f1fe2410c07886ef070205920d4c7eb07461f8c3df417fa26e0e8c3f587e30f7e04547b98321011205fcb9e912f2e6640620bfc1151ee60e8c1fe81c307f65c547944115816e026408a86651f6504561fe83ff2d56410c05b8099022a05fc89484ab093e44bc79490ef0ca600e410c417f816e026408a866107fa0ffcb559043060a1fac3f181c30b8a18640d4817f0f5244ba0d4c3a30fd61f8c3e1417f8b8a1cc46d78dbf0df6171c2df8dba822b0ff41ff96ab20860c1405b809900a60e8c3f587e303860fec89b8115221e03f4091817f22521f040d487a71af636341d380cf18fd05fe08a910f01fa44dc32b83fd07fe5aac82186ef060a0e8c3f587e32e3644bc3df8f290f4a35ec01c861b04b629946b98d0905be218c4368165857a406208ad13707fa0ffcb559043060a0e8c04481c90fd61f8c3f883fb0a0215dc0b29129225e1efc3d2829b1af636346d78db718fe0ea4281811516ba36ecb9b8ee682cb195c1d185c50f4e14543e08d8d1ae634244ad8d7b041a21b41d381f6822b07ac05b809909560ac206dc4ab225102de89783fd07fe045489b80b706d6410a05bc115226e07240e681c3016e40640b280db1f66198c026902b211605fc17e86d682ff40ac5b1908a81b705fca708863016e40643288041050a036c0fe417f82ca02dc80c8115226e05fc7d986630df21a8c044828907020ad4131417f82ca02bc05b90190ca210a40f58041050a016406d81fd10d222d40bf817d03360674845912907020f3a0bfc0b720320a14328804101b607f4433894702ca02bc21481eb00b2045489b8f8d050a1e740bf908b07021ea4378958b2252443c10890ee81b70594057842903d6016405b9019050a010408a91370ca207241fe81cd03860fec18282ff21161d0c0cd83e9066e1e7406d81f882cb02dc80c86a30ca210640448f2900760a2c04a81651f660a0c0be8b5f107e211ca70886b1ad65e8c10b81fc850702dc80c8f2902ca3ecc12d908b012a0a2c01d86a30ca2106404483fd07f60b94a708d6b2f46085c141962c842f077416e82db10c2085c41242e587fa0fec4a18f8d05071e741f4425bae420c14a7088632a1d0596794803b016e406408a91370ca2096c0be8165211606048108f7282cb0a2c04483fd07f60fa43ce8f8d02ca250a12dc28b01122d7c10ac83f02cb5384089c2b52f4502de08a91370ca210a404481c907fa07340e183ff0fe25cdc87786a102ca422c10a811302fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a14a3593af2812421c1c6837f11424dea445c421084645d432c8833084a47148e491a1047a222c18b831905fe0c448b391d7287e46bc843838d06fe4624450c2792be207e2445c421084645d411e865910660ba459786330c76109c52181fb130621a45298a13114e10fc527888509de1a4a442c9bd0eaa1a441b382cb14b50ba600f863b065a08b421184210c8a0cb401482f7110a45d4450943f0cb220cc319888b05d20c34ba491d6910b1914196802905ee18cc00c8207110a093c44548a1884e108c23394610c8a0cb401482f7275e1bd401a8633047e2284445888d061a5d24a35488d8cb2108c21294570842109c43f81fb2f1a21a43aa8773129e2232450c32d2959223610f871f28d50ba621391cf01ea1bd421291c9084647140ed8641082e0d048c181fb00c2218c4128887013a025c174918922b20dfcb9d488b8846222c23393af27ba0cbc9a5488b8842108ca1f91a1065e460a442c01f0c7608ae123822a90ff1b74a34829117a921eea70958a90ab1d8c55d485188422934322802914da0bdc9d3830d06160b64a27927b15061914014863300321cc47818122906700d402091788fbf0dbc17b47d98c6600641034341b04608c41a0479f8cb207e23c9c6c914791dbe3388ca68ec71084213924b289e1c9694f853d29211b5e53e898315e51b3614586cc898718cc31d8693035e59143ef44c1902a5d8a0d7c6330c8218ec2118427143e0fe40d78ab70e4a2aac54d87630982130c4cf81d50ede1b5c278873b0f2613f454f8aa7155e1b6c2e5880910ca53e455281250c0215d42bd87e50fe253a2261c1af10962ada260c72515562a6c211842516962a7c26e8a1f01a61b3c3b185f5035e2adc1fc8421084e1cec3c98797154e267c2e581d50c1224b4474883309861304092843f154a260c2bd8a6b0e6a1d14559880509aa24ec4e385a50122472c233943c8f2f10842f780c9096d1e4e0d78ab70e762a9c0ad816302ce267c54085ef07b65baa392c1af14c22ada20ac57d1a7106be3928415035d165e27786f2882b165c5558415133e17142e487968e4b108421284db0fb212c20d7c59715561ffc2fa8725143e0fe42108425084e1f644288aaf0d921dbc25884f115362a7c3b18607035e24b449f88e90f3e55443c9485196fa1f6620a80c9133d1bce21184250de5165e20a8fed133d10563928a1f07f21084212859715661e7c3fd86d710aa2aac3ec8851128222b420a89f109f633ba428c5f70bf62a9cbbd8a9e8fb3215455587d9154a20c609888308fb31f640d6887b0b2e2acc3fd86d7143e0fe4392879f084e109454088f1154e17dc49e891523f22a6a3ecc725084e109454088f1154e058c2cb8ab30ff61e7c50f83f90dae17dc3ec885515561dbc428887f154a355c550487f824a20c243dc42510aa2aac2118a9f09da2d2a392c425084e1e0c39248558dae165c55987fb0f3e287c1fc8425084e17d40ea85d710aa182c4968935127e5bec39246d7943e108c21286c50d921b3c55786d7153d21563b18a9a8edf287c211842501a62a7c36ac4f11695165e2cb8aab03aa1ffc212842715421b544788a8102c20edc3c1815d14911b5655085971556109c553876f0bae07543ff857f067659e43054597943e108c2128209155e165c5528aa10daa2a9c19d892309f623b454d8b4b19662a7a36ac5dd1e4513ce21184250daa13cc26847cb933626d40b589968f831f043e589b48bbf177c3e3484b8842109406485ef09691aee1e986ba834f069c0c1484585f210361b6812f081a0d22418c423084e16642ba4819884a109c54188f1157d204e40a953e8ffb29dc4c18aec8fcf1f9c581880916111f9e401880516011f2e3e58b068fbf18cc31d86988faf1084212867a8fa7265c4c189a68f9b18cc31d86968f97172c57e47c7884a109c77b4413902a0f5420947c18f8217442eb8af68f8326ac2e489a88f6f1edc2ec85d715c11ede4d285d313551ea609885748f471d145f7479f8846109c39c873714d6260c55247978db22a9a3c9cab30edf0a0c55247638b162a823a4c4f9247d0576088871702b917862f086d88b2f1d142cb8bee8e771094213878f11bd1c9e2f286d88e4b2a043c088f1154d1c862108427291a512c29d94988e13109c14146fb884e162c2c7858116061be61418aec8def1084213948d289614f494d46f38daa1342378c7e51ac11b7e210842509fa12b236cc16f2d391b5e27784d08d7752bc209467b89b612b2337ca7113062b6a335c31f25a519965d7835f173105fe1e1817e8c5b05fc54e8efe8c37207c1b6953e8b830eac65e41998b22162c70a417b802a004c0cc817a8b7f16fc18f81828b7f16fc9228309246516fe183832125ad16ae1f482b28b4f16441af98028af30f5cb024515b0962c6a288c36d2bb5135639c8510891b138460843cf8b32559a12dc1d50b96183204fc0d909ee03a2032c3cf1f720194211869b0cee4bc422e96150d32036414484f70af218d432d86e90ff21f743f1881d1022207cb0f809f1116028448180f7020205c408195910196128c2be814f1c820fac9cb825b09aa2e642468bb3179a22c4589425b84b623aa1e7c3cf09e24bc226bc4fb18111316358839504e90f3e26283ce89ab0b3459344c58cee166cb0a43cf898a5dac1e744c5902e1ba422ec6d51bfd) (ReplayFast.packedGroup 6 0x536c467886d10e20c4418e93ef02924a4a266c371099a2934188831f063a027432286330bde1cc494f814927ed133636c8d13013a1084a2594db119e21b44388311063a4fcc0a4929a885f0524920437186e210bc97784252616108497e86450c664c7c350950b0f3a1e94990872b0ee60984970442fa5de108497e809d007e49040a492e106ef103c43b437195760cde01484210032109cadd83370246067c98e42e980520064bce4215849657da0fdc651263d0566212842728ea14f4945409d813a18cc2108019289a056413b829129a24bf20acc421084a0274a1b8159084618eca2686a10c661a4c36e82e9045e46ec2139443285e105c0fd92fd048e4d140ee8671042a513c376864f2a29085604e842108460ba48dd822f02b218eca2686330d261b7421294370d4207ec97e8247268a0854a17864500520dc43ce86bf128621bc3b7832d065e0bdc9d3437182b21914319872a83f700cc0fd421582b20ba41178421013a46ec21294370c6618ec9e88693049e1b7497e8033289a1a8414881fb8ca63b240fc41598842027410a92fd05d21a44322802902b24f441bb877306e206bca27885105ee195c9d3830d14b60b4416581fa82b3108404e821525fa00a400c834f04c24ffc21792172a420d3c0ac444b8ca65132217c421013a46ec01982e9045e108ca17805d084a50dc14780970166210441b8078842b0ba4210809d23761094a1b86330032093c12393d1268a09849ff94d12b1209dc1509217289a4dd401782151dd50ba6210809d237618cc00c82e9047e081c97e42e98842108c04e942f0c6618ec4e58b2f0d2e1a6427787a3105d07ee1178423084202748dd942f00ba093c1249175268a00cc33884cc813b02740fd8029003e0094320801905d227cc13892c085d3027417481af085e0f441ee83df149a2a0c4d08ac9019603b426d84fb0f422b0a217c1fb01960aca174c1fb08460274174822f085e1af4632930513ea032c22546bd85862882217c09d05d208bc211842f0dc6196435e91592bca4872371c1fb013a108c8bc930500ba25f498f442f813a10bc40c83a30dc6032c4fa46e3815e0b4456280c92dde2684bef8ac28da71094213930b0b464c5a35ec28f18c910be1bf81fb085e45e4174822f013a319413b86bc885f0dfc174822f03f602744c484170846109421386bd04ee032c2178c652f8a4c2c98b93050aea025c02e86e315791af60fd809d0052007c0128641003227cc13992c0885f09dc0658c6523d10ba60fd809d139657dc1a041fb885e0ba4319801929a2027452681fb018e1b4c4d0956f07922b220fdc2e90c660064a688277040e07ec225c09d0846109cbe28575157a03b44c48417084a13c455c844b0d7a473c8ac86e3012e4722371c03b016620fc4248825119e141c21946bd813a03b427e8ac509e22ae436384fb1586136c117897d0dc6075c08a81ae885f0ba4319801929a209dc103822f03f6027421291af282200d402e807d1072210c2178eeb242110be319801901965342174c6330032534413b8207045e07ecac482a1013a0ba48ac918923aa00ec199865121f10ba601a805d00fa20e4421897d24560ccc9c341fb813a18cc00c8423084a4714a2b803503f65024a68958904ee4874a3482cf812e19442c941fb8846471401a809d28d218cc00c94d104ee108c21294570c8a1a84a85879d0f4a4beca35409d8c8a18cc2108423084a109c0fd809d08ce00d4a2b946105d21b7459e82cf28120a5479b821f0a7a4a14b0786910e5d0b3e2118421167a027423381fb0c6600642118207059e091c9a542e9813a119c21184212f1a07ec319863b0d2e093c9ee82612812091c9a58b3d059f108c01a86330032534413b958905424874167937a84c30e8c20181af1036104204ec1fb05d2108c2108633084a47148e4809d085e00ec8ac87d9045e093c12391a123061dbc43a8873114e21f44a386bd2f1a2214ac48261287e0bf48d746bd8846108431980190dba1af459e4877880606ba04ec4252392109c8e781fb08461084319863b013a08bc34b95f90dba09dc59e887f1e6e583cada9166813b07ec04e82472bed20be4e8843f1399027621291c9084647140fd82e9084218cc00c91830ede21cc4a3809d0dba2cf432886bd8d421af413b94d0813b108c8e291830ede21cc43e8875114e21dc03081dd084a472421391cf084218cc20b863b00321a5cbc6824f234253441308885287e03d417e882f235e02741509188910b18cc00c94d104ee10948e4864500520bdc17c874706fe0d2cac581c7231220ce15180e484c3221450941fb85d2108c2109175106607ec1a0888b08ce460c3b7886f10c609841488b3c911707ec1a08421084645d432c8833084a515c446888b04aa4f7445089bc911b07ec211934b084a515c21091750cb220cc319863b0d261b7459e82910d423b24130488b8842108c8ba81fb21b2109ca30834110662cbc32280290c6618ec3b9877928d61bb4446830d063e4ebca0482f705f20dc41c886970dca52e20fdc8330842108c8ba86330c76109421381fb04924c9434b87730dba2cf4148887f08ce515c10f8f3690ff109421391cf2392373c8eb41fb8842108c8ba865910660ba4212888b08ce08fca2b93dd114221fc0fd978d10d2284c453888491430c5c18c82ff0622)) (q (ReplayFast.packedGroup 6 0x27420b84230352076c32c8041047a07e4431886b11a2218442388cd1dd607eca04921108c6038ca0b41fb8c8a18cc2108423084e10e40fd84630e62087a0fdc1fb088219a4222866d084e10e424185a10bee08840d084a90be2520c88091f3106214ec2d2906115e108863228633084e1cc416e41fb88464874254945c8353001423c837108464c14231931103f6085425481a923d1085619b92ee835300ec7e1843880731a8498f8005069e003c35081a90c42010411e81f910d6219c466894700720c6418b800508f210e411081f78c8a18cc316873105d2508a0d4c427291d00e60d480f5001a001411e80410c4207e443488a70072218c46886a90d4207f41a7800f08f21714212842716b2141c28584850bf607dc10a873517de2ba4478873b1512099c57941a9800a0104310823d03f2218c47e847910d2229c0d481f7007207f41a7800f013a085439a8bef05020da439b8a5285031cfc04889d0844317bc3d042158d4a1a9c35085c5013a250449f8957126a1ebc9a182150bd2296210ac09113b907de1a781f683fb0d3c3fc84092a7e06ba0fbc1af2ed6088cbc641a98bf217dc28d403987ee0fcc1b2400f87460dda002c1a9084e1084a2180050a12088423c92fd03ee076c2129437013a105ca2681490ca61a849e8821510c2218c33d4005844211e421092fd005200e4210837125fa51341108479035207dc20b8423285e1094a1b8427288600143508029001e025c14040058d42194c00680050a1a07f441b886308822344245403980720a06b8d9216801f076c1408443087e003c412890710c60f32140c1db09160a0447388e3088e21b441683cd879a146a140c00f11ce122a110c37108f21084211942f084a50dc213944325fa06a40fb8b5b04421d8a10ac421084650bc04e8671042a4d12110c6450c66105c21084270e5e1e8c2a48a53088a141441b41f7884207dc93d87630c5a0c743dd93fe83ef027421082e902924ffc18893d08353108497e809d0a1e06a417f830b0d7906a621092fd0896109c21094430a1e03d437a92fd03b61094a1b8423285e0dc420b81a916b607f443188fd0502145c2228447090221820d4c42103ee513c28782d7084650bc04e86330c761afc9e881a925fa4d148ef97db044107de21384212886143c16b92fd084a50dc211942f06e2027431984170c76195c186851924f61afc9e8882f03ee06a48ef482f884e1084a2182d7013a18cc31d8863110e16cc19781a926891afe0a4809c8a1f108497e842728861094a1b8423285e0dc420b93a70a1e513c28c882f06321afa417c421082e0dc4211942f084a50dc213944325fa4e9c287944f0a321bb432b81db0c8a00a417b82f913060dfc529844511024dd42108645274e00a417c838d27fe49ec04e86bf02920dda33dc23d03ed1466376865703b600f449580f310c621b447e85170a321114223885f09031204412450f884211e433d927b25fa2d6c1b88645005218cc2118425084e0bdc17c898311e220bcb97850f062e0dcc9e8450f884e10944788421288650dc211942f082e2954529850f088a513441bc1db0ca61a84b6a81fc905f108497e81db084e510c2129437084650bc23c8371082e1eec9ff944d063a194c3508a5514a607f428784452da919ee32280290c6600648038730844301843388221065a0cbca5a93a688f319ec1b8809d0842108c212842708f24bf498593052b76118c98880e323d21f1e01d80970166212446781fb2f591866212842715ba1f1c36c85bb15ce1f6c30c87b688f319ec1b8809d00e618cc31d84230122210441b86970d32205cb7795d12a7e1e8c0d78851108614d442a89d5139a20bc26e81d7101a11e242ac35d16b1210e211842710865182428c4232ba21084a178843847a20ba420c3710aeb108c213809d028615d40a480910c8a00a4319863b0d2e1a64ae8877306e61d8c17b8a5115b6461456548378c66108431d8425084e4f449f294b700821a5c36e8f3727e919ee1b8809d0842108c212931d2896519ca3d86590082118ca4380e32452025c0598849108e233c435843903f21bdc11e814927e518b632286330e621d8a277d30913c905fe0bf862c899b5dac0d74371899a0e8c1b88645005218cc32084210c76109442088371e8e0f6c1f183e123c217bc17c89e517be27f40d784ef05fe19ecc0148378c8a18cc3988fed106e299c5288a590ec6174c1748720906f027441b814910a9210632280290c66006409188410e622152420c0190052048c42a84cd013a108421287bb096a038c25648378c8a00a42108425106e0c6417f93bf28fa513c17c94db06fe0e34462887b271120de32280290842109441c93d105f2536c1bf838d118a538441b4839a7260c349fb4837a7ca562c9b544cd86e2108426693ff29b6233c464886d128e20dc212941108424ffc32286330e621e74a739420906f508c21093ff10e2027418c892b0fb34f140a49270899b0dc42668a4d06220c7435f94db1192251c3d0831d063e1f6240dc7732e5d1f6632280290c6600640918731253d1e860148019084a1e74091928b29ce4a72371c0cb09691afe04e84210d7b4f440a4927a89df109421393bd2776168c9da44cd86e20274210842509de1334a1b94db119e21b44388311063a4f940a4928a89df027421084272886) (q (ReplayFast.packedGroup 6 0x516c23891c28aeb108421286e28ab7038ca5e454989ba138c56a451b900a5e0a19bc423084e1cdc19b451987a60562282c50509c62c2a28bc36d0a15143e1de835f1249142e32280290a151436212842712765bec3c083708a171034b0c840e832f108c21387370e72065a284c425084e24ecb7d8781143623c4518450785860b4451c44418c8a18cc320863b17c21104502450589b613743798ad8891702440a844858d9e2192241c4232ba2361a240c47906ee06dc1b4906088f3108c21387370e721ff2225c5f90bee2ba2223c4fb247d111621184250da9110e211842714de260c566444193c20fe4364893f0e6e1ce44f4438791e22a521b3c805036e108c213875f2eb20cde39c86d685d3108c2138a17130628b2170c423084e1cdc39c87d285bb06dc0028039258106de2be81a9036d099eab881ae836f0b742be81b705c25b84570826706cd0b86174836685bb0e1c1b342678b022b0a0dbc2dd05c20cdc0db826713ee5dac32286330c8218ec065869130ca2f7a0dbc267070e06da19bc26705c227dc0db83370b0a2b14266842f859628821e6c423084a136c2708b4b15710cde17083cc85d30ba4563858315750ba62c4920e85c30b8421782dc85c3099c0db82dd015e17142be82e105d217745fe85e915f606bc5868ae502c6074c19d83c31b350b8613382e1036d0a064d5965b151906de14081b7035e5dac4fb4281836e06bc64c82dc836f0a0452982dd085e0b7405785c50afa2bc4403835f036e3d1c2ef89a7193a2ba20dbcaf105ba02bc2e28af3036e0cdc4d341b7877a1c441af8807084a109c0e98961036e056c0b1877f0b862ba216fc2df0a8e14bc9f8442f895247ca1fbc633003220842088375040d0f3657086fb15850e1e2c2857f15750b765be82dc86ef0fe451a437195ee23c454643698d9228d216ec37106d2156c2be86330c7627dc34b837b05b90da61b883770b0216241b48ae486ef2aec2c18369158d0dc6133836786ce2bb456d8abd0b1e2bc41b4c4fb23e50d9e56d858b15790d1e42c8d14866f2b6c578858d0bd62bb2174c5eb13610b862c1858915750b760488fca85032b6c37d8abc84cf15f40d4425f8d922b5210ec23f2a3d07ee54488f115d107ce0e98163031907c63c088010f5906a621184270f51065e521898314a5047601c842103f607c408e819725c24f4432c804104cd065e528809d0292108421382dd0dee14e42a79442823b04740cb809d035207c452841a982921d8a0cbc1f103f600e4210842725c24f449f793f70cb2010437a853b0e3e56b44ac88cd2f5a065a08ec1fb03e604740d482e9278906a601c92e1051a001208ec1f3084e10840fd838724d64fbc07a803925c24f4432c842327ba07c4ae5811d08c608bc0d493ea83e707c43b9807483e307ec16b86450c660874182830b061a0a040f881f305d21eec12f926a83e7027441c8149253d07c610e830b000a07cc0f881fb05ba1afc133c421084a109c9e893ef27ca4fcca5b826685bb1084212842724f64a2c949929b0b4614d430c42818fb20272133c2e1211d08760fd82d700720274970821d25de05249d9421d807207ec970809d043a099c990830f085d099e32286330f76097e3b9872a843b00e419b8427262e10949858421043a4bf20fdc0390842109421381fb05fa0c0417f92ef24824bf49859317066e0ba410ed31d0da6423c81f931e83f700e40fd821d044308f411b92ae843b07ec11795f6842b1964be141fb8072001413b80250c82109c13381fb06ce09c445288870b664c5c13c938283f7099c10a82d7000a027416181fb0442097a0fdc0390846109c10e931703f64c1210ec65900820874be1425f8072109c95793550cb216cc12f97c284cf0cb41978039000a09dc0128641295a09c495782792655085604e8421042a0cb419793450496192210ac421042a109ca218423285e0b5c04e85b31112535c3b793450443092c4ed95c3138508562108039047a4bf20fec747068d07ee2d9888929ae1dba01cc633003200e410341f786ae285a0acc16d0731001600286330032081c002803984a20272002c371000a00e40ac8197813a108c0cb857527ba4814231950c832f0274211930523d2118c071931082b300e40028371013a18cc31d81f708c6065c970931104a605620cbc371000a07dc2318039013a10940cb947127ca094c0d44197800a19641b881f708c600ec01c8479013a001c04b80b31092233cbd681fb029241b49f580e1032d07ee01c83710842109c2ba838683ef001401d8423084a515c04b80b3000a108c982865900724f742139461013a21244678ff902924a120d4c6330c76056627e869680730d3c0078159007206a43118159000a11e42138041047a07e44358847119a07dc3ce81fd28421eeca4d86ed291d07de31180050872001423c83710846109c0fb946108c6520c2548eeb244907de37681f682b3001423c84252616504432c8041047a07e443588cd08720ba40ac4039869e003c002803903f6088410a87c68443001401d8659047a3c1c0fc41fb800a11e41b882210cb201040fd422188464c148f4846309524c420fdc79d000a11e41b881fb29ce541c0fe41fb884651a423181fa83fb0014a738439129a0854436823d03f107eea4484a9245500e601c81fd069e003c002847906e2) (ReplayFast.packedGroup 6 0x5740938423084e0cdc0af87351abd057e0af85f50e1e1fec3c183f5036e41820afc3ed035e1c3c2e287fb0f0606dc2118425084e1b14223815f0926136426d81c70c0e15ec498892f0fba258c4ab8c4d0f5a0d3c1d1841082bf057c12f8a24888f0fb40d785c50f06111c1d19660888f207c38787fb036e1eb44ba8963189a0d3ca9f43ed8f06075c2e04337824e05741748a7702d629620ddc2e9024e05740db833703762bb423c8af714ee0e140d884548377049c0ae82e9066e06ec539816b14a50cde225815d024e1fec3c183f5036e0cda174c15d024e1fec3c183f5036e108c213898308960ba419bc26715c22b7456d8167088a2b2c19b893f06d31b3c5144337926a246445b860b0c0e58c40d684bb0ac90ba621184271306112c0ae81270ff61e0c322863300aa1ca41fa84250e1e0ba4576847915ee115428188b728f2519449f84bf06d22b4c2cb8b0085d3049c0ae870f0846109c4c1832d0ff61e0c0dd8ae902ce0cdc1da87ad12de22ac6bc82e8866f06dc2cf80048377112c093815d23ca06ec1d88a548377479439b870f0ff61e0c3d6896f2df6111451886cf159d049e02a805f136a1c9c02a805f136a049c7f68b06824f015457e85f700be26d4093815d066e2b9c1fa88050b8e0fb4496893b037629021f6c805036e181c2828ac8824f1094213877f0f123b9c57e405f80be01540ae8127160e07540db880515ce0fb4305892f2a8a4aec533433b9306167a0ddc6cf0d922b642cb8b0a824f057402a805f15ce0fb40b084470676200c4038b0b035e1d242ee8afd082e06dc0dd81270c3629f2223c425084e1dfc3c48bc715f90cee0ae83f500aa017c57383ed066e108c2128427088e2b642cb84ed2ef62904585849308962bf4364833b15e5111e0ae805500be2b9c1f68337088e2c2c3a485dd15fa29042fd83f50d9e24fc45b8480888f17ec0ae83f500aa017c57383ed066e1b1c49f88b7088e177457e848192e6105e4188af287db17142ea8447160d017e0be805f0b8a111c3db405f876e05743fd878300aa0dfc0db86450052017c133940705f229443d684cb12ea29c44b1875f06be10340d7405f8c8a18cc02a87290f0605743fd83b70e1e4d4c3d6897512c606dc22b817d06fe007c210863b084e105cae283e907da017c2859595045a26fc51a405f836e0d3c02f441782fa162202ac73b00a9104e5098a43041a26f219dcd4512e50a0627c978c84cf0574211842708250156bc6805509f206fe21084250bd212b202ac15d037e099c57b805513fa09ce210842501962dc202ac805036e108421284fd16e2212c25680af135217140b083b300a9099e0df84fd02ba099c23c87890bee20441bf83f50842109425684b10b8a17bc0578273100e0a04429963d127509ce0d78667011a1302133c267109606dc0ae89a50b96130c6458a5084cf0dfc3228633004a19042108423084a109c2e382670bde12d406782730676358439795cc867706dc0028039270a4c74142949684cf171c0ae88050b2e1e242fb83f5036e099c17089a313261b3c49d892d0c0e13744d042678b8e07540db815d0a3624bcaa292bb23ca165c509815d100a0fd40db826708861b3c0cb878684cf06dc40283f50e721e1c3678a4e837f05743f3826715c62c0457c81bf14721b3c2228ad4837f108c21391e515de260c53d87390f1217d42e383f5036e1e1c49d89af125a06fa133c7e706762b7457b81b704ce26a40ea85d52ba624bcaa292bb14a9099e2f7826705a215d44fe433b8f120cec2fb87e702ba2b84240871514b10e1628195e88677111419d86c70d92289219dc7e702ba108c213833b070a104e39b87390cdd0e161fa81b70f0e212c4d2433b8fce0cec27087890bee0fd40ae81b70b8e181c496892f1276551439a83850f2e0b840ea92bb032d0e160db8423084e358404e80050072156a19dc4450f1217dc1fa815d036e2b2c8f285c708861ce449d8787125a268c0dfc60709b61e5a0afc6c70d9e28e20aeca3d06762c0c2fa8385125a05743f38b090f26105c0df893b0e6a06dc2118427058a057a0dfc15d161228f40df82cb035d06fe0df8afb0f122a443c084131619105e1fc8a3c870b0cec5818ae5037e2bec2e3815d0fce2c240db860709c2111456b41bf837e1c9c4d841bf95ca0cec581873b161a109c21288f115221e0c1fa815d16121e4c3f385f5036e108c0ea95d3076e24b45b5893b0d6e1cd40afcd610009057619d8b0315ca262c0db8417084a109c36e81bf11e21cec5488b0d0f061ffc27985e513620754ae983b702c224b45b5815d070a22ac366815e89e70cec58181bf0e762c3457285d30c8a18cc3948427084a06dc21185bb0de21c820dfc6df15f6191431985550bde1cbc4d8816306762c0c0ea8ae50b8e165c56b81b70b121d8c03a81110b4a214caa2891d125e574c30487c9037e24dc25d84f28b4b20442118427031a0e8c37887be8b1300a400c81228aab0cec2f88421084a03245b8433baf1a1d242f485dd15f620c419d8af089e7108421192870a7649da19dd78d1e6626c45728b0d0bb21914319872909f213cc56b84210846109c281833b124224342aa8589158e10fca328553285916262118425084e4a2494784bb25051556bc684f909e62b5c40e8ae5036e108c213810b0aaa1874563814b087e)))) (q (q (ReplayFast.packedGroup 6 0x49c49c88c11262258ca0380550c8a00a421284270a1e06bc0d082f7035229a44788a752d461aec4cb41a98e720d5462641a1836e0574007801d02be174c09389391182143c0d786450052109421381a111e221120d0c1b702ba003c00e815f0ba6049c49c88c10a1e06bc49789571262258c49a892d280e201408285fb03421f3c3e887d50f0214240d48c4d06c2274a0d4c36d2c8a142c57c82c513f906861b687ad07460f1c208881f0a2e11020afd4070c0a007400786450c661ca402a815d036e108c2128427152a23c457e85c7024e24c44b1836714ce0d541af836114fa06bc4ee8983022a2bcc1e985030be2524a082c01d02ba041438782fa820b057c0824039836e001401c829b26410416082801d001e01540ae81b7084a109c56c8a8515a623c42e98127159e24c4496891512c624740d084430e6e140c2b181b32c2d06863fd81b70e721d6a082c10502bf165cbc641058502007400786450c661ca402a815d084a109c56c8a850e1e23c4a428acf0a0620c456640b1803a003c32286330e5201540ae84271592097c3879484803b00742228aca803b2aec0078ae701620da400e8427084a015454388f115ba1e042fb815d0ff6099c0db893f123223bc0dc883115b502c600e8ae7084e109402a8a8711e22b743c085f702ba1fec133800f036e2b842e48127125a0da449d401d87f228a2007c05502ba06dc2108425084e136c0078a8715ce23c43fd8add003a2b8405889a50be212bc05780cb2d9a0f2c4fc40b1884a136c21080c909610076418800f15ce136c21184251fda269400e8b4b1595007600e8abb15b6109c2128055150e23c456e878102ba1fec13381b7087e137c5718a2907f21b3c49f893b10b2246445c8565020a06b453880b10c3606ba058c427084a015454388f115ba058c2e8815d0786465c0f9818f069e0d8c08580af2c96273a007c6450c661ca402a81bb0342057c00780b108c60b52058c53d00aa06dc2108423084e087c943814b1062471c238825e801f02c40078055084a109c2f885a111e22a342228a8509ba20620afc1a10162003c0af84db0c8a18cc3948055084610942139465097606a42f888f116962a120d4c15d03521fec0dd8423034219143198729084e5194231815f0976448400784db00aa109441888191572268455e84d10e6e1b146ab41a98376108c0d086450c661ca421382e928c906860dd86450c661ca40ae81b70842108c213870f0a76154c564846308e2087c941814b238502c6a03800f0376191431987290162118c0d08337084e06a4a49433780aa109421387c10f6e0e1a0d4c4db0376057c32286330e5202c425d8463034206dc29a872108461094213859f09262ae20d0c6450c661ca402a8427106206845648819249e2af20d0c15d0e1e2b22058c423084e02c42a6853b28c502c6211842728ca14d4a36400f8fae501c0dd86450c661ca40d480b10216109c0db949109b61084212833723a6053c2de84b1084e0684007941e866f108c213946508c60174a4a8651296102c60dd84230c8a18cc39484270352519423181b7292205f40af9299033a489c04b803b0296474c02e80b0835317942f581bb02be191431987290a7a0fb419b85030702165c2118acd03522ae42318471250e052c8e343ed89b61084211842509764a1c0ce84b08377501c32286330e5210840dd87d7084a136c21195a9286a18ec2f583810b2e2ae42358699012246fa1c0c44515a6152455c41bb82be136c32286330e5205742108423084a109c0dd838107da105c38789b50ec2173ca2294310a0612ec579849315b1105e210842728a251242d189a90bb21d821f6c6450c661ca402a815d08422a54545870f0b9a51421c0c6450c661ca402a815d0842108c212842711e223dc54a8a850e1e56a20ddc15f0c8a18cc394815d0842108c21381bb289250b438784bb05f7111456c41bb89b61914319872900aa10842118425084e06ecad482fb0be223c42228a8485f7108432286330e5206ec21284db084656a42ee883105f6140c19bc445159d0bee210842509b6108cad48445159906ee02a815d084a109c3878a9511e22bf42f88503082d057e32286330e521084212815f280e50ea0afc6450c661ca421294070376109ca3c853502be14f4946819f282a06dca3e814d001e4f9a0ddc15d0846109421381bb0e1e14eca2a82e988c62b220ddc1bb0c8a18cc394805508461094213947928b214d4231815f0be20b56418825f957a140c40c41bb8c8a18cc394805502ba108c21284270b4223c454a870f28b2118c40c415f88421094213943928ee14eca3f4127900a181a02fc1b7084a51cca3f861128f9015602a8fed02bd0156093815d00be269438786450c660154394837f0052108400c842702460be44ca83b10f96571420683e882bf049c02f805506fe0574322802902be26ac4d283ed035e0be44ca840d0f95057e093815f0db206ec5708af70b9a0cda0ddc15f0db2049c0ae81bb15ba17241748a7102d629420ddc6d902ba049c3fd87830c8a18cc02a872906fe06dc01480250c82108421284270e1e174cae782e905f609d49e0938b0702509c3d6819b12ee12bc49a82d482bf17140ae81270ff61e0c1fa81b702be099c57085f5088a2b2c51486cf127e24d430384dd1575057e2e285e50376) (ReplayFast.packedGroup 6 0x494a0d0d76b14761c44507418383d2079c28c89910c8e18d450781a12bc60e6c51f87db079210440d781b703060de4395418383d2078c0c192f4836f28fc0d78991141e0f2432381e30c6a07940a480b706ea1cac4dc934125ea08d48d941af941e1c441bc8a3a83430f444ef83d5147e283c0f481e70a322644323802703c618d400b8a270e62048c088871724a1003e0bc800e8243001409096292dc602ec0734197800a065c04296672aa64d420cbc00501da03ac06b955283170bac1d0415f8cf2092cadc415d8ace5a12094c39d07321ac4aad412781b23f4a08ec43b2e8504167278b7b0ba2392202ad24b294210543924029965e0154014846f08ca470204ec0050f2a1e64a53405f861a510202ac029236a11a48db402988da11d4239942a804b173c2ec85d51d29003e0f481e70f360e82002c05f000a0b4c0934005800a003c01281af2dba26f2012c05f0596001450940198caa10da002c00500be003c16884cc800b003c0db8005005200642ce805500bd00660128029036e0014082809d0032003c0a5814f0ee2297c9f641058032003c210877b0342119c9e64029823a041409486450052109c21288f105f216842e2805f0032003c0db8abd1032177456183cd24b224c444f818b2b8629b2094c1b7000a003c2ce8ac3023a00940db800500be2af455f8abb0a060f3400c800f084e1dec9f4411d8e12003a082d23f004b06dc002800f0b3a06dc002810515c2003c21386f90032003c2108427004a053c0a5815e804b2b0c007811d06f6009208ec05f0dba1f32012c0190c8a18cc2108423004a140c57b873b160e1cc438b8c80820b049c26d805f003206dcc0182cb077a0eec1d28105148215d42f78992820b13bc50695a513d9017e094800f00be5b740d7405f82ba047402f81290032003c0db8425084e296c141859d06f602445808ae3004a4e048be8b0b11e204148f0885a82bb003c3488128823b04a40ae800e80bf017c322802905ee003c3aa81b7023a04a400c837b272504a602f81290f9a003c0db8423084e57440dd81af058e288450b8a25032e28d40eb880d09ba183c498891505061cf451641bbaed6003a0cbc209001d02760db809d0032003c21084230ef646640cb919a8253017c4ec89c31376272c21195d1139a1b3c00781b7084e0a0c10489d1025227520dcc6cf025106ce40b8b8283530a94a4541a18032108421193cb08e24f620cbc4632339017e007816500be1a44afb405f80be003c0b286330c76092c34b415f8ee216f2082c019036e108c21298032a72136c2a485c511ed017e00795c306e6108c21389830c8a00a42128ac5004a45f447882f8804b00642108423084e4f6c9e78467233d007e39f83848033003c2668409080e1004082800f036e109c00c84831b0e0a0c104801f13a227344ea84851375007e00c95f7001e059416381f68033006400786910a0e009200cc091001e109c141834f04c204143228029003e0064211842500be284c5168a2906a2285c1ff95c3025e493417c812312fe23c41eb978514620e24512405f801e06dc13b80050b3a109c1418409080e0d3c0828029003e0064165805f06a2057c5808aef14f612141ff95c3025e493456a812312fe5e120afc691001d041600781052dba06bc0af842f1589057e0078691020905763488ac4824f13340074105801e272cafb816514da0d4c52640b189f6280202fc1b70846293452d8a5914a6284cae88485149d0156211842509b6137c2718b4b15a5009650282cb13c100763b7825d0429003ebc6801d004a1904211842709fa09cc00787ed1ac209c416e400f89ce003a01cc4fd09cd00760078281037d003e0938039160e0a0401c8427084a015454a88f115fa007402f8af30a0604140078423016210fca2d405f8072049c4188b068073007402a815f02ba176402f803902be057400e85d91fda26a20aec03902be00740ae870f001e19143198729034220c40cb403982ba06dc32286330e52003c00e870f02be173401c8c9a82bf00e400e815d0e1e1fec09381050bf61914319872900aa108c2128427151a0ddc23c88f115ee1eaca37896f0a1a12fca404039824e007402a8425084e00e42e68371007217143a4978c80bf109421388f10bc2266a01cc0390c8a18cc394800f003a0574387815f034220c40cb878100bd065e0828055032e10fc40c4197884a109c0fd405f82be06dc32286330e52003c00e815d0e1e06a402f8105034212fc3fd85fb0f5a25bc0cb893a835344d489f86112211065e00e800f0c8a18cc394815d036e00a42108019084e3fb40cb812305c21d8cae781110c224a420d0c1b70842108c213821f28da1844a2f415f803a057438787fb024e04142fd8055084a109c546837708f223c457b87810f5a25bc28686cf146900e600e815d0e1e191431987290072057c09383a3034206bc1de8a588343049c213815d08f20ddc3fd81050bf600740db8423146a1b3c286895f189a0d3c20887dd1ac1057e32286330e5200740ae870f0072057c1d18029003e108431d8427034206bc116957307ee0dd40a682f7249216fc209415f82be0e8c0d09677035d06861de83c31fda26520afc423084e0cea093c1a1036e0574007801d02be174c093893112c6501c402875b032e05720d0c1b702ba003c00e815f0ba6)) (q (ReplayFast.packedGroup 6 0x599a133c0052dbd098600296e284bf0014b14425d800a554a12cc0052bb90916002880e843f0014aa14133800a04ca10dc005299507f600294cc8057001401541f7800a192a0f9c28f0522486202fc03d0dde017a0f6c82b2ea905fe200817e83cb0e8c2df40db8c8e036a0dcc5850371062e0b8818a837b01043cf41b7901a32520d4c7030bcd0686081838e831f0914a5f418d901a35720accfdd204d04de05181a8824b137434e410f83aa183206dc74b026d02de0f48910804f16142424023816e009c408810f2a7a17bc01186432546032424b84b2804f043c01380db02b2280a06dc10f0192068408780c901b6136c08780b70bde5eacb7540db9866036c0928159821e02dc0079571059627ba092c00f058a036e08780c9186607a40f380b72bc6049427e956f01b50496619810f03d2079c05b95e3024a4ae40ac89eb03da27ba0acc1e303ce06dcaa591f6824b003c0f38a03151e09640db91f6821f043c53080b6821f30cc087812504f609e412e4125801e043c15b81e903ce02dcaf181e303ca27ac4ff85f52ade27bcbd3818d101a086c1c1809104aa0dbc1bd89e713c6228c503410f816e55bc0fb810f03c6079c09282ab13fd0496619810f02b217d40f481e7016e578c00783f903c607944f7898d031a075c406816126524d8415c8125037a22fc205834f04bd04960f481e5024a0cd44f3836f0689056608781e903ce02dcaf18c3313d5043e0f481e7016e578c0ac81f3021e29fa0acc1e703c6063c1d9815883e755bc05b418f801e063c16289ac831f003cb3082c31339043e161800e821b128c14440b783ce02dc08681e303ca07f405b810d03c6079c087815995464ada087c2b5001d02de0c7810d04ee02dc0f481e707820f2c08781591339063e086800f016e0b0c55a410d816e07a40f3810d1866282c0f9818f07860e640b6898c83e707cc619826106f6191c31a89e30e56099c10f426184c207ca12ec00f03c607940f3825c843f003c0f281e7043d099e10d800f03c607940f3830d04bb4adc15a92a8821b07cc086826106f60972130c1e303ca097e048825484bb02dc5238ab5001e191c31a81e503ce2ac43958711043f4d0415a93728437003c0f481e503ce4d8415a932e821b02dc4f7821b016e27bc55a810d133a0f24523418f831e27ba10dc0271365083e25c820f1c3a2ab2107c2c7001d07ee01d8b5e83ef30cc0ec41f383c602dc0f382ab03b35e9c00740b783d2079c619811503f626dc0ec839b0fb602da0eccc3303f6003c0f98115136e08340f481e513d607644f182d9265d07ceb308c3303e607da0fdc1fb022a5984619800f13ae0b0450141fda6524aa4142933e83f70b1400741f7801e29e416289e683e707a40f28510816f003c32381e903c618d40f28a0b016e1044503872b13c60db438889e7041a4cc49a08305256507c631a863d0d2d07b61d289e283b307644f18a45076a298a0ecc1d907620f1c4f541d994160eb454941bf8262530a0dbc1e303ce0a1c14c92be836341ac1f241af81920f920c7c3ab13d506360c6898d075227aa0c6c3a7077e2662087c9ef156a0ed453f40db94062ab41d38a8e810f078c31a81e50c7a1a5c3bd8254802f06c44b9400f801e060c4ef8017143a0b3416889b9146e13f44bc400f81b606dc0c180170192043c043800f07d5043e06d818d002e28745308a33101a043caa288bb035e102a087c183019229845198991015e06dc0c68017037d036e00b8a1d03ae074c5198fed1321021e51f8a2f0f0217dc00b8a1d100202bc0db818d0306277c1f981e903c607640f380db0d6a1ae435b8a37019226441f581630ba2043c1bf818f010e0b3413f829110ae214caa289b9256a4b0c4b1891d11761a442519617081628ec1448eb70eb21d5c51186cb18d5036e00b8a1d100202bc0c680db019226420dfd761145e003c1f241b7831a060c4ef81e7036e06ee13c8aa2836f078c0f381b5836a4bca0d0c1e303ce34620c6c18313be005c50e83b9141d060e0658a96821f005c50e81d3021e22ec4ab88bf116e216445e889f03420f0c0f281630ba21e040c1959d031a16a451d830f0a0205941418a152d3628aa0d7ca0f0343005c50e81e506be0d4451d81651429060e2e881f0821f005c50e83bd03d207944b8834f06a2576c50a410d83d2079c1eb8158804f031c154401783d2079400b85111429005ebb58027030628640f481e303ce28ec00b8a0f05b205ac1aa938f26be4b2451f83df272a0a144ef40179476009c00b818314320d3c1ba8a0f137205ac51f810d146e199c4ef81ed064d043636e821a802f005c013c1831432283c1d783b1004e28fa00bca0f021a28fc3888a3b06f2283c0868a3f0e2228ec00b89910e16060c50c81e903c607940fe9397142a0f7416c89df044628dc35b939506324b52086c017004f55c44c84017834228fc40a953f004e068451f8a0f002e060c50c836d06ea28544dc82d9021a07b44ef8667043504360f481e303ca48cc9528149047245ba013c0171476068451f8a0f0e261c340c18a19130e07a40f181e503ce042c0868323021e0c3c18d92cb252a4a9496483df06da0dd44ef8a15041e26e200bc1e903c6283c00b8323061e0c6c1bc92c8802f283c0be8183143207a401381e303ca005c091837902ca285416c92330632) (q (ReplayFast.packedGroup 6 0x3ec20accfff1f25033e15a835a819b0a448994025867e059c01280cf075a072c0488156804b0cfc32d8159004a17143f487e10ee61cbc31f87c3019a171480f83b1054a12d2066c0cf075a0cfc32d87732d1a03341ba87e9004a1f842e287c3039e07141d08fad07c90ec62e2901f2ab612d2067c3b1045e033c19f87e10d361dcca9f82ba876313f42904159839605641d881532e320cfa1d6c0cf019a17f42ff83ac876b17f4300811d18690ec67ee833e82b3056419f43ad963a30c42e58c2e819f0cfc2fe8601019e14e429683ad0ada1984b868f76875f40e481e84bb206d0eb606785350a5a42cc0b3833e819f0cfc7bc83ad215a153c2a08f71019e444a1d6c33f1ef219841d6970d1ee10eb619f8f7902b215121cdc05302450cfe01285c50fd21f843de4025819a009419f8b8a804b17f42ff80250736171c2e68b94873717fc2fe80251722174c5c7433f819a17f42ff833f170e2e2219fc5fd0bfe175c2e88e7a85f7197cac440cd8b8a0714066960085b318042ff80ef01e6149489342138dd61bb437795b72081033606683af033609dc92d82130b8a47ac80f970d0969084e2e2865d096a407c8f541eb9e5a0a3c7db41678ee25782067cf6d2bc21dc4b9191270a9a42b2066c2d902ce084c2e681eb0b8a1fa43f085fd038a069406680cf19d60ec43de8f791ee2153cb2a90ac85b307ac0b383af039e072c2fe87ef1eda0b641f183e1076231e465582fb20d20d441ae8c8917560d2c12597be85f717f43008cdd05f633a43b9877b224e150c88942fb8b060cfa16ccf6d075e066c0b382130b9a07ac2fe8ceb075a36fc1ee82d920d20bec19fc14d22250bee30085fd1d1e160c2a182fb1d310b662fe8e2b039e0d746d28c4a842707ac0b383af0b8a073c2fe81c50bfe338c06795a107ba0f8c0d28db91c3e084c1ae8da51885084e2ff85fd1b723a5438b8f6d04260b64296906905f71dcc89342d9839e072c0e282d90e861dc483c42d98bfe17f46dc8df506e60534b558de505b24112109c5fd0c0217fca52872d20f2053489d41eb82ce0ebc2ff85d30b8e084c17d81eb067e33941ee8e24867f0f8c1f08ca885f718042ff8e8907c6336a109cdbb07c631da0f5c1670b8e0ebc0f583e30bfe180c662880d03ae317c0138cb883d7059c2bf85c70ba60ebc1d181cf0bfe339406781eb30060d746d28c4483d7073c26d959a82cf0ebc2ff816719a20f740f58e0e83df075c2c3873705f507ae2fe85ff1cf6180473986031cae20340eb8d49004e38e20b3c3af074617140e785fd038a059c0f581ef19b2033cad083dd034a37c46d78e1704260d746d28c368427385c3008e791b5e20343c481d7067e37840e587ef124a22e4455953705ae0d241a695c30736161c74141ef8b8a0714b0083af07c60e8c1f08ca50c02333c63985fd02ce07ac40683db192e1e240eb833f190e17143f481cb0fc21fbc08581ef0692421c3de41ef8c02333c639880d0f12075c19f8c87069e249445e88b912c622aca9b837306de335ca7585872eb20c341d441eb99a60f8c7404167875e0e8c0be85c50bfa18040e285f30c061e742e4878119a6396473a80cf2b420f740d28def1b5238440858f6d07ea059c40083b503d6377c109820b2bf607bc1e4839b06860f541ef966d222a0c341e690ae87bf157425d855f097a35142d643c987ea072c2f987ef20d20d24acb82d7097a1584b6b953683df0f2430086032bf6082c7b685fd1b520f7c8698f4f219e168c86582492cda407c24c8c31222a403c84e90e303de41c21efc6010bfa39d43018e59087e38ea1ead0410aba40da109c1cb0bfa1fbc1a682d72a6e22bc44a821302ca39fa1cdc3432cda05347db839b079b1dcc39643c98c0217f473a86031cb2072c3f7834b041638ec21f9596876b17f40e7835d1b4a30c21d8c5fd0c0217fc66e8ce30a06334a1d7c5c5038a5baa1d6c5fd0c0217fc7478e950a063a0219fc73f06a20b6419f840a8757449c186904087370e6c89d43a99f6e446c7a043a59ea21dec7bb439b861a41121ccd04d061e452a1c7d12706463ec21c4c3891f0e3d041868f4c87135d4c828830b1f8d0e1e37686ef215a3ffc81a438586e6059433c964129650e0eb46816529690e0601f843286ef196c40d43718f1e609a1b4c773011d0d9e0e581cf00e10d5610d8152867717940b79600866f364c6cb857f1b2101b603693b88653180c2ff85fd184230e461d81632bce30520bbc0ad0d6609c20b6c16d1fda30ea0b6c33b17ae55c4602816d069e0d445f5812f02ca19e4b2096fe82db5d04a648c3906762f5cab88c050e16042c2f78177117a22540b6832905ae3c0cae18bf7066e2faa19dd571180a075c3029741299230e4b078c3f185a04745eb85c706be3f84a9c893907460ee44608ba702ee06741594337892a5ab219ad2f5061e4b2a0bbc92502db0e8c1dc83a5174e2fdc0b68176823303240d1400b851e00cc7838b18800300040058118864f217422842bf8c7a18d434c41218d9e0afa08fccf71afa35fc6b4852b1b0500de01b97f72399007e08f8120802f005c00f42fb86be25b4b7e4005800a1472050c00501410ba600285da85c3001427542dd800a59aa16ac00523e90ae60028740856f0014b1042a9800a5d9a143c00519250a0e002976e85030014bc74273800a) (ReplayFast.packedGroup 6 0x114184816704570ad47c341e38ee657840e581e32cda09340a941e38ee63d047db81491d7617f4300856f1aca11b47d340f585ae01140e580f502160c3c0f190552e0e425c126877502a5078e07a830b061e0b5c02281cf039607143f781e3069241e47cb8f790cc641a40b387430a660b947e882470456004410342e5808a297c7638f7920d215bc82f846d0845078e07a830f02160b5c0f18a5f0cbe093c9ac935b2b12560c1038277002210ec18082e51e750c06012849d03960b8c0a942e58216111c1cc9025218a3bd414f8651012a164a0f1c10b05ae009424e83890f761dcc32d872b05ca009424e82e32dd103d616b8045004a127408e80f51ea2078c98d838885cb094c33941e3839e297c32f830081eb07840228f6d03c60b948348f97083e03d452f865f24b6112c7639589054241cc7e88f0d200a016c017809506c32f7408942e5808a009424e901503c60ad4b36824105ca59b47b68fb10a62052475d82fd1f42478c46288fd2ea20ca62b78fa685fb009424e81cf01cf129407342e5804a1274b36814905ca12ac7d042e59d763db47d8853108e600d48f188c5119e23f441e9751222a082c02d83db00fd0ad683c966d1f8d078e1868025093a40540cf804520f2053489d82d71eda0eac2fe85ff0292104c15a8f3b0be2009424e90150f3a452c14e8653004a127417290c5094a127c2b7910d21fa078c87442e58a5e11ccac78e45118a109485742b5804a127480a814d2276452c012849d052208fc2558513218909ae0a48eba848301141d4411d808a41547ab811d07ba59b47cd411d9eae011482a814d211a59b43b98f9b0292424c7658653052200cc11f81f9023a21ac124883b1faa016c03f846d0ade42020f1c4bb101504762fe8601076a04741728c48808b078c0228a5f0841078e022865f14be073c120820b04d60ad417e8303062a0c040f14269804a239424e41e3869e01443f781cb0696297c0f187e9038a09a481742fd869e011432f82b500a209ac3f781cb0482082c1a58a5f03c61fa40e28329212e0bf4828826981f65aac1cf8269005615bc1b34329839e0c06ac480e4856b0d3c0e5844100890a7e77a90c508ce43a2135c34f0396011432f8a5f2cbe0542120c045004a1274120831b06060c54135844b1f9a23947ea426b8cbe08ec7a24241808a197c7fe823b848e19e41038011045105b6012849d2af61cbc37e902e808b05b402281670476105a022c16d0cb60114117834f03961fbc24183492d1a1dc41c2423b8afa05b41a781cb0cb605540b68045045e0d3c0e587ef09060d241c2968c82db0d3c3f0953f092605b41a7804506ba0d843f787e102961df424085fd0c02386c5048e2882db124c13580fb008a0d84012849d04823f1c75d831504763e6c0cf8025093a17f42ff85f102461e740168053080205b2120c31904823bd20b6cf6d1f623f1c7d082b50a7657fa022c025093a0c040b684931eda09ac07d829f1f623f1c88a83151f36067c022814b02463aec016805300ba3e84200807f0a76555a022c16d0926009424e829f1f8e0c547cd819f04d603ec1a78044853f05b4249826b01f6009424e8301069e0c6418890af212e067c14f80458396011214fc025093a067c0a5971b02463bd48a58f3b00a60a74862846718c909ae213842f20a105b60b3834f0396569c180834f0fde072c242834b0cf247b432d83490dfa07dc012849d1ef21fa430081c502da3edc7d88f41222a405407d90870aba3e6cb8d839f1f823bf4135829f219a2e9a0b6c6010c060d3c3f781cb090a0d2cafd83490dfa0c4424c84cf004a12747bc86010f7611148469081211215740b68c2d06522c7a24cc34f0fde072c24290cd069512161a781cb09060552180c34f004a1274242844509261eec180831705fe12647a64301869e12142228025093a124c3dd8f4106023e4c24cc6fd099d12563b8957a8927124c7e3831b1e81124e18b83191f0d12161a787ef0396082c1a581dd004a12742fe85ff1eda120c213856f2e46121418c8311224e414487490c5212e107c07d96ab0ce219640cf82f7071a17c48a586eb204a1e7435182852a2512162418427004a12747b68fb11f8e3e4c7d0831501f65aac29d8f9b2e360dfc1c68efd1f1e21e47e04045824601140ab4483869e009424e94b5202a53dc7c982fd1f35120689d83191f6d11e622d8ed688ab0c3c9ab444b8cbe091cab043819cfa0e02223c447007e00d475a44479eba00c47684445888a111c7a883111ead111e18b831d20a911167cb8f4106263e6a221cfb103ea3d02220ca5f02a110ee300860308b508ae33c822a885f0c647c9442786060bfc7e3442591fa5d42211c55d07da2354b874421839e039406590028813102477284672165105e7db83171eed10567af90d287bb0f7484b830520a1104e77a830d1d85102623684651da1100688a8ebb08ce3e821fbcecb08ce42021fac5a317210fce7728ebf1dbe0fb62ae952a87c342cc7f78ee5046a31921efcf8b1f823e9c7d08efd1f623edcac7855d228d0f76186831f205d0f6e1ed8ebb04623afa1edc239047e3e2a1e6c5ff0c020e247af838f1ee10f2637686ef02b305647d843b18d421a8c7d4901f1f1d0eb630085ff20723d7c876435b8c0217fc8268f5f223d0cfec1d8dc504290ad637586ed1f06))))) (q (q (q (ReplayFast.packedGroup 6 0x106420d909c80a7009424e81cf2d7d00c60188045801600d62fe86010ef6167a018c031004a12740e5816d02a6067c08e803500160114029807f01f6048c00880e701ea078c2a3807b08763e9a0f1c43b21d103d6300860308e611e2073c43b213901ee21d807b1dae39147ef407f823a05b40f1803501ea41447c99041082640d4adf853108e63912029c031004a12740cf80f500a6048c07d856f206d01160188025093a072c0b68153033e04740f1803501ea1804301843d008a01fc24f8053094a048c07d905120820f541d785311ca901160188025093a067c08581e3006a0e8c07a80450bfa18042ff8fc71f620c94298855d112e39cc73a8347170901fe204807f006a03d48288413206a195c02e94b080ff10242ff85fd0062009424e81cb02a6067c2f8879d006a002c07d971b0246004403d807f01ce0a7479d8eb11efe3c047228f1681cf3bbc85f8d511c8a3fda03fc03501ea01fc1ad8eef217e07ec7fb407f8e3a1024073807f1d623c9c78b81fb846a0902073cffd1d7e3fac7ed805d23c61574a8588c50c4a114a03fc40901ce3b44856807f11b20fb2073d4db01ce231411a882707e504760b68031001603d4012849d208a3edc08e8f77033e03ecb8d812322663cb40088053053a10ec03d90d908120f820b6c00b03f605b40edc1491eed05b610e81fb006a002c301822b07120f347c38f41083e1bb429881db0cae4bc41038f631e8a0184338823b1eba05b402097f12da508ee30192f11ec6009424e84a5093e3e047b58f670d4211a425d832684570524005421d801605240fd8f77006a180c1e6855d25e23d8a0fdc1e3006a180c1c7811d25e207ec2ae90e906463e9a0fdc03503c60e3c29986011c6e05b630085fd1cea180c72a80310746002c022802509ba16449558e7706f2383208ec03522760c8c7db40e7853a319201ac031004a127498d800a806300d432d800b01ce1dcc01880f52d1a5c1c0a48f4c81cf00d400580f501ce08ac76140e7806a00c400580f50ee6196c073968d1f25039e11f816d006a196c00587730062078c07a80e703f6042cb46811d2082413414d824083f75c040b6c0350cb6002c3b980f502da5a3418e9045029a3d32073c0350cb6002c3b980f502da5a3418e90351fba3d3201ac031001603d4012849d03f600d47e39051212e0c747c380fb01ce44ec146971b1e76052477a821d0476048c0be914b0ca61012120c52f08e65bda11dc01100a610ec862829f0a5e5bda10ec035006208fc7e340e79f0e053400540358062002c01a8f9b06463d5c073814d2119039e01a80311f360c8c7ab800b0292039a103c06300f5039e01a8025093a073c103907f0956039a103c0351d9611cc8f188cf107a00c47cd80330c02180c03f8fd52bf60874840407f8066016c11a807e806b00c418f82071f420c847a080f51f26002c1208257118a209c11d8f8b049219e41a195b90069095e00591e304d508ee018831f064209040fd82071f42180c01a92f11f4e11941f6407b84923c6201ac31f00623aec0fd831f040e3e8401a8321008a0ea48f18473118a233c413883d0476445402e807a84770fb41944207863e0c847a0800b004a1274255814905f907ee01881e31f62449c18f908883c714047bc8f6d079900c607a81e300623de4026cfff20a100c60f1800b01ea08ec8289041205e09343318ec3001659b407a8f4d006203cc20f824f2b0653ac103903504ee0044026843b1e1240dc0c0846700ba07ec800901f20720b3c826423b83c6002cb3687e9038a09a411d839f14be093c32f958329d6081c223827700220054026843b202243a47c391271e76409477a90c508360174079818103f715cc41f81fa847708ec12b81e3001659b452f824f0cbe560ca758207088e09dc008843b05465d5c79d8ef5218a452c14f82ce854708ac005426983c6002c84b822b8dfa0da20f1c00b2cda18042ff822b1ebe078a11dc04d0546534431782b0845703d481783211e99078e32f800b049e081c008843b009a53ac13b8a5f2cda560c22381e306424224765907f1e2242041fb841f01e614fc32a805d086e231446788490ae6402480f8eeb2109078e32f800b049e081c008843b29d609dc52f966d2b06111c7ab8eb51eba3d8c7b886550a76119c21b88c9128e3e0432a87a529ce3e348b0400b81ea01143f481cf039607143f7902903c641e40059055063e0c847cb8f5114be197cb2f844b06965aac419839e801701140f1907901ea40a4012849d04563e5c1918f5101f6067c005839b20b5002e02290730fc254fc0059005004a12740f1907904563e5c1918f51033e17fc30080f520523d7c834853b04763c34156887906fe0f9211dc04504563e5c07a902903c641e41918f5101f60094b8d849c801701140f1907904563e5c1918f5101ea40a41c690830c721fbc0e596ab0696407c8318025093a067c3f0953f07ca0a94786907300163b1c12596408457011407a90290cbe08ac150838d29a2004c136422b808a297c76380f5205209a47a880310bfe18047af906901e6197cac48f0d083e401483981df04763f420efc09503be016c1b041e38396078c0b3815483c7196c02280f52052072c3f794b506965a343b8815704960e1207ac045039603d41848307060a08ac0f18f9714be055c07a8307060a) (ReplayFast.packedGroup 6 0x1fc467884f003a00c401f810b00163f1c7bc8fb10a7a110a030c03500a6018400e856f022e00c432a88c50832014c1e48fc1076204741258f8b03ba0a8a08ec01d079200c432a88c5006a10643008603182230544e4844910c1045e00e80351f4e01fe029806184a2006426d87f30fc217f43018c17182213843748c18806b00c401f801900a6002c30085ff0c06118c2378f4b21b2059c874855329fe414c4679037109e3d7c0fa90d2803b0064018805300161804301821510d6233401a846308de3d2c86c816729fe43a200cc01d00a6006413b97910476018479a82911df90186029801904ee5e4414782971f81006600c801d806201847b5801d00a6053c0b3910d0aa6195401f90650016072c3f795e10eaa0cc487f8fff207a0d24109884d02be0cbc7f3406180f6007200cc01d004a127403d81670032018403f849b21ed01fe00e807b02ce0064030823b006201fc01d958f119e212408b83332ead045e018801900a6002c5ac811714be0ec208bc031003208ec00e807b00a6059c030807f2b1e23244a388cf1092002c5ac803b004a1274a6f849b210a3ea419997910542404a03fc025093a126c7904061847600c4029800b00fe2d64030809b94be3bf2030c0313012018203fc23b00623cd47c0914b00c2362ca7f40618062025c01d80b280330074029814f00f6059c00c823b0c0618047a5809b006210b4af0806121d2154c7b14061806210a420c8053039618043f785ff0c0601fc83c95c71e763e1c16c8fff2b6e149482883490c7e00840f0815f092e3ff487e867100c208dc1978097105101fe018841900a6002c0e586010fde17fc30185530a760e9477c8f7103c63ffcadb852503c20d2431f80ef0042057c24b8f451ece0184197809703d9007604d8031220a08ec00e913b022e081c03f411780a609dcbc881ea80ff00c4029809b00162d640b6401d8c0618040298f4b013643640e781cb038a196c08b8f77023a1d0c0c0825104963edc7f7838300fe00720c0c09b038a073c0e581171eee04743a1960f1f6e08f43f08025093a026c08b8f77202a0064301860100a63d2c86c811d082207140e781cb0e8642347bc9113053e10fc2018c04823b052402941178136009424e8f79222600c432d910504763cb40e781cb038a14f407980f51f6e1964778908d0f76045c117811d0e861dcc339872a823b042c0e5834f02a9045e018865900160cfa00ec031001608cc00e40f594be014a00cc09b01ea00642fe86010b3e07140e781cb0e86014c3f781171f6e197c12895df0d360d2c1118c1a822f08f401ac29b0061006604d8053006a441411d81db006200fc04d8053029e04740c0913b0aa6006446788cb109e253c0db8117222506de0188553007e002c012849d0bfa17fca7e91231ba50606018805300163de412691131f6e14f40f58e22823b00c402986590caa3edc126913a822f00c47bc8fff2276039c82240f58136014c00580250bfa071407a834f029e05241bc83a5220a365c6be823b2a723cb41d1818103462d5a07ac7550062014c00587e10fde06dc3be814b022e047407a8e08823b00c40058f871ed614ec08e411780a61fbc3f081b70efa052c3aa86030c023d2c04d80310832002c0e585ff022e3ffc2928523069203bc01086eb0c7e057c24b826b1f0e0e947b18f6b03c63d147b3823b03c20cbc0308ef92eaa00ec134426b8c0618040298f4b00621064005803f1a9643a4886907920a23ff487e823b03c20cbc0308f3b05ce09a604b882a822f00c40058025093a17f42ff91271ee21954391803f0aa61e741358116836f026c7bc800b0c0217fc3b891131b2636542818d9082db297c7db411d84761bb477c803b2b59026e018809b08ca047207ac6510caa452a04dc03100a6009424e860325e2433c07a823b1e3a126c86590e3012e026cac740f5806210a40b6852f04d1026e018803b00a6180c978800b119e2124436950f1f4e5e4413b80b280c7018c1259638806300c4b89805280f7052c029403180161fcc3f085fd0c0600c46cb8d8f00f6429c27086e91b3101ee0298a5f0062002c11d807b2146407c04d82ad18dd01ee11d8f17053a43140298a5f1f42195c018800b0c06363c7dc909d0c02364c2248a4b0bfe365403d838708fe2184431950f217d00c602980f521663ee484e814f006210fc82d8a5f1f42002c3018091047a2f4a018c05301ea3ee484e80310c0618040058d9f09ba014c03987e108f6237449981b72a7e360a153c6390c621a5a152cdd9041a34da07ac29d02da014c00586010c064bc484e80f51b4e17f43018585087e3962151c67110c10a7e30085ff0c06308c60f850318410a760b3829d21663de4856860300a64bc484e855d001617f43008db11b4e162c19b429dae32014a14dc00b22d109ae0be85f084d33de486942578c2e0906467886d051e21c211dc0250952127211ac02509461272115c8c711e6087615384e8840f14ec2a991131eda3dda0b1c16304b507ee318869483c718042ff915e833f3ec47b68f4082db5d940b690c51f0e14bc7b6912682db5d942a385311eba3db4856411d801617f4300833681eb002c6c840e78caa115203fc32f2089014e0e7805301d501160058e088063002c2fe86010c06368421f8db0801700c452f8045001600c4b3696ca80f7)) (q (ReplayFast.packedGroup 6 0x302cbde881103b5034e14f828d052a4b8a04dc40f1816008c03683ff01a64734a8287dd0fca05bc27b809b02660ac40e080d501ae0ad612f81a285630ffc09780e50046099c005413387fe030405d80e301be04cc03882dd001505be20795050e9e1f7413b8c0b293e1a62092c0fb0055034e06981078cf2582a069c40f30c6034c5dc835f1765034e2078c0b09fe6194c3086832ba201b4c3180230586300436780d3024a041c6024125900a164439b8124820f04bc1ff950313061c1c083816f12f6019c005827304be5922152c4fd0cbe011a151c29f047a08dc12192a900c645ca14fd2d905224f1a14ed59906650a6ebeb8c7a853318fc17a428bb02231a4636835900e90a16b5381a684fb0734074426bada2134a134c7dd0fda1ba212bc31706364c520f7c1ef00d5094652f85aa84970ab41c982b2848b4b741189334807b195c01e8f5284831fc43f1877c84771a842ca4235903e589210ac271042a38fa115c2cd0582348210ec6d10dd1085613881ab0c6e15c434b4213a5c208c499c4207a5be08c499b41f5846e08f495641ef9a1e302416382d3177613746a041ed98de31e426e8c7083d754140b286750d31017e885903b1f56017c7b441e389be137474b41e189be2e020eec5b90d5e125a0edc6991c7e014c1fe8274813b0ff404e800c839f46e415683e9072a073a0e8c3fb103e014a0e7c00d0f7a0ff41f441cb89120c8c18593be838b32fc6608cb7194207bc65d41b781d25eac0848260834f1d9465f8cb70b0e32ea0cfc5d70b922de20cec041005506560ba81710055060627e857082db346cb2b4167810a099c00580d501ba097c0d2415987fe04bc005413d834e0cd491b406b80d604f460b888f091904f627184df111e3092035cc19188e13744478c2680cf01ac033800a823b01ec0ca800a822f0ffc15280888203040408b92990a9a49e208bc5350a6e4a02080cd17254103de3c183b708ad03d627e957480db53045e5807506b22f3a004c00900d903ce004836a81e3002436140a78012029a073c0092f0d033e0048476819b00249a4409b801219fa04ac00924ad01fe00494b880f70024bcd4061801204f2029c0092f2d01360048700808b0024b6440418012040201fc0090cf900d60049564806300241224025801254d200ec00929d1006600480f6801b00243fb400b83a200263018053006210a400c8009001a02bc978800b01ea3d047d38f6d00f6118c00e806307bd002e3018053001200349788031003200ec0058659004a3d8c231824108690096018800d0016095c012849d1eda00c432c800d0076002c03d803f086a233c43688712a1e0a6401a9015211a14bc844403f8c06014c97880190062118c23790d8806b01ec7b68d5100610036004803100a6003401a8ef91f22052c79640358012006401880530016180c11a92f1006a3d9c7b18463097600fc11594da807f08d40048f67003200c40298f412f220944aa7804d04ee3e047a4803f0ca21b84067403580a6052c01a80f5003900d6029814b0292009424e85ff0bfa06742f8879d1eda180c97880190062002c01a846f0a5e45a411e9068806b00c402080192266460486c80cd08c6542a00ec0090062067c2978fb6801b003411a8035003a006401880530c064bc4022846308de052c86c40458c06014c97880350062002cb2680450462018c7ef4045806a00c402096d3118a209c005964d046a00747b68053008a43b40268fe304660fb40304045803200c401a80412da612ec46388f3003200c4005821c803b00c432c80090032014c00586031ece4bc400e8f62806b002401880350ca219547c080531f820944b07914a806b006401880530c064bc401a8463008900d60298063006901360318052806b180c02992f1007e00d4022c0f51f4d00fe07a8f8a806b08d407a801900623ea4218951722810036029809b001a3cd200ed83b08c612ec115400d8062006426d842900162d64142811d1e0900260058031007e0024079853d006a0e02004c01d0c06014c9788035006200fc00c842900160114328956b118a209c468807f00123de486990ed0976450435084871fd60034bcc81172eca572a004c07f006200fc01a80452ad6231400e90fd224e0024026407f806200fc01a80452ad6233c424801d08fa08d403f975704fa3cea03fc235203e00c401f8035008a55ac46788491ef2405c13e8f26808b007403f914a801303c400c801d0c06014c97890e9097600d40058827110e23448a080091ffa0114173407f9ef2447a004c6290c4e0022022c32d02bd0076022801d012a0d6a00ec0310caa00d401f8553086e2314468860300a64bc430085ff00fe011400e809501ce08d47b240e78032136c30085ff075a394c1d784bb08290256018803501cd0076018803501ce0072004c4870012114200ec0450062195401a803f0aa610dc467886d0062002c00e829110e1007600e822f0032136c0188429012a407c258954f02b101160188655008901fe0188655006a00fc2a98437119e21b4787807f015e006426d80310852025408ed01f096102560298a5f1f1d01fe0188655006a00fc2a98437119e212404a828b0165011601a804480c343cc0a79062803b018400e8035006200fc21988c329fe14f408b807f02ce3f1a08bd13b1ef2444a030c03500c2) (q (ReplayFast.packedGroup 6 0x25407d8a5d03e61cd438a94aa856348ec10b84671e150a8e24581c901224934ae08001053e5e4cac48254853f19e404a425b8122096c48b4297817202440ab958504aa072404a41379f9204dc8c380f085230f948c38b6884f319dca4e425b819213f413b8691011a000413c86e880df01bc233825b00de119c6488291243d0a569ea91a508ce4f82053d2fd08c64c1202dc21b00b5004e00980a68527051402e8393014d05ee1cb85b502f5003e00782c5052509febf182d1058a34a2052c6b104fd028602180a5014207f402085768527003c1618aac851b000413b895080130024230427f872a09ba13dc1cd01c909e640883ee84e3002422f422580ce089212dc28f30690626121807f058606245a6407f80fe08642c88e26848700041d182d1058a090c694825b1a4d09b600083a305a20b14121807f1a525c74693403f807e02520f9c1f31c260b0c6a640d38486034c5b7424385a20b145a4422b8e72123a10cc0010746388403f41158f6a045210ac0df001506eebec82d1037507ce16882c51a45076e004845a8397356c5ff8c1d0a2a305a0dac54f0201067e08085532b9d061624481cb168e4c820b7c79903ed05a6910921b08ce457208ac7b9001903461f884b081371ecc006407d81a217b2037c1f3306d013600683a1009a1d4a009c393001500060008277002653aa012c02500de46ac23191a880df11ac23893fa8027000413b94dd033e05a432f9791048e093ca68965f0022004c00a82710c6e1ac4037816f00fa0454233818508be4734ae0809a822b09dc0cf816902ee0004a6e8b71022901be13b819f02d2000432f94d1002609b41fe82710d6218dc0d58011049e01bcb2f979129ba0a5414984032432456c8ee8313036a11c42398467244648ac90f801d08be1b9c2b5800c83770b1467b4115822a34aa0dac1151af9067e00082772cf90616a058297241905bea008297241505768a8920108ce480a099c1cd01d50416a94800a81a70b0c5a640a3af9a068a04dc26d04e20e7431f82f680fb46c414b915280df01bc14a8293240d01be8ff8297278d016e0b8800a809f095c91e403da7920c8c9314025a80a46b423393fc8003034cb3080d3007a000413b97c1020a09ec14a92c51f7a05dc8c3955b014609b498686370c5e1ac401a869904a645ec144802525fe013c25584a70192538c10e9647264635c4408806f08d611d4983931f08b25c8c2b3965524864c6403e9326804b18dc317869904a645ec02d846708e211cc9839313004a4c7a02dc6370c5e1a64129917b264a4ac402d822f0c7e026c8bd4105807a5f04069800104ee3e64979827f256e05dc8c3955b014609b431b862f0d6200d434c9325045e094c954917300b60a24082844f25cd041631b86512e7e119c238847325d24bb4977802588b21b9c2b5802481a700f400082772f82041413d8295258a3ef40694105807a5f0400082771f324bcc13f92b701a7461caad86370c5e1ac401a869281375cfc32a808f264d01f60c287a707e901be037810480d308ac099403d800209dc146827905220a3c9b890912426461caad86370c5e1ac401a93250d321a4c99f822f04a613f41468291236209dc13c937102ee0a2414792132ab618dca09941900d211c423584752802502ca10804f09561164b9185672caa5094939941d007a50a2034c28d052250648d8805b006609e49b8828f242609dcaad863702ee504c848807d106a209c8a08069281500f63768ebd120a00f2037c19f1a7a0b0c701400184ee0004151809b02ee034c0b7917302ba4bcc0dd825500de129c97381b505125fdc6aa92e8836b034c000815d00de129c973809b04ee556c358862f0c6e461c0b791731f32103c695801d036901be0b781bb04aa09dc04d815d230e034c000917302ee4bac20792ed0dfe01bcbfb821925d106ee04d827702ba556c358862f0146461c069800102de45cc7cc840f30c2085471f84a701e24b9c0dac47325dd05be13b809b02ee000406992eb081e0a8c0ae91872ab6038c37f863725da5f240b792e882bb5f04069c40f04ee026c0008291036a05747e491872ab646c431b862f0d62076c12a80d3094e500427e8d2b003a06ea069c27702ee504c8c394190dfe034cbfb940b043312ec69882c31bed076e13b955b0d6218bc05191871f92618410a8e3f094e03c4a0081bb88e650820dac291081e09dc04d817700020a8c0ae91872ab6038ca0986ff0c6e5064be4940b02df12ec048813280df11c423592e700de4ba2069c47108d65004a05806f809e01bc069415d80024d92099cbbd180104a618d92f481a7556c0518637025209b204dc001036a06ec000c28d04f60a5400092c480ff34b41628e2c80bb0514005400184ee05dc14a80d308060a3410c8fbd0266461caad80a30c5e1ac4000816f081e026c6058bb90512205cb778c01001a01fcc32874517c630140dc9860800309dc10c80a304da556c31b80d3051a0a540998403081e024412a917b03b60044016804b009e08b492192ff065a0c4c1b288a92afe20ec03c808100ba000423993070a7a4c7c0ae931883b70a54146917b043209dc09480d700de4c1c07584a725fe13f42338d2a8253008c015822d02e20bac094416f81a60a3414a813301e2026a099c23704864ac4031917a8137034c201840f0136) (ReplayFast.packedGroup 6 0x32c201cccbf195e01d467883bd04e500ae117818b007200ac117804d0446060400081d104da04bc1a591cd02ae1fb430f859e83a306848b88239254d00ae117802b031719e427e960a805713f41178181057e074409783ff0072049c00080ed01d6033c06b80c5019200ac0c580b50c3d062ead5812f04d20d341178e3f2ab65adc0c59563130653ac30d834f040215f40a6808d113a1ba440883e72faa0ddc720825b004a09cc2508711050e503423591b283a313f40e8420184860d020e8c00103a202d44a941d1845e06041be404d84025554be2804c834308c411f823d22fd013602881508073000405a80390099028693e827c80cb48ec2328216809b018c00080b50c3e5e440c08001009a088c050806507fe022413680d384623e52032c08503020194ad582232f2200040d0985504da091406984fd03e906860a2822f03020afc339808b010a0d2c1a2826901c2002c0ca810305f1034eb89846301834b6c118933281430134bc88213010a060403295ab000209bc3ee976280cb08bc03295d0809b08bc0c08e3f0ce65e440428001029e052405095ab04ae030440f966106da034c0d38207030a54bc17a81a1309e07143d481d10099081e63c81ed189e31bc03a84d518d107161c882f4834f000412140c18002053c0c0822f010a0284bc881a7040e03040e24207829e08bc04280a1028609e411384fd04d1030627e889101821374c2c41a78002053c0c0822f010a0284ad581a72d520df2050c2bf01b20a24ae884f7013e1324a7787dd0fc602820c0c001016a06020fac1f5040d08a603382288183328c1638c58817702ec060802a850f4dbca07933d25da506c62a926e84270884109404587de01141f3428596660eec63740cd819a023a121c243050a32ec2c78ce8850b162c2c68cbe84ff0f0c595410d877a0eec5a04009ac8e19dc086800884e732bc665983d19d1096e65f825b0e6e32da0e2c1c518dd0106020852882e305c4139426f8afa0a120d8c1b107dd09b66418caf06ae32320cac3fd0329098e23784692795096e6508cbf175a2cca12bc7f12e3e001c9788284848732d466b859119a5017e8858f690a96017a10ccca1300632ea02dd5272491010e021805b005506560ca805c842b03445aa83c116b9080e1d98b5480ab149c02a41f399f6054a0ecc3a7077e2d4a0ddc5d716ed0026b1984f5001106be143802b00820a0204ec2b9013906ae1fe800a80db5304036419b809601ea0c4d1bd23b614ec8e8410d821a116200cc21b005600640aa40a7814e11a423792f682f35ffc97c416197a22ffc1a88be482b72f5c5e58bb317b206e45e9413b982a304c2bf8c16821f15fc609406d80da01d41b1826281e719d43a940d187720f141e38b72814b09a41a4404f809e095c18c929080fb11cc236978880df0b846b0406982c2043a023c0d1096d006eae0924d053d003e14f8254800301bc13b807d2f2247ac0348047001e000460580a507f6006cb68407d80de09ec0348047001e000413b8c0b2da203949ac876b01aa47ac0d580f280d3011c007869a808f01bc007800104ee01f4345881729e25dac104986530c201a426e80470dca080c8f580a502b25c4c0708065037e04ec2c2843f297a052c1498059051e3e8a0acc27b006a03c47e5404780de003c13b80471a5d01f6037800f000209dc0468e3f0ce601f4373815b2f2203848f580a504de0e4c1fe800d00a6240c0ac875282b701bc007827701ca61d4a7591ea80fb01bc13b80ed01d25e4403e406f801e056cbb5806f0d3505de0fb82f104c101be13b815b2ed601ba0adc00f1816003c13b81d902b608040008177102e08243b5986129e2619403484dd02f202740d7417984ee1b948c3862a82ef09dc04680390519006e00d803482b7056c007826a8037006c3c2413b82ee0b3409d417797820b0c602415b801e302c13b81d90002031406480bf09fa056c0b780fb01f20fbc1f28811043a556c835416f84e60984075415b801e302c27e80bf0192031413b82a503b202bc000821b026e055406e827305225c4c02c805d02e2139c1f5400f84ee003cb6e815b02de59146d2925f24b601f20b7c15b0096003c1ba8091040a000417d825503360fec0b780df00f505be1fd80eb2cfe098414f80fb0819056e007815b06ea592a0adc00f01220dd41028136828346549d88467275104de06280bf0551048e6828d6f1b4614ac6d9411d8caa196469d932682230e843ca816e81a7196c03fc0cd0e5501be04684fd12a5003e0078da504b6035c03f80d9012209dcb9195ab1a56496c037914c80ff003c6d2825b04ee592c127837b24be01f6c3a91ea801f096c048800104ee02bc03f834f06f60dbc6b181bb00fa042c09f804b03360fbc1f283fd14c22d1400784db042a056c0bc81891a55003e13f80d304ee00041f283ef1ac6003c1d180eb2cfe02dc130906b01fa07cc0bb88f10baa16341369539043101f603f837b049e096c06481bb04ee034c92f955b00fa04440f9407f8122000415182fb04aa082c04486790336012c12d8277052e05041f783e50f2201fc09b8777023a048c0c581c1007d01fe13b820b0112012c000819b028202bc06983ef14c209fc1f281bb02160e8c6b18b450582136c10a8d2b02b605e42d3824300fd0b0610580890cf2003c075967f04c2)))) (q (q (ReplayFast.packedGroup 6 0x24065818b008d034e9e993df08ce468a023c181008d02b6a288083a8da119c8ec40478012032c00f84fd0012011cb8996b714be020c15683d90321020eae49703056501fe081800a808f011c0658008808f007c00480472cdd01b604c846520b9011e023822300fe01b427e8d3f04d25c4c5b8800901ea01fc54b815f008e088c40b86850d1653c4374821d25e2020c3b886152e6e406c1c685af0501020e0fb877d01061bf4b0e80ad02c2056c060c0c101a64c4417f93b681a7029c17f93af08c64e9a060c0c102f20bfc9d1846527590306053846f08d20bfc9cf40ad844207d4056823d014d02b619b835d06a6372204fc237011102766168c1f17d206e45df407fae26297c00482ad02be011c111800109fa03d45b882691a7e5cdc1eb807f2c3e4bc480d85af1ac215ec04e809f067a061a04ec1cb1aca084a03fc009055a057c5b89737071a1acc05684fd1a7e09a407a8047152e000440b868b013a53c422e86ab0b5e15ec140877100fe027c0c38263279a11949ec407f808e000403f8c17182a043c0c3407f808e088c109807f1a6e0b1c6fe407f81820b1c03f8df8818334d42bf8d32814b034c044409f83ea03042318244811b01b40469803181a2f8c5f88c0f02d62f3a046cbed18962f64624816b17f1011e0c181390012027cbbf8047020a0df2023c0090196002404f977f06fa2a5c16a80471bda0562023c09f00125dfc1be8811152e0f64a7896ef008e000436e814302925c4c9788a5f055a22ccb9b808d0112001c02c8099022e119486f8fa3218e08c411d409f803e0024052809f019659bc004409f8012032c27e8009013e04bc52f8149028603a40cb80d502e606cc71f816e82e70024b898a5f055a03d45b88251203616bc1c68172825f297c0a481432dde011c00480010dba031c1eb8267025e027c15688b3102e1dccb8992f12e6e1ba4070800b000e016404c81170076119486f90e5218e151c79b4117822e305a0c8d73716e1060e0a7801e8303024400f417f833238042c68df8808f011c09cc253003d011e023801e820b008c16a87732b91011e00480cb0012011c54b80850116050c09c82b3055e0934ae487eb2d6e1e2c3c6865f01c204140fb4139808e002454b814f102253c4bbf834f07460df434297c9037e04e426d87730d161dac16a86e50f7a00c42e28089000e4aac0bb8585180a34941068dcc82ef2ffc68f820d1b9104e600483d9152e065c2738a5f00422cd41564047808e04e4b30837c827304e400f416f855a09d41e8837c8273002452f80cb008e050c71f800902720fec1e8816f01c20ab400580a9815209d20b7c009057e38fc0cb8021067104e6023837c825f11341be4107ab9e067caf98100808f011c052c1830011011e023801f89fa007a023c4fd14be05240a1808b010a1a2c3b988170c0a00240cb80210dd21fd40d7971301ba0ab41598b35071a0f5c02381b6812b05fc717407f8afe37ea038c1fd0ace01c201cc4c50559007e5008009803e13f4004402b994232fc1af8c6e801300240158091249a04bc10280eb01da0354025816f01f6029200fc0090056007c11180010d220a2a015c01f0012088c0158001173e01fc01580010012088c5cf801f101a00e203fcbab0412199201cc0390cca0004004822300562e7c0eb81651742041c27b8ba32fee06fc5d38027172d00e601580010012088c5cf801f17360d445cc401f89fa002401c8091040a1a3434380eb01da59fc09980d72c92007cabe94a304aa03ec04a826914b900e627e807f10220004004822300562e7c0bb8dbd174600e45d08baf03ae1374c14949f0e72577c0f58b9a80ff00ac0008181175613fc0158001176205dc5d7818117565bbc5d2870f0b32207400494ef2fde04e482e93e3016a527c03f4181800200ac5d08bb102ee2ebc0048223173e06045cc417789fa00040158691174208245d58817001253c45d1817709ba06fcbf793d8831713f40768d3f00c609a41a54187a7d64f749e892e108c631920bbd5ab25e236d2093c0e1001502ee65082850431023616a80348013002427e8001016a139a01cca61175500261a7802b000200e40d996452cc20db4b618b9917622ebc5cd816b173a0f4c587800909fe2e845968baa80130004b22802b2cc22e640d98baf06da2e6c0b58b9d07a62c3c38883fb069e2e845968bab2c8e5bbc1e7957b029a08d45d297ef00124b1a01cc4fd02ee0d3c000818704a60dbc09380eb01da59fc8f880d7011a00e45d4818b13fe31846448ceb18f232ac65d8cc707f21ce438883bd0bf61b3c3ae896712be25a448c889b127623043c0840b05da338c0d68b3b23f25e5400f80bb19ba0b5c28f81088317062c2c881ed18da32c40c880c9166107b60eb81ed0302323c666873909ba318a0f6cc6903da60aa01cc2430071062e65f8c85198232846378ba90e721c445b2850e830f05dc1a7802b00022e645d8837d173e2ebc38883ff077a2e840c08bab2c8e5bbc40e8599029e1cb4a7797ef001203b48b6940c83031c442c888930a1d05de1a7802b0002205c104837b17562e645d88b9f03ae5bf445f8935174205dca788b0f17461374b2b4177902e0dec000802b09fa1a2c10e8685136e03240c3987501da022c0a48267023205dc1f3410d98fe09fc636408d811a187a026c10d180e) (ReplayFast.packedGroup 6 0x140048aa9011e48540a39265029a02bc1278059019e09241ba834f0b3e001406f84db015e01642be80c50952000400a81010022067200ac203194a2cdc1dd8c72800b0054bb580ff002a039406c80d72f8a09ec004837b02a208143bb925b0d12095411695c301f6039ca5480050f3202d4078401580121a6c072827b00120054c3a81dd0c6e18bc358801c802b03b427d97c5002a054492d801501ca035cbe281510216167c11780d92f9a09ec076857d00120954ad597231552077c105829f1382540c01b8751130647ac16b95d906fe14041008707005a0e8ca9887f90056204c03f8cb5197e2ccc65d8d9d014a330203fc10709b601fc2e2849b0106025c03a8c79165631fc38780a5a9561f3c22b4097af9e05a42ab8909121e2434441889912620cac3038193198e0484630408399b22cdc6698cd718e605b409a95470e221a8404b829d26f101fe25a847d02da01fc05693c32f9e31fa03fc2370baa174c5a0402b8746041c8f597c502a2042c07684db00120fbc3ce85e300fe00ac052829b0176020c10d8caa810702ec6558caf1662075438a8083046902ee1af97f319d902960048cf919a901fe10180bb01a6057414a8c811a8615349b34015849e039406c80d701da09ec00480cd00020d3c1ba857d09b602ecad5836f029a2aa492f808f002a0294a9786f100fd029605282b103dd005604784a50cba1f14a69804d002a04a40f740cd81ca035c06c95ab06ea0dbc0a6834f0b3e5f3413d80ed0afa00241d183ef07ca06c43c8952f1ac21f743f6874d019a00fc349864d09b647ac10187bd094a016a08eccb5190a328465f8b3304563302083c11d2ab902960268107014908de67585d916750296af180a4846b2d1438a8558802f30ec5918bed18862fe42e7801684434cb43c2409d813a30c210dc5d51661016e6f5805b0389043604880fe809b013408640bf817e031410d41ef83de01d210fc13d0cb219549904217a87e45d4110821f061a119462e41ef98f231c4c1f8c6c827b04f46a981ee835f085c6a98f0a821b06bc0864231868a0d24340960a83d307a45b68260804f30ac5e480271881079ebe6820d03ce07a401182ad0361089e6848dc30596363210fd17723220c348e3410f821e0a640ac41e3978630ec5f6852b1849056e0ad8bd08207087c103407f80fe61d4081404380460acc155973b01ba033c0214175983a078c615417182ea05c210ac3fd0496049a104c07701225ff46d24139827208220d7c1af0429080e652980319a507be8eb9193061a45e20f6c1ed0be1006e031801a83bf1dc404741b58b8a06d2063c0c70af107763569874815702ac0ee412583d204920e7c0e3039d01c626d81ee80870ff40214011802201c200dcf430035029e01781de803f029c00f41b5885206d201ec03d0e664e5a081c2f702060bd2052c0a51aea080c636415f86de4932094c1070fbe00f601e822702be04a491b415f862a0c4c922403d807a057c97283212469089e18b8311063249d2111d1a7233214ec8cf4065a2aa455c29d915c80ab2eec0d9806500aa061a0dec6131045025e01d8439119e212443680b3066606f404b41dbaf0a076a03cc2cb19f900ce0198078844346fc186918e843f0bcc382839e843b380c72882cb1a7908660e081a28427600c6fc420d84c20392104d2e727320c34a0142078e660bdc095815284031c1c79e956283fb2c5458f8b21002e2c5a04bc097257907ee0fd81fd061219aa0fed3bf060a4c820fdd42327360c3497741ab83560bda0fbc25f02a107b617485c283d7528c08741e5843e1efa0b6cc5b19a62cdc661816d19b1004ec3a801283c31bbc9c841d785be4b4209dc1d7027501fe03f82f683b300240e8976b098d075e0eb8c3b0b0230c20ebc5850b1630b20e8c0090d35072e33b827082c720240b141a183a206848b5406780ce58e2081c103073d00f601e92d8838b37a46e841858dda4e9209ecb3925f904e609c831f060a4eaa09cd30106124b32083c1e5027903fe00484c681cf0be49a680e680ff03fc03f4101820e04042a8813880cb01940c241b3836612420d5c10301fe06ac17a41b383660b4c1648cf683730ab415983d92e6d06de317961c835306a408441b39b120b1c68241ad89c606b20d7c3cb077e36320b5cbf105962eda068c16b01a20b4c588417b82f612d20d6cc3d184e311c0138bc4833f30745f98c1701ee2c6a0ccc6370c5e1a5a0c8c4c50019062e2ea85d316fd061e15d8c0280d7136c035418383065cda0b5c16b16dd060e272901a830318e40fd417996ea2dec0f08b9282e7000462b97af174105be2db85b1095d05ae58882c71699034658882c9169102960529302809b034402640a58772076204fc09f0149058638281c4810f021c90a40b5800202d20afc31d063e49b2027c04f27d904be11b9248808f34cc1638df8803f05e49884009803e0024b8980cb0012011c27f9647103a53c430f976901aa33bc2ee86aa808f0024065804681eb008c15a404789fa04bc69f804704d203d41ff834d0cf25eac114412f89fa04ba0acc2ad021e09d2097c00903d2011c09788170dd21a2c12c82ef032d04be27e804703d203d4004819700420bac065812e827314e40da9448825f00240768a5f1c7e0ce2087c2ad071a0aca07ac13901e904168f682b681eb)) (q (ReplayFast.packedGroup 6 0x1400680df0336003c04880b9001256341bd83751552497c103955b0361003e0488153025a04ac1bd8009242a0972006c00d01220014b918208801b13ec006809106f60dd400280b900125f340728ce1001e004c00082430536491c0fd4013800a5312006c013074613ec278837b06ea001405c8091045e0d3c26d800904ee369454b97cd01aa035c03b824f055a043cad584c5002e208c1f4872d007e08440838aa900a61b6c00680f30f5203f4106802d0e5a001400480151fca04f410e89fb02fe4aac0c581ba802b1cb4004917503f221ac41d801500ea00dc113858f0e1e317200ad175042e005459f8032802f0ab41bd83d924d1004e1ba837b000a02e404880092f9a5f14554925f040e004c0d84015a2ea01f410b400f80ee081c07d863f30ea040a002c017000a032c13e80050196005c012800f001203b469f97ab01d2052cbc280d5004e00742cd859d2ed6076cb89802f002a088403840158ee2019c0fa916301e205bc0c3812f0029009e00280cb002e03a406a8d3f2f565e14076800f001200742cd859d2ed6076c013806b02f2343c99681d3009200bc01e817510022eec0d68c08804f001400b800f004a032c076808b1a7e5eacbc280e901aa0074018859d005e00f42cd976b0012009c118816503d2063c15940278afa2eec017807303c639840c6860f1262236c3b4877708f6009c1109530807b178caba40318b3a166c0a597191f120124027862f02b2570c0ad402f883a12c40dc81b7092d005e017814b028a0074bb5859d0b36136c012800f000a15f400484f1007a0ffc3f183fd006202641538771002e297c04f4017804e0dc400b4027805602540138c0901a201442a68553031a01a200bc02b002e148c73081b50c1207f4028892f2a8a4aec0ad4027833e302406880511cc2063407b8026807b007401780e1001e00240cc81450016038c04580852ed60014107819501521852018c4f101c63e242528030805f0074012800f000a032cbe297cd01ca09ec0a880d5007a570c0b295d9005e08a201ec005001e032c13d8041004a007427897c50b36054407280d50b3a013413d815b00120a9c3b887690eee57bc01e82ad00af08840c8405182d62fea026d5ef03410106be6822480630024b8c821500920ab4317932d0152049c3f887e30fd61ef40e7402f8c6e01440ac402b813a304a012c77b003b002434d800f804a1dc400280cb004a007406b80d50122071c1bd8151001e01440928205299e07fc7c4859d01b2070401582af030612d43bb868903ca07b2015c005012200740e081cd01ae0364012859b0b3a5b741bd81c703b6081406a800f02a2014409294cf04c203bcae1802b019603b426d81ff1f12042c11782770afa00241d182a1048e1da43bb868902220fa43ce803106e2550436d869f009a015c7f2802f0081015e02d805700ca353c4be921a80af413c02b405ba45e4e349ae826528a500be181871900b61b044a5883b108e2334017808100c900be16d802e80b706246a993a8809b38ec71e8b7702c638e2020c0ed09b601041118081106a0134a70871926da482499d811327f1013611180ed09b600246a987b1266648049ea93671532029a020c2131c7500ae0ff82050afa091c3b487770d12032c7c4802b03ca0abc0c181ed096900ae06580ed09b63e243aa827700120a8408883e90f3a00c41b895410db61a7c01580410246047c01b82cb080e340c67f8d012ebe33d2020c05b008201bc0268057007610ac6a1937d08ce4632037c3030e320504360894b108e00bc01d853b1a864d8a017d3a1231e00bc775405b82d20c0c8fe91fb08ce453a020c041009a015c32895092b1d015e8df9449268e4de420f80a6809b514c8ed846728dd010618181410c9e1b044a58949119a253cac781850e3500ae640815d052a193c360894b1292211c466894f0056088c0178d431dd64da2015c64f0e36563c0f0400f81220014012837b003a071c0a880d9039a0704004800f0eee570c07d81eb01cd009600e80d901ae03540e681c7038200140488009004a054405882050b3e00ac02881ff299e56ac92f806e8057003c92f950301f6528c0ac4025800a02445008005012202c400e80df06de0dd406a81cd038e0704048859f004a1294127802a806f360403c8daa80570534002805703ce0acc156810f0212147c2b485f1022a0f6459a4025803a0364004859f01be0dd40a680d5039a071c0e080050122021c92f824f004a015c0f382ad02b212d4084851f20350096004925f0cba2ca415982ad05c209d40c883d9037900767d68004802b499c9e6853d27d100461418040800b00140a7809104d60432002c00500225dac00a80eb026659fc06a80d7003a592402581252b8603fc92d800e803b5dac1bd80fe802b0044bb580ff000a0044347957d002a1dec008c1d1000a00249328011003a03ac099967f01aa035c06c96492b56012c92d95d904aa0a7ca8180db081a077c92f859f30ea588c0d8804d00024e5c0128c6e803b007432f957d00090076008801584aa082c044800501be08140cd8136802315f41a78375002203ac06c800524ca05341b7824f0492035cad5822f002a0004b11804d07de009408e401581d60024554808f01b2000400a8009020e0a6c00e952f00b500764c781ae802b38c400a401189f6) (q (ReplayFast.packedGroup 5 0x24000869b03e21dec00280e52f8a035406b81f6801b060404740018122001400480e501aa035c000825f040a0dec90a4001800a024407280d501ae5f3407a83a301b203b426d97c5045e05f4004811b2c92057c0d2857d001a1decad5834f3016093c30884a50bde497c083801530ea47ac101800f00020ac4be7952f02d210140e24015818e0ce2008c16103510036be680a305c60692002c009000a003400887e303920224003861d002a0244b8982a70d36026400b824102aa196cb078b25037e56cc09d801900da08cc00f4019827602241ff83fb022e05dc023857f0a5e375c1ab9066802f00540089713001a052452f80a0802b0034099801180120054048869b2ed60054048801101fd005600e9723001a001400a8011003a003400280092ab203b40cd80d92b5600a40b9800500220074004800d301603b4a5180fd2ab2066c06c95ab0f5200a4025813f019e0494b36822f06f62aa492f808f2ab6008c7f28139004a087a000c00105350046006800500221974b899723089e07ca008c0090022024434d976b0022297c01380630012024434d8165000a00340f8808b010a065c010812b0032055406c80dd016e03f4978802d002e0aca016cbbb030e06cc06081d6804f00440048a5f01221a6c3bc876b028600340f88199010a065c02180210196002407482ad01b2015a012c0010715008e1ba801d294603ec07c81b0803b003400291f102a500568f8815680232804006c009001a0fec0088015002200341fd8009098e001400681c902ae0044003837b09f6069a00ac091098d0046002800d000e07243f880090022024434d80130ee6196c0aa8b252c1e5a9c04f84fb0275004eb898099012200240cc869b01c6022c13b800707fa1f8c3f883fb0efa0524af68059055a041c01d8275012602cc42488cf086a10e42c5800909ad004600680cb04f500360028009001a004c04880e10d360a9c0f8826b0022132400a80fe802304c400882bc802b00540098091003a002400b91b8803b004c04880090d3606fc00a80e1000a0034045826b2e2601ec02a401594be004e0068005002a07640ab8013040a02fa00bc69b054e1d9c32d876d099e1e1404d40158196004e00680051f950036002800d2e261974253970d1d15003e65d8ca10486600a006c009001a003cc0580fe801f0034004800f01c603840a18a97001605c452f819901520ab2007c00d000a002400780df017a030c0cd81f106a9003e00780131a8e0024006869b027e088401a82b3002a01ec00580ab02f5005606a803880270034af7800f800a3a2a006c091000a003406f819b02a6003c01180be801f) (ReplayFast.packedGroup 4 0x120014005800300020044b07800f0292052c003865b001a0a9c59284cf037e3d1c04f813a8023000400580030012003c0a4814b04821a6a000c00501920002001c00b0386001408c80050192002c0e483fb000600140e181a5039a17bc0224003801607240088153012205541ff83fb06fa297c3b9800b039205540a9809107fe0fec1be875504ee001c0e6800502fa0024b8982a70026026402c81ab00be00ec083846f0005004600280c90016003c04883fb01fe001400581c3034a125400283e304ee003c0a780910746297c002833b1fda002c0e181a50afa0ff41ff83fb02fa002413e809f252e136c252808d00b2041c2cd840500560a9c29181c4801f0014064800e801700140648009000200540f8800f010a005c00580e9000a071c06a825f02a9002e0028009000207c4007826701161a6c0a4814306e6068c0d2800b2f0a098411092f1006a06fc0084017800a002400081f1001e099c045869b029e05140a5805d0b361da40b397850432006c06a8261020a088400880f0802b0004002800903e21a6c00780e104ce5dac03081a301fe001452f800903e2099c153890303960174030869b2ed65c4c1f184cf00a9003e004800103e2003c072800501aa035c12f8076801f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37094 : (runProg 6 (evenMask 217) (s37094,get4 s37094 0) p37094).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2985 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6633 := (m.poolC false [39, 43] [30] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h72 h76 h87 h88 h90 h100 h102 h106 h116 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u79 (R u76 (R u72 Z789 72) 76) 79)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37094 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u63 Z3268 63),Z6300,(R u1 Z3 1)⟩,⟨(R Z911 u90 90),Z4300,Z6972,(R Z911 u90 90)⟩,⟨Z1606,Z5260,(R Z7695 u118 118),Z1606⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5715 u100 100),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩⟩,⟨⟨(R (R Z166 u8 8) u12 12),Z3525,Z6500,(R (R Z166 u8 8) u12 12)⟩,⟨Z1081,Z4472,Z7136,Z1081⟩,⟨Z1891,Z5340,(R Z7817 u118 118),Z1891⟩,⟨(R u113 Z2635 113),(R Z5849 u106 106),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3701,Z6633,(R u65 Z447 65)⟩,⟨Z1291,Z4712,Z7256,Z1291⟩,⟨Z2083,(R (R Z5426 u87 87) u90 90),Z2083,Z2083⟩,⟨(R u113 Z2953 113),Z6040,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z688,Z3883,Z6769,Z688⟩,⟨Z1452,Z5168,Z7473,Z1452⟩,⟨Z2244,(R (R Z5535 u90 90) u106 106),Z2244,Z2244⟩,⟨(R u63 Z3127 63),(R Z6164 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u127 Z3300 127),Z6346,(R u65 Z28 65)⟩,⟨Z941,(R (R Z4332 u87 87) u100 100),Z7008,Z941⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5286,(R Z7725 u118 118),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2510 49),Z5744,(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3578,Z6539,(R u65 Z225 65)⟩,⟨Z1107,(R Z4528 u106 106),Z7169,Z1107⟩,⟨(R u102 Z1957 102),(R Z5363 u100 100),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u49 Z2706 49),Z5907,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u76 Z496 76),Z3737,Z6669,(R u76 Z496 76)⟩,⟨Z1307,Z5068,Z7286,Z1307⟩,⟨Z2125,(R Z5456 u87 87),Z2125,Z2125⟩,⟨Z2990,Z6072,Z2990,Z2990⟩⟩,⟨⟨Z717,(R Z4152 u100 100),Z6824,Z717⟩,⟨Z1499,(R Z5198 u100 100),Z7589,Z1499⟩,⟨Z2295,(R Z5562 u90 90),Z2295,Z2295⟩,⟨Z3192,Z6196,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3373,Z6428,(R u1 Z45 1)⟩,⟨Z984,(R Z4368 u87 87),Z7048,Z984⟩,⟨Z1771,Z5302,Z7753,Z1771⟩,⟨(R u113 Z2535 113),(R (R Z5773 u100 100) u106 106),(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u72 Z284 72),Z3619,Z6566,(R u72 Z284 72)⟩,⟨(R u24 Z1183 24),(R Z4574 u100 100),Z7197,(R u24 Z1183 24)⟩,⟨Z2001,(R Z5381 u100 100),Z2001,Z2001⟩,⟨(R Z2778 u38 38),Z5978,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u76 Z595 76),Z3774,Z6698,(R u76 Z595 76)⟩,⟨Z1366,Z5087,Z7352,Z1366⟩,⟨Z2147,(R Z5485 u87 87),Z2147,Z2147⟩,⟨(R u127 Z3045 127),Z6104,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4203,Z6849,(R u79 Z748 79)⟩,⟨Z1515,(R Z5216 u87 87),Z7629,Z1515⟩,⟨Z2345,(R Z5584 u90 90),Z2345,Z2345⟩,⟨Z3226,(R Z6228 u118 118),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3467,Z6462,(R u1 Z104 1)⟩,⟨Z1038,(R Z4415 u90 90),Z7106,Z1038⟩,⟨Z1817,(R Z5323 u87 87),Z7782,Z1817⟩,⟨(R u113 Z2575 113),Z5825,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u72 Z386 72),Z3665,(R Z6595 u118 118),(R u72 Z386 72)⟩,⟨Z1248,(R Z4660 u106 106),Z7233,Z1248⟩,⟨Z2038,Z5406,Z2038,Z2038⟩,⟨(R u24 Z2875 24),Z6010,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u15 Z621 15),Z3859,Z6735,(R u15 Z621 15)⟩,⟨Z1409,Z5127,Z7412,Z1409⟩,⟨Z2203,(R Z5505 u87 87),Z2203,Z2203⟩,⟨(R Z3095 u52 52),Z6135,(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4256 u87 87),Z6906,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1542,Z5235,(R Z7658 u118 118),Z1542⟩,⟨Z2378,(R Z5637 u106 106),Z2378,Z2378⟩,⟨(R u127 Z3251 127),Z6262,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u63 Z3272 63),Z6308,(R u1 Z8 1)⟩,⟨(R Z915 u90 90),Z4308,Z6981,(R Z915 u90 90)⟩,⟨(R u24 Z1624 24),Z5264,Z7700,(R u24 Z1624 24)⟩,⟨Z2476,Z5729,Z2476,Z2476⟩⟩,⟨⟨(R u76 Z175 76),Z3555,Z6512,(R u76 Z175 76)⟩,⟨Z1085,Z4492,Z7146,Z1085⟩,⟨(R Z1896 u38 38),Z5348,(R Z7825 u118 118),(R Z1896 u38 38)⟩,⟨(R u116 Z2682 116),Z5856,(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨Z455,Z3707,Z6649,Z455⟩,⟨Z1295,Z4724,Z7264,Z1295⟩,⟨Z2089,(R (R Z5430 u87 87) u90 90),Z2089,Z2089⟩,⟨Z2961,Z6052,Z2961,Z2961⟩⟩,⟨⟨Z692,(R Z3934 u100 100),Z6788,Z692⟩,⟨Z1470,(R Z5174 u106 106),Z7482,Z1470⟩,⟨Z2250,(R Z5539 u90 90),Z2250,Z2250⟩,⟨(R u63 Z3140 63),Z6170,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3319,Z6404,(R u65 Z32 65)⟩,⟨(R Z966 u87 87),(R (R Z4344 u87 87) u106 106),Z7027,(R Z966 u87 87)⟩,⟨Z1712,Z5290,(R Z7732 u118 118),Z1712⟩,⟨(R u49 Z2518 49),Z5748,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3586,Z6546,(R u65 Z237 65)⟩,⟨(R Z1123 u88 88),Z4538,Z7177,(R Z1123 u88 88)⟩,⟨(R u102 Z1965 102),Z5368,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u49 Z2719 49),Z5935,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z536 u12 12),Z3747,Z6674,(R Z536 u12 12)⟩,⟨Z1311,(R Z5073 u87 87),Z7296,Z1311⟩,⟨(R Z2134 u106 106),(R Z5460 u87 87),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3012 u106 106),Z6082,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R Z721 u80 80),Z4172,Z6829,(R Z721 u80 80)⟩,⟨Z1503,Z5203,(R Z7595 u118 118),Z1503⟩,⟨Z2318,(R (R Z5568 u90 90) u106 106),Z2318,Z2318⟩,⟨Z3197,Z6204,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3380,Z6436,(R u65 Z65 65)⟩,⟨(R u116 Z1005 116),(R Z4380 u90 90),Z7058,(R u116 Z1005 116)⟩,⟨Z1782,Z5308,Z7758,Z1782⟩,⟨(R u113 Z2539 113),(R Z5779 u100 100),(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨(R u102 (R u72 Z288 72) 102),Z3635,Z6571,(R u102 (R u72 Z288 72) 102)⟩,⟨(R u24 Z1189 24),(R Z4588 u100 100),Z7215,(R u24 Z1189 24)⟩,⟨Z2015,Z5394,Z2015,Z2015⟩,⟨(R u63 Z2815 63),Z5986,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u76 Z605 76),Z3814,(R Z6711 u118 118),(R u76 Z605 76)⟩,⟨Z1390,(R Z5091 u87 87),Z7363,Z1390⟩,⟨Z2151,(R (R Z5489 u87 87) u106 106),Z2151,Z2151⟩,⟨(R u127 Z3056 127),Z6112,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4213 u100 100),Z6858,(R u79 Z752 79)⟩,⟨Z1519,(R Z5221 u87 87),Z7642,Z1519⟩,⟨Z2351,(R Z5598 u100 100),Z2351,Z2351⟩,⟨(R u63 Z3232 63),Z6234,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3493,Z6472,(R u65 Z127 65)⟩,⟨Z1057,Z4424,Z7112,Z1057⟩,⟨Z1823,(R Z5327 u90 90),(R Z7789 u118 118),Z1823⟩,⟨(R u49 Z2606 49),Z5830,(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z3680,Z6600,(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1260,Z4676,Z7239,Z1260⟩,⟨(R (R Z2053 u8 8) u38 38),Z5413,(R (R Z2053 u8 8) u38 38),(R (R Z2053 u8 8) u38 38)⟩,⟨(R (R Z2909 u88 88) u118 118),Z6016,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u79 Z645 79),Z3864,Z6747,(R u79 Z645 79)⟩,⟨(R Z1418 u12 12),(R Z5138 u100 100),Z7426,(R Z1418 u12 12)⟩,⟨Z2218,(R Z5510 u90 90),Z2218,Z2218⟩,⟨(R u116 Z3105 116),Z6142,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4264,Z6912,(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1549 u90 90),(R Z5240 u106 106),Z7667,(R Z1549 u90 90)⟩,⟨(R u102 Z2388 102),Z5659,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3255 127),Z6270,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3292 127),Z6318,(R u65 Z19 65)⟩,⟨Z926,(R (R Z4315 u87 87) u90 90),Z6987,Z926⟩,⟨(R Z1655 u80 80),(R Z5269 u100 100),Z7707,(R Z1655 u80 80)⟩,⟨Z2491,(R Z5734 u106 106),Z2491,Z2491⟩⟩,⟨⟨(R u76 (R u72 Z184 72) 76),Z3563,(R Z6526 u118 118),(R u76 (R u72 Z184 72) 76)⟩,⟨(R u24 Z1089 24),Z4508,Z7157,(R u24 Z1089 24)⟩,⟨(R u102 Z1901 102),Z5352,Z7836,(R u102 Z1901 102)⟩,⟨(R u116 Z2691 116),Z5863,(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨Z478,Z3716,Z6655,Z478⟩,⟨Z1299,(R Z5058 u87 87),Z7273,Z1299⟩,⟨Z2099,(R (R Z5436 u87 87) u106 106),Z2099,Z2099⟩,⟨Z2978,Z6060,Z2978,Z2978⟩⟩,⟨⟨Z696,(R Z4130 u87 87),Z6809,Z696⟩,⟨Z1480,Z5186,Z7568,Z1480⟩,⟨Z2259,(R (R (R Z5544 u90 90) u100 100) u106 106),Z2259,Z2259⟩,⟨(R u127 Z3154 127),Z6182,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3326,Z6410,(R u1 Z37 1)⟩,⟨(R u24 Z971 24),(R Z4352 u87 87),Z7038,(R u24 Z971 24)⟩,⟨(R Z1733 u38 38),(R Z5294 u106 106),Z7737,(R Z1733 u38 38)⟩,⟨(R u113 Z2527 113),Z5752,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3595,Z6551,(R (R Z269 u8 8) u38 38)⟩,⟨(R Z1127 u118 118),Z4546,(R Z7186 u118 118),(R Z1127 u118 118)⟩,⟨(R (R u102 Z1973 102) u118 118),Z5372,(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨(R u113 Z2744 113),Z5956,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3760,(R Z6683 u118 118),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1344,Z5077,Z7331,Z1344⟩,⟨Z2139,(R (R Z5465 u87 87) u100 100),Z2139,Z2139⟩,⟨(R (R Z3016 u90 90) u106 106),Z6088,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z730 15),Z4184,(R Z6837 u118 118),(R u15 Z730 15)⟩,⟨Z1507,Z5207,(R Z7603 u118 118),Z1507⟩,⟨Z2327,(R Z5573 u90 90),Z2327,Z2327⟩,⟨Z3203,Z6212,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3424,Z6448,(R u65 Z69 65)⟩,⟨(R u116 Z1012 116),(R (R Z4396 u90 90) u106 106),Z7081,(R u116 Z1012 116)⟩,⟨Z1788,(R Z5314 u87 87),Z7765,Z1788⟩,⟨(R u49 Z2547 49),(R Z5787 u100 100),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨Z300,Z3642,Z6579,Z300⟩,⟨(R u24 Z1197 24),Z4634,Z7220,(R u24 Z1197 24)⟩,⟨Z2024,(R Z5398 u106 106),Z2024,Z2024⟩,⟨(R u127 Z2834 127),Z5992,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z3829,Z6719,(R (R u76 Z612 76) u80 80)⟩,⟨Z1395,(R Z5102 u90 90),(R Z7381 u118 118),Z1395⟩,⟨Z2155,(R (R Z5493 u87 87) u106 106),Z2155,Z2155⟩,⟨(R u127 Z3063 127),Z6124,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R u79 Z757 79) u80 80),Z4232,(R Z6872 u118 118),(R (R u79 Z757 79) u80 80)⟩,⟨Z1528,(R (R Z5225 u90 90) u100 100),Z7647,Z1528⟩,⟨Z2358,Z5604,Z2358,Z2358⟩,⟨(R u63 Z3238 63),Z6248,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨Z139,Z3500,(R Z6486 u118 118),Z139⟩,⟨(R Z1072 u87 87),(R Z4444 u106 106),Z7123,(R Z1072 u87 87)⟩,⟨Z1831,(R Z5332 u90 90),Z7798,Z1831⟩,⟨(R u49 Z2610 49),Z5837,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3689,Z6611,(R u1 Z414 1)⟩,⟨Z1280,Z4688,Z7244,Z1280⟩,⟨(R u102 (R u72 Z2060 72) 102),Z5417,(R u102 (R u72 Z2060 72) 102),(R u102 (R u72 Z2060 72) 102)⟩,⟨(R u49 Z2927 49),Z6026,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z656 79),Z3874,Z6752,(R u79 Z656 79)⟩,⟨Z1429,Z5146,(R Z7442 u118 118),Z1429⟩,⟨Z2230,(R Z5519 u90 90),Z2230,Z2230⟩,⟨(R u116 Z3111 116),Z6148,(R u116 Z3111 116),(R u116 Z3111 116)⟩⟩,⟨⟨Z881,Z4272,Z6933,Z881⟩,⟨Z1553,Z5247,Z7677,Z1553⟩,⟨(R Z2397 u106 106),(R Z5692 u106 106),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3259 127),Z6278,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 Z3296 127),Z6330,(R u65 Z23 65)⟩,⟨Z937,(R Z4322 u87 87),(R Z6999 u118 118),Z937⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5274 u100 100),(R Z7716 u118 118),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2503 u80 80),Z5739,(R Z2503 u80 80),(R Z2503 u80 80)⟩⟩,⟨⟨(R u1 Z206 1),Z3570,Z6534,(R u1 Z206 1)⟩,⟨Z1093,(R Z4515 u100 100),Z7162,Z1093⟩,⟨(R u102 Z1951 102),Z5359,Z7845,(R u102 Z1951 102)⟩,⟨(R u116 (R Z2697 u100 100) 116),Z5871,(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩⟩,⟨⟨(R Z483 u12 12),Z3722,Z6660,(R Z483 u12 12)⟩,⟨Z1303,Z5062,(R Z7281 u118 118),Z1303⟩,⟨Z2108,(R Z5448 u87 87),Z2108,Z2108⟩,⟨Z2985,Z6066,Z2985,Z2985⟩⟩,⟨⟨Z707,Z4142,Z6819,Z707⟩,⟨Z1494,(R Z5194 u90 90),Z7578,Z1494⟩,⟨(R u76 Z2275 76),(R (R Z5548 u90 90) u100 100),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u127 Z3165 127),Z6190,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3353,Z6420,(R u1 Z41 1)⟩,⟨(R u24 Z976 24),(R Z4360 u87 87),Z7043,(R u24 Z976 24)⟩,⟨(R Z1737 u38 38),Z5298,Z7744,(R Z1737 u38 38)⟩,⟨(R u113 Z2531 113),(R (R Z5769 u100 100) u106 106),(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R (R Z273 u8 8) u38 38),Z3614,Z6556,(R (R Z273 u8 8) u38 38)⟩,⟨(R u24 Z1135 24),(R Z4560 u100 100),Z7192,(R u24 Z1135 24)⟩,⟨Z1977,(R Z5377 u100 100),Z1977,Z1977⟩,⟨Z2771,Z5963,Z2771,Z2771⟩⟩,⟨⟨(R u79 Z556 79),Z3764,Z6687,(R u79 Z556 79)⟩,⟨Z1357,Z5082,Z7338,Z1357⟩,⟨Z2143,(R (R Z5470 u87 87) u100 100),Z2143,Z2143⟩,⟨(R u63 Z3025 63),Z6099,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4194 u87 87),Z6842,(R u15 Z735 15)⟩,⟨Z1511,(R Z5211 u87 87),Z7617,Z1511⟩,⟨Z2341,(R Z5577 u90 90),Z2341,Z2341⟩,⟨Z3219,Z6218,Z3219,Z3219⟩⟩⟩,⟨⟨⟨Z88,Z3456,Z6455,Z88⟩,⟨Z1025,(R Z4408 u90 90),Z7098,Z1025⟩,⟨(R Z1812 u100 100),(R Z5319 u87 87),Z7775,(R Z1812 u100 100)⟩,⟨(R u49 Z2551 49),(R Z5819 u106 106),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u79 (R u72 Z335 72) 79),Z3651,Z6584,(R u79 (R u72 Z335 72) 79)⟩,⟨Z1236,Z4648,Z7227,Z1236⟩,⟨Z2029,(R Z5402 u106 106),Z2029,Z2029⟩,⟨(R u127 Z2849 127),Z5999,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z3848,Z6726,(R (R u76 Z617 76) u80 80)⟩,⟨Z1401,(R (R Z5108 u90 90) u106 106),Z7391,Z1401⟩,⟨Z2162,(R Z5499 u87 87),Z2162,Z2162⟩,⟨Z3087,Z6130,Z3087,Z3087⟩⟩,⟨⟨Z811,Z4244,Z6880,Z811⟩,⟨Z1535,(R Z5231 u90 90),Z7653,Z1535⟩,⟨Z2367,(R Z5613 u100 100),Z2367,Z2367⟩,⟨(R u63 Z3247 63),Z6255,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z3517,Z6492,(R (R Z162 u8 8) u12 12)⟩,⟨(R u24 Z1077 24),Z4458,Z7131,(R u24 Z1077 24)⟩,⟨(R Z1843 u52 52),(R Z5336 u90 90),Z7807,(R Z1843 u52 52)⟩,⟨(R u116 (R u113 Z2624 113) 116),(R Z5842 u106 106),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩⟩,⟨⟨(R u65 Z437 65),Z3694,Z6626,(R u65 Z437 65)⟩,⟨(R Z1286 u90 90),Z4700,Z7250,(R Z1286 u90 90)⟩,⟨(R u102 Z2070 102),(R (R (R Z5421 u87 87) u90 90) u100 100),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u113 Z2943 113),Z6032,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z660 79),Z3879,Z6759,(R u79 Z660 79)⟩,⟨(R u76 Z1439 76),(R Z5152 u100 100),Z7452,(R u76 Z1439 76)⟩,⟨Z2240,(R Z5530 u90 90),Z2240,Z2240⟩,⟨(R u116 Z3115 116),Z6154,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z887,(R Z4288 u106 106),(R Z6944 u118 118),Z887⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5254,(R Z7687 u118 118),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5710 u100 100) u106 106),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3264,Z6290,Z3264,Z3264⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u63 Z3269 63),Z6302,(R u1 Z4 1)⟩,⟨(R Z912 u90 90),Z4302,Z6973,(R Z912 u90 90)⟩,⟨(R u24 Z1617 24),(R Z5261 u106 106),Z7696,(R u24 Z1617 24)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5716 u100 100),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨(R (R Z167 u8 8) u12 12),Z3536,Z6502,(R (R Z167 u8 8) u12 12)⟩,⟨Z1082,(R Z4476 u100 100),Z7139,Z1082⟩,⟨(R Z1892 u38 38),Z5341,Z7818,(R Z1892 u38 38)⟩,⟨(R u113 Z2636 113),(R Z5852 u106 106),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3703,Z6634,(R u65 Z449 65)⟩,⟨Z1292,Z4716,Z7258,Z1292⟩,⟨Z2084,(R (R Z5427 u87 87) u90 90),Z2084,Z2084⟩,⟨(R u113 Z2955 113),Z6042,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z689,Z3885,Z6774,Z689⟩,⟨Z1465,Z5169,Z7474,Z1465⟩,⟨Z2245,(R Z5536 u90 90),Z2245,Z2245⟩,⟨(R u63 Z3128 63),Z6166,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3316,Z6347,(R u65 Z29 65)⟩,⟨Z951,(R Z4338 u87 87),(R Z7020 u118 118),Z951⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5287,Z7726,(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2511 49),Z5745,(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3579,Z6540,(R u65 Z226 65)⟩,⟨Z1108,Z4530,(R Z7172 u118 118),Z1108⟩,⟨(R u102 Z1959 102),Z5365,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u49 Z2707 49),Z5911,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z3738,Z6670,(R (R Z510 u90 90) u106 106)⟩,⟨Z1308,Z5069,(R Z7288 u118 118),Z1308⟩,⟨(R Z2130 u106 106),(R (R Z5457 u87 87) u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2991,Z6078,Z2991,Z2991⟩⟩,⟨⟨(R Z718 u80 80),Z4160,Z6825,(R Z718 u80 80)⟩,⟨Z1500,Z5200,Z7590,Z1500⟩,⟨Z2300,(R Z5563 u90 90),Z2300,Z2300⟩,⟨Z3194,Z6198,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3375,Z6430,(R u65 Z62 65)⟩,⟨(R u24 Z987 24),(R Z4372 u90 90),(R Z7051 u118 118),(R u24 Z987 24)⟩,⟨Z1772,Z5303,Z7754,Z1772⟩,⟨(R u113 Z2536 113),(R Z5775 u100 100),(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u72 Z285 72),Z3620,Z6567,(R u72 Z285 72)⟩,⟨(R u24 Z1184 24),(R Z4576 u100 100),Z7198,(R u24 Z1184 24)⟩,⟨Z2002,(R Z5390 u106 106),Z2002,Z2002⟩,⟨(R Z2779 u38 38),Z5980,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u76 Z599 76),Z3810,Z6699,(R u76 Z599 76)⟩,⟨Z1369,(R (R Z5088 u87 87) u90 90),Z7356,Z1369⟩,⟨Z2148,(R Z5486 u87 87),Z2148,Z2148⟩,⟨(R u127 Z3049 127),Z6106,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4204,Z6850,(R u79 Z749 79)⟩,⟨Z1516,(R Z5218 u87 87),(R Z7632 u118 118),Z1516⟩,⟨Z2347,(R Z5585 u90 90),Z2347,Z2347⟩,⟨(R Z3227 u118 118),Z6230,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3488,Z6464,(R u65 Z117 65)⟩,⟨Z1045,(R Z4418 u90 90),Z7107,Z1045⟩,⟨Z1819,(R Z5324 u87 87),Z7783,Z1819⟩,⟨(R u113 Z2576 113),Z5826,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u72 Z392 72),Z3666,(R Z6596 u118 118),(R u72 Z392 72)⟩,⟨Z1256,(R Z4664 u106 106),(R Z7236 u118 118),Z1256⟩,⟨Z2047,Z5408,Z2047,Z2047⟩,⟨(R Z2880 u52 52),Z6011,(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨(R u15 Z622 15),Z3860,Z6738,(R u15 Z622 15)⟩,⟨Z1412,(R Z5131 u106 106),Z7417,Z1412⟩,⟨Z2212,(R Z5506 u87 87),Z2212,Z2212⟩,⟨(R Z3096 u52 52),Z6136,(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4258 u90 90),Z6907,(R u113 (R u65 Z847 65) 113)⟩,⟨Z1546,Z5236,Z7659,Z1546⟩,⟨(R u102 Z2382 102),Z5639,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3252 127),Z6264,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u63 Z3273 63),Z6310,(R u1 Z9 1)⟩,⟨Z917,Z4310,Z6982,Z917⟩,⟨Z1629,Z5265,(R Z7703 u118 118),Z1629⟩,⟨Z2477,Z5730,Z2477,Z2477⟩⟩,⟨⟨(R u76 (R u72 Z178 72) 76),Z3559,Z6514,(R u76 (R u72 Z178 72) 76)⟩,⟨Z1086,Z4496,Z7147,Z1086⟩,⟨Z1897,Z5349,(R Z7832 u118 118),Z1897⟩,⟨(R u116 Z2684 116),Z5857,(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨Z459,Z3708,Z6650,Z459⟩,⟨Z1296,Z4728,Z7267,Z1296⟩,⟨Z2090,(R Z5431 u87 87),Z2090,Z2090⟩,⟨Z2965,Z6054,Z2965,Z2965⟩⟩,⟨⟨Z693,Z3966,(R Z6791 u118 118),Z693⟩,⟨Z1471,(R Z5177 u106 106),Z7485,Z1471⟩,⟨Z2253,(R Z5540 u90 90),Z2253,Z2253⟩,⟨(R u127 Z3151 127),Z6172,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3323,Z6406,(R u65 Z34 65)⟩,⟨Z967,(R Z4346 u87 87),(R Z7029 u118 118),Z967⟩,⟨Z1726,Z5291,Z7734,Z1726⟩,⟨(R u49 Z2524 49),Z5749,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3589,Z6547,(R u65 Z238 65)⟩,⟨(R (R Z1124 u88 88) u118 118),Z4540,Z7179,(R (R Z1124 u88 88) u118 118)⟩,⟨(R u102 Z1968 102),Z5369,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u113 Z2738 113),Z5939,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3756,Z6675,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1313,(R Z5074 u90 90),Z7302,Z1313⟩,⟨Z2135,(R Z5461 u87 87),Z2135,Z2135⟩,⟨(R Z3013 u90 90),Z6083,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u15 Z726 15),Z4176,Z6830,(R u15 Z726 15)⟩,⟨Z1504,Z5204,Z7596,Z1504⟩,⟨Z2319,(R (R Z5569 u90 90) u106 106),Z2319,Z2319⟩,⟨Z3198,Z6206,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3417,(R Z6442 u118 118),(R u65 Z66 65)⟩,⟨(R u116 Z1006 116),(R (R Z4381 u90 90) u100 100),Z7062,(R u116 Z1006 116)⟩,⟨Z1783,Z5309,Z7759,Z1783⟩,⟨(R u113 Z2540 113),(R Z5783 u100 100),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u102 (R u72 Z289 72) 102),Z3637,Z6572,(R u102 (R u72 Z289 72) 102)⟩,⟨(R u24 Z1191 24),(R Z4624 u106 106),Z7216,(R u24 Z1191 24)⟩,⟨Z2016,Z5395,Z2016,Z2016⟩,⟨(R u63 Z2823 63),Z5988,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u76 Z606 76),Z3816,(R Z6712 u118 118),(R u76 Z606 76)⟩,⟨Z1392,(R Z5098 u87 87),Z7365,Z1392⟩,⟨Z2152,(R (R Z5490 u87 87) u106 106),Z2152,Z2152⟩,⟨(R u127 Z3057 127),Z6118,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4216 u100 100),Z6863,(R u79 Z753 79)⟩,⟨Z1520,(R Z5222 u90 90),Z7643,Z1520⟩,⟨Z2352,(R Z5601 u106 106),Z2352,Z2352⟩,⟨(R u63 Z3233 63),Z6242,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3495,Z6474,(R u65 Z128 65)⟩,⟨Z1058,Z4428,Z7113,Z1058⟩,⟨Z1825,(R Z5328 u90 90),Z7790,Z1825⟩,⟨(R u49 Z2607 49),Z5831,(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z3683,Z6607,(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1273,Z4678,Z7240,Z1273⟩,⟨(R (R Z2054 u8 8) u38 38),Z5414,(R (R Z2054 u8 8) u38 38),(R (R Z2054 u8 8) u38 38)⟩,⟨Z2912,(R Z6022 u118 118),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z646 79),Z3866,Z6748,(R u79 Z646 79)⟩,⟨(R Z1420 u12 12),Z5140,Z7429,(R Z1420 u12 12)⟩,⟨Z2223,(R (R Z5514 u90 90) u106 106),Z2223,Z2223⟩,⟨(R u116 Z3106 116),Z6144,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z864,Z4266,(R Z6915 u118 118),Z864⟩,⟨Z1550,Z5241,Z7668,Z1550⟩,⟨(R u102 Z2389 102),Z5662,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3256 127),Z6272,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3293 127),Z6320,(R u65 Z20 65)⟩,⟨Z934,(R (R Z4316 u87 87) u90 90),(R Z6990 u118 118),Z934⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5270 u100 100) u106 106),(R Z7710 u118 118),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2497,(R Z5735 u106 106),Z2497,Z2497⟩⟩,⟨⟨Z194,Z3564,(R Z6528 u118 118),Z194⟩,⟨(R u24 Z1090 24),Z4510,Z7158,(R u24 Z1090 24)⟩,⟨(R u102 Z1905 102),(R Z5353 u100 100),Z7839,(R u102 Z1905 102)⟩,⟨(R u116 (R Z2694 u100 100) 116),Z5864,(R u116 (R Z2694 u100 100) 116),(R u116 (R Z2694 u100 100) 116)⟩⟩,⟨⟨(R Z480 u12 12),Z3718,Z6656,(R Z480 u12 12)⟩,⟨Z1300,(R Z5059 u90 90),(R Z7276 u118 118),Z1300⟩,⟨Z2104,(R Z5439 u87 87),Z2104,Z2104⟩,⟨Z2980,Z6062,Z2980,Z2980⟩⟩,⟨⟨Z697,(R Z4132 u87 87),Z6813,Z697⟩,⟨Z1481,Z5187,Z7573,Z1481⟩,⟨(R Z2264 u12 12),(R (R Z5545 u90 90) u100 100),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u127 Z3162 127),Z6184,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3327,Z6411,(R u1 Z38 1)⟩,⟨Z972,(R Z4354 u87 87),Z7040,Z972⟩,⟨(R Z1734 u38 38),(R Z5295 u106 106),(R Z7739 u118 118),(R Z1734 u38 38)⟩,⟨(R u113 Z2528 113),(R Z5762 u100 100),(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3596,Z6552,(R (R Z270 u8 8) u38 38)⟩,⟨(R (R Z1128 u88 88) u118 118),Z4548,Z7187,(R (R Z1128 u88 88) u118 118)⟩,⟨(R (R u102 Z1974 102) u118 118),(R Z5374 u100 100),(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨(R u113 Z2745 113),Z5959,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z550 79),Z3761,(R Z6684 u118 118),(R u79 Z550 79)⟩,⟨Z1345,(R Z5078 u100 100),Z7333,Z1345⟩,⟨Z2140,(R (R (R Z5466 u87 87) u100 100) u106 106),Z2140,Z2140⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z6094 u118 118),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z731 15),Z4186,Z6838,(R u15 Z731 15)⟩,⟨Z1508,(R (R Z5208 u87 87) u90 90),Z7604,Z1508⟩,⟨Z2328,(R Z5574 u90 90),Z2328,Z2328⟩,⟨Z3210,Z6214,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3451,Z6450,(R u65 Z70 65)⟩,⟨(R u116 Z1016 116),(R Z4400 u90 90),Z7095,(R u116 Z1016 116)⟩,⟨Z1789,(R Z5315 u87 87),(R Z7768 u118 118),Z1789⟩,⟨(R u49 Z2548 49),(R Z5788 u100 100),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3645,Z6580,(R u15 Z320 15)⟩,⟨(R u24 Z1200 24),Z4636,Z7222,(R u24 Z1200 24)⟩,⟨Z2025,(R Z5399 u106 106),Z2025,Z2025⟩,⟨(R u127 Z2837 127),Z5994,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z3830,Z6720,(R (R u76 Z613 76) u80 80)⟩,⟨Z1396,(R Z5103 u90 90),Z7382,Z1396⟩,⟨Z2156,(R Z5495 u87 87),Z2156,Z2156⟩,⟨Z3068,Z6126,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z761 15),Z4236,Z6873,(R u15 Z761 15)⟩,⟨Z1529,(R Z5227 u90 90),Z7648,Z1529⟩,⟨Z2360,Z5606,Z2360,Z2360⟩,⟨(R u63 Z3239 63),Z6250,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨Z141,Z3501,(R Z6488 u118 118),Z141⟩,⟨Z1074,Z4448,(R Z7126 u118 118),Z1074⟩,⟨Z1833,(R (R Z5333 u90 90) u106 106),Z7802,Z1833⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z5838 u106 106),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩⟩,⟨⟨(R u1 Z415 1),Z3690,Z6612,(R u1 Z415 1)⟩,⟨(R Z1282 u90 90),Z4692,(R Z7246 u118 118),(R Z1282 u90 90)⟩,⟨Z2064,(R (R Z5418 u87 87) u90 90),Z2064,Z2064⟩,⟨(R u49 Z2930 49),Z6027,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z657 79),Z3875,Z6753,(R u79 Z657 79)⟩,⟨(R u76 Z1430 76),Z5147,Z7443,(R u76 Z1430 76)⟩,⟨Z2236,(R Z5520 u90 90),Z2236,Z2236⟩,⟨(R u116 Z3112 116),Z6150,(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨Z882,(R Z4274 u100 100),Z6935,Z882⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5248 u100 100),Z7678,(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2401,Z5694,Z2401,Z2401⟩,⟨(R u127 Z3260 127),Z6280,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 Z3297 127),Z6334,(R u65 Z24 65)⟩,⟨Z938,(R Z4324 u87 87),Z7000,Z938⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5275 u100 100),Z7717,(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2504 u80 80),Z5741,(R Z2504 u80 80),(R Z2504 u80 80)⟩⟩,⟨⟨(R u1 Z211 1),Z3572,Z6535,(R u1 Z211 1)⟩,⟨Z1094,(R Z4516 u100 100),Z7163,Z1094⟩,⟨(R u102 Z1952 102),Z5360,(R Z7848 u118 118),(R u102 Z1952 102)⟩,⟨(R u116 (R Z2698 u100 100) 116),Z5883,(R u116 (R Z2698 u100 100) 116),(R u116 (R Z2698 u100 100) 116)⟩⟩,⟨⟨Z484,Z3729,(R Z6666 u118 118),Z484⟩,⟨Z1304,(R Z5063 u100 100),Z7282,Z1304⟩,⟨Z2109,(R Z5450 u87 87),Z2109,Z2109⟩,⟨Z2986,Z6067,Z2986,Z2986⟩⟩,⟨⟨Z714,Z4144,Z6820,Z714⟩,⟨Z1495,Z5195,Z7583,Z1495⟩,⟨(R u76 Z2278 76),(R (R Z5549 u90 90) u100 100),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u127 Z3166 127),Z6192,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3357,Z6422,(R u1 Z42 1)⟩,⟨Z978,(R Z4362 u87 87),Z7044,Z978⟩,⟨(R (R Z1762 u100 100) u106 106),Z5299,Z7747,(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2532 113),(R (R Z5770 u100 100) u106 106),(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u72 Z275 72),Z3615,(R Z6562 u118 118),(R u72 Z275 72)⟩,⟨Z1141,(R (R Z4564 u100 100) u106 106),Z7193,Z1141⟩,⟨Z1978,(R Z5378 u100 100),Z1978,Z1978⟩,⟨Z2775,Z5964,Z2775,Z2775⟩⟩,⟨⟨(R u79 Z557 79),Z3765,Z6688,(R u79 Z557 79)⟩,⟨Z1362,Z5084,Z7342,Z1362⟩,⟨Z2144,(R (R Z5471 u87 87) u100 100),Z2144,Z2144⟩,⟨(R u63 Z3031 63),Z6100,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4196 u87 87),Z6843,(R u15 Z737 15)⟩,⟨Z1512,(R (R Z5212 u87 87) u100 100),Z7618,Z1512⟩,⟨Z2342,(R Z5580 u90 90),Z2342,Z2342⟩,⟨Z3222,Z6220,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3458,Z6456,(R u1 Z91 1)⟩,⟨Z1031,(R Z4412 u90 90),Z7100,Z1031⟩,⟨(R Z1813 u100 100),(R (R Z5320 u87 87) u106 106),Z7776,(R Z1813 u100 100)⟩,⟨(R u116 (R u113 Z2569 113) 116),(R Z5821 u106 106),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩⟩,⟨⟨(R u79 Z341 79),Z3654,Z6587,(R u79 Z341 79)⟩,⟨Z1241,(R Z4652 u106 106),Z7228,Z1241⟩,⟨Z2030,Z5403,Z2030,Z2030⟩,⟨(R Z2855 u87 87),Z6002,(R Z2855 u87 87),(R Z2855 u87 87)⟩⟩,⟨⟨Z618,Z3849,(R Z6729 u118 118),Z618⟩,⟨Z1403,(R Z5113 u90 90),Z7394,Z1403⟩,⟨Z2189,(R Z5501 u87 87),Z2189,Z2189⟩,⟨(R Z3092 u52 52),Z6131,(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4248,(R Z6883 u118 118),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1536,(R Z5232 u90 90),Z7654,Z1536⟩,⟨(R Z2369 u38 38),(R Z5615 u100 100),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3248 127),Z6256,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3519,Z6494,(R (R Z163 u8 8) u12 12)⟩,⟨(R u24 Z1078 24),Z4460,Z7132,(R u24 Z1078 24)⟩,⟨(R Z1844 u52 52),(R Z5337 u90 90),Z7808,(R Z1844 u52 52)⟩,⟨(R u113 Z2632 113),(R Z5843 u106 106),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3696,Z6627,(R u65 Z440 65)⟩,⟨Z1287,Z4704,Z7251,Z1287⟩,⟨(R u102 (R u72 Z2071 72) 102),(R (R Z5423 u87 87) u90 90),(R u102 (R u72 Z2071 72) 102),(R u102 (R u72 Z2071 72) 102)⟩,⟨(R u113 Z2946 113),Z6034,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z669,Z3880,(R Z6762 u118 118),Z669⟩,⟨(R u76 Z1440 76),(R Z5153 u100 100),Z7456,(R u76 Z1440 76)⟩,⟨Z2241,(R Z5531 u90 90),Z2241,Z2241⟩,⟨(R u116 Z3117 116),Z6155,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z888,Z4292,Z6961,Z888⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5255,Z7688,(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5711 u100 100),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3265 63),Z6291,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u63 Z3270 63),Z6304,(R u1 Z5 1)⟩,⟨Z913,Z4304,Z6977,Z913⟩,⟨(R u24 Z1620 24),Z5262,Z7698,(R u24 Z1620 24)⟩,⟨Z2454,(R Z5725 u106 106),Z2454,Z2454⟩⟩,⟨⟨(R u76 (R u72 Z172 72) 76),Z3546,Z6504,(R u76 (R u72 Z172 72) 76)⟩,⟨Z1083,Z4484,Z7140,Z1083⟩,⟨(R Z1893 u38 38),(R Z5342 u100 100),Z7822,(R Z1893 u38 38)⟩,⟨(R u116 Z2678 116),Z5853,(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨(R u65 Z450 65),Z3704,Z6636,(R u65 Z450 65)⟩,⟨Z1293,Z4718,Z7260,Z1293⟩,⟨Z2086,(R (R Z5428 u87 87) u90 90),Z2086,Z2086⟩,⟨(R u113 Z2956 113),Z6044,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z690,Z3886,(R Z6777 u118 118),Z690⟩,⟨Z1468,(R Z5172 u106 106),Z7479,Z1468⟩,⟨Z2247,(R Z5537 u90 90),Z2247,Z2247⟩,⟨(R u63 Z3137 63),Z6167,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3317,Z6348,(R u65 Z30 65)⟩,⟨(R Z964 u87 87),(R Z4340 u87 87),Z7022,(R Z964 u87 87)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5288,(R Z7728 u118 118),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2514 49),Z5746,(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3581,Z6542,(R u65 Z227 65)⟩,⟨Z1110,Z4532,Z7175,Z1110⟩,⟨(R u102 Z1961 102),(R Z5366 u106 106),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u49 Z2712 49),Z5915,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z512,Z3739,Z6671,Z512⟩,⟨Z1309,Z5070,Z7289,Z1309⟩,⟨(R Z2131 u106 106),(R Z5458 u87 87),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2992,Z6079,Z2992,Z2992⟩⟩,⟨⟨(R Z719 u80 80),(R Z4164 u106 106),(R Z6827 u118 118),(R Z719 u80 80)⟩,⟨Z1501,(R Z5201 u106 106),Z7591,Z1501⟩,⟨Z2312,(R Z5564 u90 90),Z2312,Z2312⟩,⟨Z3195,Z6199,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3376,Z6432,(R u65 Z63 65)⟩,⟨Z999,(R Z4374 u90 90),Z7052,Z999⟩,⟨Z1773,Z5306,Z7755,Z1773⟩,⟨(R u113 Z2537 113),(R Z5776 u100 100),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u102 (R u72 Z286 72) 102),Z3632,Z6568,(R u102 (R u72 Z286 72) 102)⟩,⟨(R u24 Z1186 24),(R Z4580 u100 100),(R Z7200 u118 118),(R u24 Z1186 24)⟩,⟨Z2004,Z5392,Z2004,Z2004⟩,⟨Z2806,Z5982,Z2806,Z2806⟩⟩,⟨⟨(R u76 Z600 76),Z3811,Z6700,(R u76 Z600 76)⟩,⟨Z1388,(R Z5089 u87 87),Z7357,Z1388⟩,⟨Z2149,(R Z5487 u87 87),Z2149,Z2149⟩,⟨(R u127 Z3050 127),Z6108,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4210,Z6851,(R u79 Z750 79)⟩,⟨Z1517,(R Z5219 u87 87),Z7638,Z1517⟩,⟨Z2348,(R Z5586 u90 90),Z2348,Z2348⟩,⟨(R Z3228 u118 118),Z6231,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3489,Z6468,(R u65 Z118 65)⟩,⟨Z1046,(R Z4419 u90 90),Z7108,Z1046⟩,⟨Z1820,(R Z5325 u87 87),Z7786,Z1820⟩,⟨(R u113 Z2577 113),Z5827,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z3668,Z6598,(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1257,(R Z4668 u106 106),Z7237,Z1257⟩,⟨(R Z2051 u38 38),Z5411,(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R u116 Z2891 116),Z6012,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R u15 Z631 15),Z3861,Z6742,(R u15 Z631 15)⟩,⟨(R Z1415 u12 12),Z5135,(R Z7421 u118 118),(R Z1415 u12 12)⟩,⟨Z2214,(R Z5508 u87 87),Z2214,Z2214⟩,⟨(R Z3097 u52 52),Z6138,(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4260 u90 90),Z6908,(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1547 u90 90),(R Z5237 u100 100),Z7662,(R Z1547 u90 90)⟩,⟨(R u102 Z2383 102),Z5643,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3253 127),Z6266,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u63 Z3274 63),Z6311,(R u1 Z12 1)⟩,⟨Z922,Z4312,Z6983,Z922⟩,⟨Z1645,Z5266,Z7704,Z1645⟩,⟨Z2478,(R Z5732 u106 106),Z2478,Z2478⟩⟩,⟨⟨(R u72 Z179 72),Z3560,Z6516,(R u72 Z179 72)⟩,⟨(R u24 Z1087 24),Z4500,Z7151,(R u24 Z1087 24)⟩,⟨(R u102 Z1899 102),Z5350,Z7833,(R u102 Z1899 102)⟩,⟨(R u116 Z2686 116),Z5858,(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨Z465,Z3710,Z6652,Z465⟩,⟨Z1297,Z4732,(R Z7270 u118 118),Z1297⟩,⟨Z2093,(R (R Z5433 u87 87) u100 100),Z2093,Z2093⟩,⟨Z2969,Z6056,Z2969,Z2969⟩⟩,⟨⟨Z694,Z4126,Z6792,Z694⟩,⟨Z1478,Z5179,(R Z7488 u118 118),Z1478⟩,⟨Z2254,(R Z5541 u90 90),Z2254,Z2254⟩,⟨(R u127 Z3152 127),Z6174,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨Z35,Z3324,Z6407,Z35⟩,⟨(R Z969 u87 87),(R Z4348 u87 87),Z7030,(R Z969 u87 87)⟩,⟨Z1727,(R Z5292 u106 106),Z7735,Z1727⟩,⟨(R u113 Z2525 113),Z5750,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3591,Z6548,(R u65 Z239 65)⟩,⟨(R (R Z1125 u88 88) u118 118),Z4542,Z7181,(R (R Z1125 u88 88) u118 118)⟩,⟨(R (R u102 Z1971 102) u118 118),Z5370,(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨(R u113 Z2739 113),Z5954,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3758,Z6676,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1341,Z5075,(R Z7305 u118 118),Z1341⟩,⟨Z2137,(R Z5462 u87 87),Z2137,Z2137⟩,⟨(R (R Z3014 u90 90) u106 106),Z6084,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z727 15),Z4178,Z6832,(R u15 Z727 15)⟩,⟨Z1505,Z5205,Z7598,Z1505⟩,⟨Z2321,(R (R Z5570 u90 90) u106 106),Z2321,Z2321⟩,⟨Z3200,Z6210,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3418,(R Z6444 u118 118),(R u65 Z67 65)⟩,⟨Z1010,(R (R Z4384 u90 90) u100 100),Z7067,Z1010⟩,⟨Z1786,Z5312,(R Z7761 u118 118),Z1786⟩,⟨Z2541,(R Z5784 u100 100),Z2541,Z2541⟩⟩,⟨⟨(R u102 Z291 102),Z3639,Z6574,(R u102 Z291 102)⟩,⟨(R u24 Z1193 24),Z4628,Z7217,(R u24 Z1193 24)⟩,⟨Z2019,Z5396,Z2019,Z2019⟩,⟨(R u63 Z2824 63),Z5990,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u76 Z607 76),Z3817,Z6714,(R u76 Z607 76)⟩,⟨Z1393,(R Z5099 u87 87),Z7369,Z1393⟩,⟨Z2153,(R (R Z5491 u87 87) u106 106),Z2153,Z2153⟩,⟨(R u127 Z3061 127),Z6120,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4224,Z6864,(R u79 Z754 79)⟩,⟨Z1522,(R Z5223 u90 90),Z7645,Z1522⟩,⟨Z2354,Z5602,Z2354,Z2354⟩,⟨(R u63 Z3235 63),Z6244,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3496,Z6476,(R u65 Z129 65)⟩,⟨(R Z1070 u87 87),(R Z4432 u100 100),Z7117,(R Z1070 u87 87)⟩,⟨Z1827,(R Z5329 u90 90),Z7793,Z1827⟩,⟨(R u49 Z2608 49),Z5833,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),Z3684,Z6608,(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨Z1274,Z4680,Z7241,Z1274⟩,⟨(R u102 Z2058 102),Z5415,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u49 Z2920 49),(R Z6023 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z647 79),Z3868,Z6749,(R u79 Z647 79)⟩,⟨(R u76 Z1426 76),Z5144,Z7433,(R u76 Z1426 76)⟩,⟨Z2224,(R Z5515 u90 90),Z2224,Z2224⟩,⟨(R u116 Z3108 116),Z6146,(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨Z875,Z4268,Z6916,Z875⟩,⟨(R Z1551 u90 90),Z5243,Z7672,(R Z1551 u90 90)⟩,⟨Z2390,Z5683,Z2390,Z2390⟩,⟨(R u127 Z3257 127),Z6274,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3294 127),Z6326,(R u65 Z21 65)⟩,⟨Z935,(R Z4318 u87 87),Z6991,Z935⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5271 u100 100),Z7711,(R (R Z1657 u80 80) u88 88)⟩,⟨Z2501,(R Z5736 u106 106),Z2501,Z2501⟩⟩,⟨⟨(R u1 Z200 1),Z3566,Z6530,(R u1 Z200 1)⟩,⟨(R u24 Z1091 24),Z4512,Z7159,(R u24 Z1091 24)⟩,⟨Z1911,Z5355,(R Z7842 u118 118),Z1911⟩,⟨(R u116 Z2695 116),Z5865,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R Z481 u12 12),Z3719,Z6658,(R Z481 u12 12)⟩,⟨Z1301,Z5060,Z7277,Z1301⟩,⟨Z2105,(R Z5441 u87 87),Z2105,Z2105⟩,⟨Z2981,Z6063,Z2981,Z2981⟩⟩,⟨⟨Z702,(R Z4136 u90 90),(R Z6816 u118 118),Z702⟩,⟨Z1482,Z5189,(R Z7576 u118 118),Z1482⟩,⟨(R Z2267 u12 12),(R (R Z5546 u90 90) u100 100),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u127 Z3163 127),Z6186,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3351,Z6412,(R u1 Z39 1)⟩,⟨Z973,(R Z4356 u87 87),Z7041,Z973⟩,⟨(R Z1735 u38 38),(R Z5296 u106 106),Z7740,(R Z1735 u38 38)⟩,⟨(R u113 Z2529 113),(R Z5764 u100 100),(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3602,Z6554,(R (R Z271 u8 8) u38 38)⟩,⟨(R u24 Z1130 24),Z4550,Z7189,(R u24 Z1130 24)⟩,⟨(R (R u102 Z1975 102) u118 118),(R (R Z5375 u100 100) u106 106),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨Z2762,Z5960,Z2762,Z2762⟩⟩,⟨⟨(R u79 Z551 79),Z3762,Z6685,(R u79 Z551 79)⟩,⟨Z1355,Z5080,Z7334,Z1355⟩,⟨Z2141,(R (R Z5467 u87 87) u100 100),Z2141,Z2141⟩,⟨Z3018,(R Z6096 u118 118),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z732 15),Z4188,Z6839,(R u15 Z732 15)⟩,⟨Z1509,(R Z5209 u87 87),Z7607,Z1509⟩,⟨Z2331,(R Z5575 u90 90),Z2331,Z2331⟩,⟨Z3213,Z6215,Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3452,Z6452,(R u65 Z71 65)⟩,⟨(R Z1017 u88 88),(R Z4404 u90 90),Z7096,(R Z1017 u88 88)⟩,⟨Z1808,(R Z5316 u87 87),Z7770,Z1808⟩,⟨(R u49 Z2549 49),(R Z5817 u106 106),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u79 (R u72 Z328 72) 79),Z3647,Z6582,(R u79 (R u72 Z328 72) 79)⟩,⟨(R u24 (R Z1208 u8 8) 24),Z4640,(R Z7225 u118 118),(R u24 (R Z1208 u8 8) 24)⟩,⟨Z2027,(R Z5400 u106 106),Z2027,Z2027⟩,⟨(R u127 Z2840 127),Z5995,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z3842,Z6721,(R (R u76 Z614 76) u80 80)⟩,⟨Z1398,(R Z5104 u90 90),Z7383,Z1398⟩,⟨Z2158,(R Z5497 u87 87),Z2158,Z2158⟩,⟨Z3071,Z6127,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z762 15),Z4240,(R Z6876 u118 118),(R u15 Z762 15)⟩,⟨Z1530,(R (R Z5228 u90 90) u106 106),(R Z7650 u118 118),Z1530⟩,⟨Z2361,Z5607,Z2361,Z2361⟩,⟨(R u63 Z3240 63),Z6252,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩⟩,⟨⟨⟨Z151,Z3503,Z6490,Z151⟩,⟨(R Z1075 u87 87),Z4452,Z7127,(R Z1075 u87 87)⟩,⟨Z1836,(R Z5334 u90 90),Z7803,Z1836⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z5839 u106 106),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩⟩,⟨⟨(R u1 Z426 1),Z3691,Z6616,(R u1 Z426 1)⟩,⟨(R Z1283 u90 90),Z4694,Z7247,(R Z1283 u90 90)⟩,⟨(R u72 Z2065 72),(R (R Z5419 u87 87) u90 90),(R u72 Z2065 72),(R u72 Z2065 72)⟩,⟨(R u49 Z2932 49),Z6028,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z658 79),Z3876,Z6754,(R u79 Z658 79)⟩,⟨(R u76 Z1437 76),(R Z5149 u100 100),Z7448,(R u76 Z1437 76)⟩,⟨Z2237,(R Z5521 u90 90),Z2237,Z2237⟩,⟨Z3113,Z6151,Z3113,Z3113⟩⟩,⟨⟨Z885,(R Z4276 u100 100),Z6936,Z885⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5250,(R Z7680 u118 118),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5698,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3261 127),(R Z6286 u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 Z3298 127),Z6336,(R u65 Z25 65)⟩,⟨Z939,(R Z4326 u87 87),Z7004,Z939⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5276 u100 100),(R Z7721 u118 118),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2505 u80 80),Z5742,(R Z2505 u80 80),(R Z2505 u80 80)⟩⟩,⟨⟨(R u1 Z213 1),Z3574,Z6536,(R u1 Z213 1)⟩,⟨Z1095,Z4522,(R Z7165 u118 118),Z1095⟩,⟨(R u102 Z1954 102),Z5361,(R Z7851 u118 118),(R u102 Z1954 102)⟩,⟨(R u116 (R Z2699 u100 100) 116),Z5895,(R u116 (R Z2699 u100 100) 116),(R u116 (R Z2699 u100 100) 116)⟩⟩,⟨⟨(R Z485 u12 12),Z3733,(R Z6667 u118 118),(R Z485 u12 12)⟩,⟨Z1305,(R Z5066 u106 106),Z7283,Z1305⟩,⟨Z2121,(R Z5453 u87 87),Z2121,Z2121⟩,⟨Z2987,Z6068,Z2987,Z2987⟩⟩,⟨⟨Z715,Z4146,Z6822,Z715⟩,⟨Z1496,Z5196,Z7587,Z1496⟩,⟨(R u76 Z2287 76),(R (R Z5550 u90 90) u100 100),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3177,Z6194,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3359,Z6424,(R u1 Z43 1)⟩,⟨(R u24 Z981 24),(R Z4364 u87 87),Z7046,(R u24 Z981 24)⟩,⟨Z1765,Z5300,Z7748,Z1765⟩,⟨(R u113 Z2533 113),(R (R Z5771 u100 100) u106 106),(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u72 Z276 72),Z3616,(R Z6563 u118 118),(R u72 Z276 72)⟩,⟨Z1142,(R Z4568 u100 100),Z7194,Z1142⟩,⟨Z1983,(R Z5379 u100 100),Z1983,Z1983⟩,⟨(R Z2776 u38 38),Z5966,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u76 Z593 76),Z3767,(R Z6696 u118 118),(R u76 Z593 76)⟩,⟨Z1363,Z5085,Z7346,Z1363⟩,⟨Z2145,(R (R Z5472 u87 87) u100 100),Z2145,Z2145⟩,⟨(R u63 Z3036 63),Z6102,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4200 u90 90),(R Z6846 u118 118),(R u15 Z741 15)⟩,⟨Z1513,(R Z5214 u87 87),Z7623,Z1513⟩,⟨Z2343,(R Z5582 u90 90),Z2343,Z2343⟩,⟨(R Z3224 u118 118),(R Z6226 u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3460,Z6458,(R u1 Z92 1)⟩,⟨Z1032,(R Z4413 u90 90),Z7102,Z1032⟩,⟨(R Z1814 u100 100),(R Z5321 u87 87),Z7777,(R Z1814 u100 100)⟩,⟨(R u116 (R u113 Z2570 113) 116),Z5823,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩⟩,⟨⟨(R u72 Z380 72),Z3656,Z6588,(R u72 Z380 72)⟩,⟨Z1242,(R Z4656 u106 106),Z7229,Z1242⟩,⟨Z2035,Z5404,Z2035,Z2035⟩,⟨Z2859,Z6007,Z2859,Z2859⟩⟩,⟨⟨(R u15 Z619 15),Z3854,Z6730,(R u15 Z619 15)⟩,⟨Z1405,(R Z5114 u90 90),(R Z7397 u118 118),Z1405⟩,⟨Z2191,(R Z5503 u87 87),Z2191,Z2191⟩,⟨(R Z3093 u52 52),Z6132,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4252,(R Z6899 u118 118),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1540,(R Z5233 u90 90),Z7655,Z1540⟩,⟨(R u102 Z2376 102),Z5628,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3249 127),Z6258,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3521,Z6495,(R Z164 u8 8)⟩,⟨(R u24 Z1079 24),Z4468,Z7133,(R u24 Z1079 24)⟩,⟨Z1871,(R Z5338 u90 90),Z7811,Z1871⟩,⟨(R u113 Z2633 113),(R Z5846 u106 106),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3697,Z6628,(R u65 Z441 65)⟩,⟨Z1289,Z4708,Z7252,Z1289⟩,⟨(R u102 (R u72 Z2072 72) 102),(R (R (R Z5424 u87 87) u90 90) u106 106),(R u102 (R u72 Z2072 72) 102),(R u102 (R u72 Z2072 72) 102)⟩,⟨(R u113 Z2947 113),Z6036,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z671,Z3881,Z6763,Z671⟩,⟨(R Z1442 u90 90),(R Z5154 u100 100),Z7460,(R Z1442 u90 90)⟩,⟨Z2242,(R (R Z5532 u90 90) u100 100),Z2242,Z2242⟩,⟨Z3120,Z6156,Z3120,Z3120⟩⟩,⟨⟨Z889,Z4296,Z6962,Z889⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5256,Z7690,(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5713 u100 100),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3266 63),Z6292,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u63 Z3271 63),Z6306,(R u1 Z6 1)⟩,⟨(R Z914 u90 90),Z4306,(R Z6980 u118 118),(R Z914 u90 90)⟩,⟨(R u24 Z1623 24),Z5263,Z7699,(R u24 Z1623 24)⟩,⟨Z2475,Z5728,Z2475,Z2475⟩⟩,⟨⟨(R u72 Z173 72),Z3553,Z6510,(R u72 Z173 72)⟩,⟨Z1084,(R Z4488 u106 106),Z7144,Z1084⟩,⟨(R Z1894 u38 38),(R Z5345 u106 106),Z7823,(R Z1894 u38 38)⟩,⟨(R u116 Z2680 116),Z5855,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R u65 Z452 65),Z3706,Z6640,(R u65 Z452 65)⟩,⟨Z1294,Z4720,(R Z7263 u118 118),Z1294⟩,⟨Z2087,(R (R Z5429 u87 87) u90 90),Z2087,Z2087⟩,⟨(R u113 Z2958 113),Z6050,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z691,(R Z3915 u87 87),Z6778,Z691⟩,⟨Z1469,(R Z5173 u106 106),(R Z7481 u118 118),Z1469⟩,⟨Z2248,(R Z5538 u90 90),Z2248,Z2248⟩,⟨(R u63 Z3139 63),Z6168,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3318,Z6402,(R u65 Z31 65)⟩,⟨(R Z965 u87 87),(R (R Z4342 u87 87) u106 106),Z7026,(R Z965 u87 87)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5289,Z7729,(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2515 49),Z5747,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3585,Z6544,(R u65 Z232 65)⟩,⟨Z1119,Z4536,Z7176,Z1119⟩,⟨(R u102 Z1963 102),Z5367,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u49 Z2717 49),Z5931,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u15 Z531 15),Z3746,Z6672,(R u15 Z531 15)⟩,⟨Z1310,Z5072,(R Z7292 u118 118),Z1310⟩,⟨(R Z2133 u106 106),(R Z5459 u87 87),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3002,Z6080,Z3002,Z3002⟩⟩,⟨⟨(R Z720 u80 80),Z4168,Z6828,(R Z720 u80 80)⟩,⟨Z1502,Z5202,Z7592,Z1502⟩,⟨Z2316,(R (R Z5566 u90 90) u106 106),Z2316,Z2316⟩,⟨Z3196,Z6200,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3378,Z6434,(R u65 Z64 65)⟩,⟨(R u116 Z1000 116),(R Z4378 u90 90),Z7055,(R u116 Z1000 116)⟩,⟨Z1774,Z5307,(R Z7757 u118 118),Z1774⟩,⟨(R u113 Z2538 113),(R Z5777 u100 100),(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u72 Z287 72),Z3633,Z6570,(R u72 Z287 72)⟩,⟨(R u24 Z1187 24),(R Z4584 u100 100),Z7201,(R u24 Z1187 24)⟩,⟨Z2009,Z5393,Z2009,Z2009⟩,⟨(R u63 Z2814 63),Z5984,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u76 Z601 76),Z3813,(R Z6710 u118 118),(R u76 Z601 76)⟩,⟨Z1389,(R Z5090 u87 87),Z7361,Z1389⟩,⟨Z2150,(R (R Z5488 u87 87) u106 106),Z2150,Z2150⟩,⟨(R u127 Z3051 127),Z6110,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4212,Z6855,(R u79 Z751 79)⟩,⟨Z1518,(R Z5220 u87 87),(R Z7641 u118 118),Z1518⟩,⟨Z2349,Z5587,Z2349,Z2349⟩,⟨(R Z3229 u118 118),Z6232,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3491,Z6470,(R u65 Z126 65)⟩,⟨Z1048,(R Z4420 u90 90),Z7111,Z1048⟩,⟨Z1822,(R Z5326 u87 87),Z7787,Z1822⟩,⟨Z2594,Z5828,Z2594,Z2594⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z3670,Z6599,(R (R u72 Z401 72) u80 80)⟩,⟨Z1259,(R Z4672 u106 106),Z7238,Z1259⟩,⟨(R (R Z2052 u8 8) u38 38),Z5412,(R (R Z2052 u8 8) u38 38),(R (R Z2052 u8 8) u38 38)⟩,⟨(R u116 Z2902 116),Z6014,(R u116 Z2902 116),(R u116 Z2902 116)⟩⟩,⟨⟨(R u15 Z634 15),Z3863,Z6743,(R u15 Z634 15)⟩,⟨Z1416,Z5137,Z7424,Z1416⟩,⟨Z2217,(R Z5509 u90 90),Z2217,Z2217⟩,⟨(R u116 Z3099 116),Z6140,(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4262,Z6910,(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1548 u90 90),Z5239,Z7666,(R Z1548 u90 90)⟩,⟨Z2384,(R Z5656 u106 106),Z2384,Z2384⟩,⟨(R u127 Z3254 127),Z6268,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3291 127),Z6316,(R u1 Z18 1)⟩,⟨Z925,(R (R Z4314 u87 87) u90 90),Z6985,Z925⟩,⟨(R (R Z1653 u80 80) u88 88),Z5267,Z7705,(R (R Z1653 u80 80) u88 88)⟩,⟨Z2479,(R Z5733 u106 106),Z2479,Z2479⟩⟩,⟨⟨(R u76 Z181 76),Z3561,Z6518,(R u76 Z181 76)⟩,⟨(R u24 Z1088 24),Z4502,Z7152,(R u24 Z1088 24)⟩,⟨(R u102 Z1900 102),Z5351,(R Z7835 u118 118),(R u102 Z1900 102)⟩,⟨(R u116 Z2688 116),Z5859,(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨Z476,Z3715,Z6654,Z476⟩,⟨Z1298,Z5057,Z7271,Z1298⟩,⟨Z2095,(R Z5435 u87 87),Z2095,Z2095⟩,⟨Z2977,Z6058,Z2977,Z2977⟩⟩,⟨⟨Z695,Z4128,Z6808,Z695⟩,⟨Z1479,Z5183,Z7567,Z1479⟩,⟨Z2256,(R (R Z5543 u90 90) u100 100),Z2256,Z2256⟩,⟨(R u127 Z3153 127),Z6176,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3325,Z6408,(R u1 Z36 1)⟩,⟨Z970,(R Z4350 u87 87),(R Z7036 u118 118),Z970⟩,⟨Z1728,(R Z5293 u106 106),Z7736,Z1728⟩,⟨(R u113 Z2526 113),Z5751,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨Z247,Z3593,Z6550,Z247⟩,⟨(R (R Z1126 u88 88) u118 118),Z4544,Z7183,(R (R Z1126 u88 88) u118 118)⟩,⟨(R u102 Z1972 102),Z5371,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u113 Z2743 113),Z5955,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3759,(R Z6682 u118 118),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1343,Z5076,Z7321,Z1343⟩,⟨Z2138,(R Z5463 u87 87),Z2138,Z2138⟩,⟨(R (R Z3015 u90 90) u106 106),Z6086,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z728 15),Z4180,Z6834,(R u15 Z728 15)⟩,⟨Z1506,Z5206,Z7600,Z1506⟩,⟨Z2326,(R (R Z5571 u90 90) u106 106),Z2326,Z2326⟩,⟨Z3201,Z6211,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3420,Z6446,(R u65 Z68 65)⟩,⟨(R u116 Z1011 116),(R Z4392 u90 90),(R Z7080 u118 118),(R u116 Z1011 116)⟩,⟨Z1787,(R (R Z5313 u87 87) u90 90),Z7762,Z1787⟩,⟨(R u49 Z2546 49),(R Z5785 u100 100),(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u102 Z293 102),Z3641,Z6576,(R u102 Z293 102)⟩,⟨(R u24 Z1195 24),Z4632,Z7218,(R u24 Z1195 24)⟩,⟨Z2022,(R Z5397 u106 106),Z2022,Z2022⟩,⟨(R u63 Z2826 63),Z5991,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u76 Z611 76),Z3823,Z6718,(R u76 Z611 76)⟩,⟨Z1394,(R Z5100 u87 87),Z7378,Z1394⟩,⟨Z2154,(R (R Z5492 u87 87) u106 106),Z2154,Z2154⟩,⟨(R u127 Z3062 127),Z6122,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4228 u106 106),Z6869,(R u79 Z755 79)⟩,⟨Z1525,(R Z5224 u90 90),Z7646,Z1525⟩,⟨Z2355,Z5603,Z2355,Z2355⟩,⟨(R u63 Z3237 63),Z6246,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3498,Z6480,(R u65 Z130 65)⟩,⟨(R Z1071 u87 87),Z4440,Z7121,(R Z1071 u87 87)⟩,⟨Z1829,(R (R Z5330 u90 90) u100 100),(R Z7796 u118 118),Z1829⟩,⟨(R u49 Z2609 49),Z5834,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨Z406,Z3686,Z6610,Z406⟩,⟨Z1277,Z4684,Z7243,Z1277⟩,⟨(R u102 Z2059 102),Z5416,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u49 Z2921 49),(R Z6024 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z648 79),Z3873,Z6751,(R u79 Z648 79)⟩,⟨(R u76 Z1428 76),Z5145,Z7437,(R u76 Z1428 76)⟩,⟨Z2229,(R Z5518 u90 90),Z2229,Z2229⟩,⟨Z3109,Z6147,Z3109,Z3109⟩⟩,⟨⟨Z878,Z4270,Z6923,Z878⟩,⟨(R Z1552 u90 90),Z5245,Z7673,(R Z1552 u90 90)⟩,⟨(R u102 Z2394 102),(R Z5689 u106 106),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3258 127),Z6276,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3295 127),Z6328,(R u65 Z22 65)⟩,⟨Z936,(R Z4320 u87 87),Z6996,Z936⟩,⟨Z1659,(R Z5273 u100 100),Z7713,Z1659⟩,⟨(R Z2502 u80 80),(R Z5737 u106 106),(R Z2502 u80 80),(R Z2502 u80 80)⟩⟩,⟨⟨(R u1 Z201 1),Z3569,Z6532,(R u1 Z201 1)⟩,⟨(R u24 Z1092 24),(R Z4514 u100 100),(R Z7161 u118 118),(R u24 Z1092 24)⟩,⟨Z1923,(R Z5356 u106 106),(R Z7844 u118 118),Z1923⟩,⟨(R u116 (R Z2696 u100 100) 116),Z5870,(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩⟩,⟨⟨(R Z482 u12 12),Z3721,Z6659,(R Z482 u12 12)⟩,⟨Z1302,Z5061,Z7278,Z1302⟩,⟨Z2107,(R (R Z5444 u87 87) u100 100),Z2107,Z2107⟩,⟨Z2984,Z6064,Z2984,Z2984⟩⟩,⟨⟨Z704,Z4140,Z6817,Z704⟩,⟨Z1483,(R Z5193 u87 87),Z7577,Z1483⟩,⟨Z2274,(R (R Z5547 u90 90) u100 100),Z2274,Z2274⟩,⟨(R u127 Z3164 127),Z6188,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3352,Z6416,(R u1 Z40 1)⟩,⟨(R u24 Z975 24),(R Z4358 u87 87),Z7042,(R u24 Z975 24)⟩,⟨Z1736,(R Z5297 u106 106),Z7743,Z1736⟩,⟨(R u113 Z2530 113),(R (R Z5768 u100 100) u106 106),(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3613,Z6555,(R Z272 u38 38)⟩,⟨(R u24 Z1133 24),Z4552,Z7191,(R u24 Z1133 24)⟩,⟨(R (R u102 Z1976 102) u118 118),(R Z5376 u100 100),(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,⟨Z2768,Z5962,Z2768,Z2768⟩⟩,⟨⟨(R u79 Z555 79),Z3763,Z6686,(R u79 Z555 79)⟩,⟨Z1356,(R Z5081 u106 106),Z7336,Z1356⟩,⟨Z2142,(R (R Z5469 u87 87) u100 100),Z2142,Z2142⟩,⟨(R u63 Z3024 63),Z6098,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4190,Z6841,(R u15 Z734 15)⟩,⟨Z1510,(R Z5210 u87 87),Z7613,Z1510⟩,⟨Z2338,(R Z5576 u90 90),Z2338,Z2338⟩,⟨Z3215,Z6216,Z3215,Z3215⟩⟩⟩,⟨⟨⟨Z87,Z3454,Z6454,Z87⟩,⟨Z1023,(R Z4406 u90 90),Z7097,Z1023⟩,⟨Z1809,(R (R Z5317 u87 87) u100 100),Z7771,Z1809⟩,⟨(R u49 Z2550 49),(R Z5818 u106 106),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),Z3649,Z6583,(R u79 (R u72 Z331 72) 79)⟩,⟨Z1235,Z4644,Z7226,Z1235⟩,⟨Z2028,(R Z5401 u106 106),Z2028,Z2028⟩,⟨(R u127 Z2846 127),Z5996,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z3847,Z6725,(R (R u76 Z616 76) u80 80)⟩,⟨Z1399,(R (R Z5105 u90 90) u100 100),Z7387,Z1399⟩,⟨Z2159,(R Z5498 u87 87),Z2159,Z2159⟩,⟨Z3075,Z6128,Z3075,Z3075⟩⟩,⟨⟨(R u15 Z768 15),Z4242,Z6877,(R u15 Z768 15)⟩,⟨Z1534,(R Z5229 u90 90),Z7651,Z1534⟩,⟨Z2364,(R Z5611 u100 100),Z2364,Z2364⟩,⟨(R u63 Z3242 63),Z6254,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨Z157,Z3505,Z6491,Z157⟩,⟨Z1076,Z4456,Z7128,Z1076⟩,⟨(R Z1842 u52 52),(R Z5335 u90 90),Z7804,(R Z1842 u52 52)⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z5841 u106 106),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩⟩,⟨⟨(R u65 Z434 65),Z3692,(R Z6624 u118 118),(R u65 Z434 65)⟩,⟨(R Z1285 u90 90),Z4696,Z7248,(R Z1285 u90 90)⟩,⟨(R u72 Z2066 72),(R (R Z5420 u87 87) u90 90),(R u72 Z2066 72),(R u72 Z2066 72)⟩,⟨(R u113 Z2940 113),Z6030,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z659 79),Z3878,Z6755,(R u79 Z659 79)⟩,⟨Z1438,(R (R Z5150 u100 100) u106 106),(R Z7451 u118 118),Z1438⟩,⟨Z2238,(R (R Z5525 u90 90) u106 106),Z2238,Z2238⟩,⟨(R u116 Z3114 116),Z6152,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨Z886,(R Z4286 u106 106),Z6939,Z886⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5252,Z7681,(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5709 u100 100),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3263 127),(R Z6288 u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u127 Z3299 127),(R Z6342 u118 118),(R u65 Z27 65)⟩,⟨Z940,(R Z4328 u87 87),(R Z7007 u118 118),Z940⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5285 u106 106),Z7722,(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2509 49),Z5743,(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3575,Z6538,(R u65 Z221 65)⟩,⟨Z1096,Z4524,Z7166,Z1096⟩,⟨(R u102 Z1955 102),Z5362,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2700,Z5903,Z2700,Z2700⟩⟩,⟨⟨(R u76 Z486 76),Z3735,(R Z6668 u118 118),(R u76 Z486 76)⟩,⟨Z1306,Z5067,(R Z7285 u118 118),Z1306⟩,⟨Z2122,(R (R Z5454 u87 87) u100 100),Z2122,Z2122⟩,⟨Z2989,Z6070,Z2989,Z2989⟩⟩,⟨⟨Z716,Z4148,Z6823,Z716⟩,⟨Z1497,Z5197,Z7588,Z1497⟩,⟨(R (R Z2289 u100 100) u106 106),(R Z5560 u90 90),(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨Z3182,Z6195,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3372,Z6426,(R u1 Z44 1)⟩,⟨(R u24 Z982 24),(R Z4366 u87 87),Z7047,(R u24 Z982 24)⟩,⟨Z1770,Z5301,Z7749,Z1770⟩,⟨(R u113 Z2534 113),(R (R Z5772 u100 100) u106 106),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u102 (R u72 Z277 72) 102),Z3618,(R Z6564 u118 118),(R u102 (R u72 Z277 72) 102)⟩,⟨Z1155,(R Z4572 u100 100),Z7195,Z1155⟩,⟨Z1989,(R Z5380 u100 100),Z1989,Z1989⟩,⟨(R Z2777 u38 38),Z5968,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u76 Z594 76),Z3773,Z6697,(R u76 Z594 76)⟩,⟨Z1364,Z5086,(R Z7351 u118 118),Z1364⟩,⟨Z2146,(R Z5484 u87 87),Z2146,Z2146⟩,⟨(R u63 Z3037 63),Z6103,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4201,Z6847,(R u79 Z747 79)⟩,⟨Z1514,(R (R Z5215 u87 87) u106 106),Z7626,Z1514⟩,⟨Z2344,(R Z5583 u90 90),Z2344,Z2344⟩,⟨(R Z3225 u118 118),(R Z6227 u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3465,Z6460,(R u1 Z102 1)⟩,⟨Z1037,(R Z4414 u90 90),(R Z7105 u118 118),Z1037⟩,⟨(R Z1815 u100 100),(R Z5322 u87 87),Z7781,(R Z1815 u100 100)⟩,⟨(R u116 (R u113 Z2571 113) 116),Z5824,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩⟩,⟨⟨(R u72 Z383 72),Z3661,(R Z6594 u118 118),(R u72 Z383 72)⟩,⟨Z1247,(R Z4658 u106 106),Z7231,Z1247⟩,⟨Z2036,Z5405,Z2036,Z2036⟩,⟨(R u24 Z2874 24),Z6008,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u15 Z620 15),Z3858,Z6731,(R u15 Z620 15)⟩,⟨Z1407,Z5126,Z7411,Z1407⟩,⟨Z2197,(R Z5504 u87 87),Z2197,Z2197⟩,⟨Z3094,Z6134,Z3094,Z3094⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4254 u87 87),Z6902,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1541,(R Z5234 u90 90),Z7656,Z1541⟩,⟨Z2377,(R Z5634 u106 106),Z2377,Z2377⟩,⟨(R u127 Z3250 127),Z6260,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3524,Z6496,(R Z165 u12 12)⟩,⟨(R u24 Z1080 24),Z4470,(R Z7135 u118 118),(R u24 Z1080 24)⟩,⟨Z1885,(R Z5339 u90 90),Z7814,Z1885⟩,⟨(R u113 Z2634 113),(R Z5848 u106 106),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3699,Z6632,(R u65 Z446 65)⟩,⟨Z1290,Z4710,(R Z7255 u118 118),Z1290⟩,⟨(R u72 Z2076 72),(R (R Z5425 u87 87) u90 90),(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨(R u113 Z2952 113),Z6038,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z683,Z3882,Z6767,Z683⟩,⟨Z1447,(R Z5156 u100 100),(R Z7472 u118 118),Z1447⟩,⟨Z2243,(R Z5534 u90 90),Z2243,Z2243⟩,⟨Z3124,(R Z6162 u118 118),Z3124,Z3124⟩⟩,⟨⟨Z903,Z4298,Z6971,Z903⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5258 u100 100),Z7692,(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5714 u100 100),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3267 63),Z6298,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37094 ok37094)
