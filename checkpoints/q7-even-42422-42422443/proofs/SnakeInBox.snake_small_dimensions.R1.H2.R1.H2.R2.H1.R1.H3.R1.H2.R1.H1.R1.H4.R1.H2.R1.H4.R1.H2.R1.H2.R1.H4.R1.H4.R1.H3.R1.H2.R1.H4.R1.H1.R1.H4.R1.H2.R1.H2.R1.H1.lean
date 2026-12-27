import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s32070 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178857) (lf 1098976173398622258) (lf 57349)) (node (lf 10847144912192639614982) (lf 9298023787849274884120) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8634058124478159274122) (lf 122604942589964) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16443662515) (lf 801717705391882252) (lf 16443662515) (lf 16443662515))) (node (node (lf 11476885643) (lf 1080953530968047640) (lf 891820484265033796) (lf 11476885643)) (node (lf 1482805) (lf 9298275991627431346204) (lf 1482805) (lf 1482805)) (node (lf 14161584277) (lf 12818251814) (lf 14161584277) (lf 14161584277)) (node (lf 8255332443) (lf 7231889370199221420052) (lf 8255332443) (lf 8255332443))) (node (node (lf 10268876933) (lf 1135043456478969976) (lf 10268876933) (lf 10268876933)) (node (lf 103916399648923) (lf 837768491838160948) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725718491165) (lf 108864469516344) (lf 68725718491165) (lf 68725718491165)) (node (lf 1056893) (lf 990885382684229668) (lf 1056893) (lf 1056893))) (node (node (lf 121506840682637) (lf 117653516156944) (lf 121506840682637) (lf 121506840682637)) (node (lf 17248559293) (lf 927851479636213832) (lf 17248559293) (lf 17248559293)) (node (lf 13282196226605860044900) (lf 120959097602136) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3408175) (lf 108856349229094) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1335431) (lf 3228021) (lf 107758045659192) (lf 1335431)) (node (lf 33538124898341) (lf 9150566928849641881624) (lf 33538124898341) (lf 33538124898341)) (node (lf 7315496973) (lf 882810540257738772) (lf 7315496973) (lf 7315496973)) (node (lf 13724936103172250566708) (lf 8117414146134136815628) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 10470137994) (lf 102265520603180) (lf 1098987168514900038) (lf 10470137994)) (node (lf 64325255864341) (lf 100060658843692) (lf 64325255864341) (lf 64325255864341)) (node (lf 12618104419557713690646) (lf 14966128678) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 68727329366077) (lf 882786895388934164) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14429642899) (lf 900805692213133328) (lf 14429642899) (lf 14429642899)) (node (lf 33539064504365) (lf 9298140896832749518900) (lf 33539064504365) (lf 33539064504365)) (node (lf 876645) (lf 1004410481660166204) (lf 876645) (lf 876645)) (node (lf 3195139) (lf 111055640920100) (lf 3195139) (lf 3195139))) (node (node (lf 1319063) (lf 702645107706527768) (lf 1319063) (lf 1319063)) (node (lf 15369576645) (lf 1080977167783411788) (lf 15369576645) (lf 15369576645)) (node (lf 16846250155) (lf 666609713080860684) (lf 16846250155) (lf 16846250155)) (node (lf 3506491) (lf 6936777505910978658346) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10000375941) (lf 3383707) (lf 120952453791800) (lf 10000375941)) (node (lf 61026049810471) (lf 7084360458003596869660) (lf 61026049810471) (lf 61026049810471)) (node (lf 647245) (lf 12818104356) (lf 647245) (lf 647245)) (node (lf 8121147479) (lf 909804097522712588) (lf 8121147479) (lf 8121147479))) (node (node (lf 1224996691971784716) (lf 1135006070465912884) (lf 1099008059235991640) (lf 1224996691971784716)) (node (lf 31339772796951) (lf 1135017065582231596) (lf 31339772796951) (lf 31339772796951)) (node (lf 5973286937) (lf 1004418177033715754) (lf 5973286937) (lf 5973286937)) (node (lf 139104664527069) (lf 9002857866071852417044) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 3959660571) (lf 1080959575597105168) (lf 3959660571) (lf 3959660571)) (node (lf 95509714816837451367415836) (lf 1116992771199696950) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1892515) (lf 107764958036036) (lf 1892515) (lf 1892515)) (node (lf 3457297) (lf 107759119400996) (lf 3457297) (lf 3457297))) (node (node (lf 2214830097) (lf 1134990677302935576) (lf 2214830097) (lf 2214830097)) (node (lf 118211393151111) (lf 9150566962934502342742) (lf 118211393151111) (lf 118211393151111)) (node (lf 1135039063399416036) (lf 846753699786424332) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3342661) (lf 846770195413827626) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1646727) (lf 113260637044752) (lf 891816086218522684) (lf 1646727)) (node (lf 32439284424723) (lf 900805692481929244) (lf 32439284424723) (lf 32439284424723)) (node (lf 50033618214931) (lf 115461539381284) (lf 50033618214931) (lf 50033618214931)) (node (lf 66528305946681) (lf 882786895388770324) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1220629) (lf 1116998271643877440) (lf 1220629) (lf 1220629)) (node (lf 66524279136281) (lf 7084369475098456277038) (lf 66524279136281) (lf 66524279136281)) (node (lf 121510733373595) (lf 945860937054306354) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105583) (lf 1062930883168501780) (lf 2105583) (lf 2105583))) (node (node (lf 51129237020685) (lf 1080966172666970128) (lf 51129237020685) (lf 51129237020685)) (node (lf 1135012671898681500) (lf 9298276008120105762874) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 16443613413) (lf 1004418179181199434) (lf 16443613413) (lf 16443613413)) (node (lf 3195173) (lf 1098999263142838308) (lf 3195173) (lf 3195173))) (node (node (lf 352291) (lf 7379517368183718068248) (lf 352291) (lf 352291)) (node (lf 57730333745221) (lf 1004400582834143244) (lf 57730333745221) (lf 57730333745221)) (node (lf 8855513644349823500462) (lf 1062926485121449996) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3342675) (lf 990889780730855474) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 548869) (lf 3309929) (lf 9003074055346641010738) (lf 548869)) (node (lf 58827831894059) (lf 927825091357147160) (lf 58827831894059) (lf 58827831894059)) (node (lf 5167996941) (lf 1099000914021089292) (lf 5167996941) (lf 5167996941)) (node (lf 16846315699) (lf 882782497342423052) (lf 16846315699) (lf 16846315699))) (node (node (lf 1155085) (lf 810737553593761820) (lf 909834883848290372) (lf 1155085)) (node (lf 64325255864371) (lf 864786790262095916) (lf 64325255864371) (lf 64325255864371)) (node (lf 16443482261) (lf 107764957872166) (lf 16443482261) (lf 16443482261)) (node (lf 16980599019) (lf 801722101290909716) (lf 16980599019) (lf 16980599019))) (node (node (lf 12147925125) (lf 864774695634010128) (lf 12147925125) (lf 12147925125)) (node (lf 138001394393243) (lf 864790089602433076) (lf 138001394393243) (lf 138001394393243)) (node (lf 139103053766813) (lf 115461539381304) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658034753) (lf 97860293378084) (lf 8658034753) (lf 8658034753))) (node (node (lf 121508719730829) (lf 138546787221520) (lf 121508719730829) (lf 121508719730829)) (node (lf 614467) (lf 1117002666804346952) (lf 614467) (lf 614467)) (node (lf 13282196226605860028488) (lf 129755190755416) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3162419) (lf 6979780646) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1335443) (lf 3252619) (lf 108857557303352) (lf 1335443)) (node (lf 59927477723179) (lf 810733698323677212) (lf 59927477723179) (lf 59927477723179)) (node (lf 59929625468941) (lf 1004413777510744084) (lf 59929625468941) (lf 59929625468941)) (node (lf 139104664576181) (lf 7305793435686459179020) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3154255887) (lf 117658683621420) (lf 945866979402203210) (lf 3154255887)) (node (lf 64324987297813) (lf 900822184887795756) (lf 64324987297813) (lf 64324987297813)) (node (lf 1108007568553951430) (lf 134155384815654) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 114852675792889672121417788) (lf 990873288056438804) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 7896026202252887867526) (lf 1134992876326060048) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 68723570860077) (lf 9150422830154240180278) (lf 68723570860077) (lf 68723570860077)) (node (lf 942187) (lf 105015977639996) (lf 942187) (lf 942187)) (node (lf 3293443) (lf 129749620293668) (lf 3293443) (lf 3293443))) (node (node (lf 1269911) (lf 702645109854011416) (lf 1269911) (lf 1269911)) (node (lf 47833655336967) (lf 1117010363385823308) (lf 47833655336967) (lf 47833655336967)) (node (lf 68727060930637) (lf 666609714423037964) (lf 68727060930637) (lf 68727060930637)) (node (lf 3375425) (lf 846770192461004842) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2617368583) (lf 10939293712) (lf 120953259130936) (lf 2617368583)) (node (lf 16040452267) (lf 7084369465202851627036) (lf 16040452267) (lf 16040452267)) (node (lf 7583948817) (lf 105015306240036) (lf 7583948817) (lf 7583948817)) (node (lf 16712130791) (lf 76972793987084) (lf 16712130791) (lf 16712130791))) (node (node (lf 3422740499) (lf 1080963977066709046) (lf 3422740499) (lf 3422740499)) (node (lf 65424633159703) (lf 131948912148524) (lf 65424633159703) (lf 65424633159703)) (node (lf 1794139) (lf 1004423674591936554) (lf 1794139) (lf 1794139)) (node (lf 9445872513900345131228) (lf 882786897804951572) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10537361547) (lf 98961147199504) (lf 10537361547) (lf 10537361547)) (node (lf 103916399665309) (lf 9150566945342316298294) (lf 103916399665309) (lf 103916399665309)) (node (lf 8929278100447367282850) (lf 107764958167108) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293461) (lf 108858631045156) (lf 3293461) (lf 3293461))) (node (node (lf 4362346521) (lf 6715425574329711493144) (lf 4362346521) (lf 4362346521)) (node (lf 8486430125394151096454) (lf 14965792804) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 138554371817700) (lf 76971719819276) (lf 138554371817700) (lf 138554371817700)) (node (lf 3293511) (lf 8117477213021594533930) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1646745) (lf 131952334995472) (lf 909830485801779260) (lf 1646745)) (node (lf 92487031301390908245950482) (lf 9298059818845317169180) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12470512453668770955282) (lf 120959097602084) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 113643749955258445950943288) (lf 81370840072212) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10182836929063844724740) (lf 963880277192015907) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 66524816023577) (lf 900815588086579246) (lf 66524816023577) (lf 66524816023577)) (node (lf 9224371956933029675162) (lf 990896933328093234) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056431) (lf 97859890626596) (lf 2056431) (lf 2056431))) (node (node (lf 85837127663781805736280084) (lf 927847081589604368) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516151) (lf 927847081589702720) (lf 516151) (lf 516151)) (node (lf 1892455) (lf 111063493050442) (lf 1892455) (lf 1892455)) (node (lf 3326245) (lf 801734195516096550) (lf 3326245) (lf 3326245))) (node (node (lf 29140078338053) (lf 8855256894083166552088) (lf 29140078338053) (lf 29140078338053)) (node (lf 50033081294923) (lf 882810539720867852) (lf 50033081294923) (lf 50033081294923)) (node (lf 17248952557) (lf 6936741460621285212172) (lf 17248952557) (lf 17248952557)) (node (lf 3244381) (lf 7231970451485188653106) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 286731) (lf 3244397) (lf 945859281344233528) (lf 286731)) (node (lf 129205167055019) (lf 1116976278525280280) (lf 129205167055019) (lf 129205167055019)) (node (lf 59929625469003) (lf 122605478920212) (lf 59929625469003) (lf 59929625469003)) (node (lf 68727329415221) (lf 76971719983116) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 42334217707533) (lf 89620667269148) (lf 1062957271447437380) (lf 42334217707533)) (node (lf 29140480991253) (lf 900818886352863276) (lf 29140480991253) (lf 29140480991253)) (node (lf 134155184259220) (lf 122609103093798) (lf 134155184259220) (lf 134155184259220)) (node (lf 16846315707) (lf 7453286327881157722132) (lf 16846315707) (lf 16846315707))) (node (node (lf 5838675991) (lf 963853888912556048) (lf 5838675991) (lf 5838675991)) (node (lf 9224227824150620029082) (lf 9298023803242437673012) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827031) (lf 122610311200824) (lf 1827031) (lf 1827031)) (node (lf 17249050873) (lf 97862440861732) (lf 17249050873) (lf 17249050873))) (node (node (lf 8117414157133615939724) (lf 1080981565829988368) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1663171) (lf 8855365006862502707272) (lf 1663171) (lf 1663171)) (node (lf 7181262891) (lf 122610311299164) (lf 7181262891) (lf 7181262891)) (node (lf 3309875) (lf 990895278289027110) (lf 3309875) (lf 3309875)))) (node (node (node (lf 2483134469) (lf 3539321) (lf 1098987168514752568) (lf 2483134469)) (node (lf 59926403915789) (lf 900805692213264412) (lf 59926403915789) (lf 59926403915789)) (node (lf 61028197556295) (lf 990896931314827284) (lf 61028197556295) (lf 61028197556295)) (node (lf 16712114405) (lf 882782499758440460) (lf 16712114405) (lf 16712114405))) (node (node (lf 5301723143) (lf 136352529055788) (lf 1098989367538155594) (lf 5301723143)) (node (lf 134702859460757) (lf 105558217064492) (lf 134702859460757) (lf 134702859460757)) (node (lf 9076798001593970114710) (lf 122606955462698) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139105067245757) (lf 7231970434992514236436) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 48930482233365) (lf 109955994976272) (lf 48930482233365) (lf 48930482233365)) (node (lf 68723839311925) (lf 8043645207327418089526) (lf 68723839311925) (lf 68723839311925)) (node (lf 1892581) (lf 122608163815484) (lf 1892581) (lf 1892581)) (node (lf 3178765) (lf 990895278289027108) (lf 3178765) (lf 3178765))) (node (node (lf 1237135) (lf 810731499300421656) (lf 1237135) (lf 1237135)) (node (lf 98531217785703672605851654) (lf 1135026961187029068) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 110016824881924623630630988) (lf 8117234002149041668108) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3506497) (lf 990885382684344362) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4765048839) (lf 10939105296) (lf 1099008059235991608) (lf 4765048839)) (node (lf 1974447) (lf 7084387479601361141788) (lf 1974447) (lf 1974447)) (node (lf 7583932433) (lf 105015977410596) (lf 7583932433) (lf 7583932433)) (node (lf 16577880247) (lf 8707854071681992327180) (lf 16577880247) (lf 16577880247))) (node (node (lf 12013707411) (lf 900822190994817082) (lf 12013707411) (lf 12013707411)) (node (lf 135252682399922) (lf 1117010363385823276) (lf 135252682399922) (lf 135252682399922)) (node (lf 67626072694859) (lf 1099000916034355242) (lf 67626072694859) (lf 67626072694859)) (node (lf 9335178535360133824700) (lf 909808495569223700) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14698111123) (lf 864791188308672528) (lf 14698111123) (lf 14698111123)) (node (lf 139101174472885) (lf 864793388137316410) (lf 139101174472885) (lf 139101174472885)) (node (lf 7047258181) (lf 1098986074036666436) (lf 7047258181) (lf 7047258181)) (node (lf 3375389) (lf 1062960569982205988) (lf 3375389) (lf 3375389))) (node (node (lf 532513) (lf 7600869289869380583448) (lf 532513) (lf 532513)) (node (lf 4899528773) (lf 860268902083624972) (lf 4899528773) (lf 4899528773)) (node (lf 16175194347) (lf 1098955282677268492) (lf 16175194347) (lf 16175194347)) (node (lf 3244363) (lf 8707854088174666743850) (lf 3244363) (lf 3244363)))) (node (node (node (lf 5033271307) (lf 734172511369134104) (lf 1062952873400926268) (lf 5033271307)) (node (lf 133602945179827) (lf 1080949679992700956) (lf 133602945179827) (lf 133602945179827)) (node (lf 16309248211) (lf 129755190755364) (lf 16309248211) (lf 16309248211)) (node (lf 140754200477940) (lf 81367618863124) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 99516071190675) (lf 131952334995532) (lf 99516071190675) (lf 99516071190675)) (node (lf 1531963) (lf 6863008549512073887796) (lf 1531963) (lf 1531963)) (node (lf 6241869901) (lf 1062954527366152242) (lf 6241869901) (lf 6241869901)) (node (lf 2023647) (lf 6979633188) (lf 2023647) (lf 2023647))) (node (node (lf 86322065875085) (lf 1135012667535654928) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564855) (lf 1116998268757835840) (lf 1564855) (lf 1564855)) (node (lf 7449927719) (lf 115461539430482) (lf 7449927719) (lf 7449927719)) (node (lf 3326247) (lf 97860293378086) (lf 3326247) (lf 3326247))) (node (node (lf 10773348927598900822020) (lf 9297996766251510611992) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 129207314800843) (lf 909832137485139980) (lf 129207314800843) (lf 129207314800843)) (node (lf 7852679251) (lf 765688908372852748) (lf 7852679251) (lf 7852679251)) (node (lf 3408225) (lf 9002857882564526833714) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 1062952873400696888) (lf 1204357)) (node (lf 1053944579064422562) (lf 9298086838244058185752) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 7315497029) (lf 1004400583371014164) (lf 7315497029) (lf 7315497029)) (node (lf 112434676557187077582389300) (lf 1098955282677432332) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 81000834017453136196747268) (lf 98966985670700) (lf 1098986069003403332) (lf 81000834017453136196747268)) (node (lf 33538930286613) (lf 1135006070465789996) (lf 33538930286613) (lf 33538930286613)) (node (lf 1761367) (lf 14965997606) (lf 1761367) (lf 1761367)) (node (lf 9298289549712696230074) (lf 801722104512135188) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10268893319) (lf 85764859985936) (lf 10268893319) (lf 10268893319)) (node (lf 35738222026805) (lf 981883680853688372) (lf 35738222026805) (lf 35738222026805)) (node (lf 6241853473) (lf 129757338239032) (lf 6241853473) (lf 6241853473)) (node (lf 17249018049) (lf 1098976173398310948) (lf 17249018049) (lf 17249018049))) (node (node (lf 221199) (lf 1135026961187029008) (lf 221199) (lf 221199)) (node (lf 11953832472922519257092) (lf 9150566955237920948296) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15906726059) (lf 129757338239080) (lf 15906726059) (lf 15906726059)) (node (lf 3277113) (lf 129749620686886) (lf 3277113) (lf 3277113)))) (node (node (node (lf 4630814725) (lf 3391869) (lf 1062960569982206008) (lf 4630814725)) (node (lf 11068532865973856059404) (lf 6715398554930970476572) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1071978770998051014) (lf 1062954525352886292) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16980549813) (lf 891789699013197836) (lf 16980549813) (lf 16980549813))) (node (node (lf 11745222791) (lf 98966985867316) (lf 1098993765584797778) (lf 11745222791)) (node (lf 1098981675319574676) (lf 927851479636181036) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 66526426882121) (lf 1004410480452206634) (lf 66526426882121) (lf 66526426882121)) (node (lf 141304224719069) (lf 846758099712180244) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10268893333) (lf 136347495268368) (lf 10268893333) (lf 10268893333)) (node (lf 33538661785629) (lf 900819986133090358) (lf 33538661785629) (lf 33538661785629)) (node (lf 1876131) (lf 909834889686761540) (lf 1876131) (lf 1876131)) (node (lf 3326221) (lf 891820483057057828) (lf 3326221) (lf 3326221))) (node (node (lf 1826959) (lf 900803493190008856) (lf 1826959) (lf 1826959)) (node (lf 113812943986823) (lf 8855401038958056620110) (lf 113812943986823) (lf 113812943986823)) (node (lf 110016824868412175078228012) (lf 76968364376076) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3195205) (lf 7231970447087142141994) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13355835527) (lf 102265520603152) (lf 8117450201319434911804) (lf 13355835527)) (node (lf 1466419) (lf 7379562406379015110684) (lf 1466419) (lf 1466419)) (node (lf 925713) (lf 108864469516324) (lf 925713) (lf 925713)) (node (lf 9150697582724241866934) (lf 765693303332306964) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12013756563) (lf 1116994973108994106) (lf 12013756563) (lf 12013756563)) (node (lf 31339772813337) (lf 1135043453861691436) (lf 31339772813337) (lf 31339772813337)) (node (lf 121510733439179) (lf 1004406082942500914) (lf 121510733439179) (lf 121510733439179)) (node (lf 1007727) (lf 81370840498196) (lf 1007727) (lf 1007727))) (node (node (lf 1286173) (lf 1080963973643681808) (lf 1286173) (lf 1286173)) (node (lf 1135012671898730676) (lf 1135009369000869946) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 7315693605) (lf 122608834773062) (lf 7315693605) (lf 7315693605)) (node (lf 3408159) (lf 6980042788) (lf 3408159) (lf 3408159))) (node (node (lf 105563922071704) (lf 9150395792063801491480) (lf 105563922071704) (lf 105563922071704)) (node (lf 7047028807) (lf 105012756004876) (lf 7047028807) (lf 7047028807)) (node (lf 16040943791) (lf 846753699786440716) (lf 16040943791) (lf 16040943791)) (node (lf 3162451) (lf 846774590507515954) (lf 3162451) (lf 3162451)))) (node (node (node (lf 11476770955) (lf 864780748853870616) (lf 9003002003250161090620) (lf 11476770955)) (node (lf 8929061901273753084066) (lf 8043744272225569259548) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 14832787653) (lf 105014769303590) (lf 14832787653) (lf 14832787653)) (node (lf 17181909236) (lf 1098959680723795988) (lf 17181909236) (lf 17181909236))) (node (node (lf 86321931657349) (lf 1117012567442522202) (lf 86321931657349) (lf 86321931657349)) (node (lf 94902964506261946789871642) (lf 8855256909476329340980) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 68725718605853) (lf 105015977410616) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445859000902036996286) (lf 846770192460890148) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 88521223348365) (lf 1080973869248479248) (lf 88521223348365) (lf 88521223348365)) (node (lf 96718788228421268288241696) (lf 9298122889031309770816) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16577781959) (lf 122609640210514) (lf 16577781959) (lf 16577781959)) (node (lf 3375405) (lf 1062947375842476070) (lf 3375405) (lf 3375405))) (node (node (lf 56628003266567) (lf 7896071238244798824472) (lf 56628003266567) (lf 56628003266567)) (node (lf 1053962173398212802) (lf 122604942458892) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7718199347) (lf 9002776796880513089548) (lf 7718199347) (lf 7718199347)) (node (lf 3162467) (lf 9002902918560800620594) (lf 3162467) (lf 3162467)))))) (node (node (node (node (node (lf 90117) (lf 3211625) (lf 9003001997752602951730) (lf 90117)) (node (lf 1400875) (lf 900803493458673688) (lf 1400875) (lf 1400875)) (node (lf 5167996997) (lf 1062954524816015372) (lf 5167996997) (lf 5167996997)) (node (lf 16577880275) (lf 801717706465624076) (lf 16577880275) (lf 16577880275))) (node (node (lf 13624369291) (lf 1116982327987077144) (lf 891820485338775620) (lf 13624369291)) (node (lf 33538930286643) (lf 810743593928343596) (lf 33538930286643) (lf 33538930286643)) (node (lf 16443400341) (lf 14965735462) (lf 16443400341) (lf 16443400341)) (node (lf 8255332411) (lf 765693307493105684) (lf 8255332411) (lf 8255332411))) (node (node (lf 12147957909) (lf 83565836697616) (lf 12147957909) (lf 12147957909)) (node (lf 138001394393267) (lf 7896044232040197341236) (lf 138001394393267) (lf 138001394393267)) (node (lf 12839492372788972978204) (lf 122608834625592) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 8658067521) (lf 93465468026916) (lf 8658067521) (lf 8658067521))) (node (node (lf 103914386137229) (lf 119852807847952) (lf 103914386137229) (lf 103914386137229)) (node (lf 1153027620231151776) (lf 963880277192048712) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 13282160193960349040712) (lf 122610311200856) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3440943) (lf 115454224302118) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1204363) (lf 3277173) (lf 990899676335603768) (lf 1204363)) (node (lf 24741897609229) (lf 9298140881439586730008) (lf 24741897609229) (lf 24741897609229)) (node (lf 59929625468997) (lf 1004410478975811604) (lf 59929625468997) (lf 59929625468997)) (node (lf 139104933028083) (lf 846753702739410956) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 85771370446980) (lf 102259078152236) (lf 1062958370959196230) (lf 85771370446980)) (node (lf 33538661720085) (lf 1116992771199516716) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804116164807) (lf 129755190755366) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329235005) (lf 891794094777892884) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12282159239) (lf 85767007469584) (lf 12282159239) (lf 12282159239)) (node (lf 33539064504349) (lf 9298239976024551850036) (lf 33539064504349) (lf 33539064504349)) (node (lf 942181) (lf 1004411581171810364) (lf 942181) (lf 942181)) (node (lf 3219847) (lf 5906038820) (lf 3219847) (lf 3219847))) (node (node (lf 1319055) (lf 6641530511643681980440) (lf 1319055) (lf 1319055)) (node (lf 13490495621) (lf 1117005965339246668) (lf 13490495621) (lf 13490495621)) (node (lf 15772246187) (lf 666609713215078412) (lf 15772246187) (lf 15772246187)) (node (lf 3522875) (lf 8117369126630537445418) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221601413) (lf 3408255) (lf 6980042808) (lf 13221601413)) (node (lf 11142328850567594852366) (lf 810733699934355484) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 647241) (lf 14965588004) (lf 647241) (lf 647241)) (node (lf 8121147447) (lf 8707773006888699510796) (lf 8121147447) (lf 8121147447))) (node (node (lf 1204243) (lf 837769597188259894) (lf 1099008059235991656) (lf 1204243)) (node (lf 31339772698647) (lf 113254932774956) (lf 31339772698647) (lf 31339772698647)) (node (lf 8120901657) (lf 105014769680426) (lf 8120901657) (lf 8120901657)) (node (lf 139104664527037) (lf 7453367392674450538516) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 6107144219) (lf 819754091852234768) (lf 6107144219) (lf 6107144219)) (node (lf 106115557187765) (lf 1135007169977614390) (lf 106115557187765) (lf 106115557187765)) (node (lf 1990891) (lf 122608700555332) (lf 1990891) (lf 1990891)) (node (lf 3490065) (lf 1062957271447273508) (lf 3490065) (lf 3490065))) (node (node (lf 4362346525) (lf 7084333434206809341976) (lf 4362346525) (lf 4362346525)) (node (lf 127007486173319) (lf 9150666042126304673878) (lf 127007486173319) (lf 127007486173319)) (node (lf 1135039063399416036) (lf 882782497342259212) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3162439) (lf 8707709972986590625834) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1253509) (lf 113262784528400) (lf 8117459208518689669180) (lf 1253509)) (node (lf 63225878470707) (lf 7896107269240841109532) (lf 63225878470707) (lf 63225878470707)) (node (lf 12470512453668972421186) (lf 122609640030244) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 70926621024345) (lf 909808493555646484) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 29139004497941) (lf 1135012670153392192) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737953542169) (lf 8043600166933097791534) (lf 35737953542169) (lf 35737953542169)) (node (lf 138003407855819) (lf 1004418177570586674) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105567) (lf 1098959680724336660) (lf 2105567) (lf 2105567))) (node (node (lf 51131384569877) (lf 1135009369000722448) (lf 51131384569877) (lf 51131384569877)) (node (lf 1564735) (lf 900825483691229248) (lf 1564735) (lf 1564735)) (node (lf 15906676933) (lf 111063492919370) (lf 15906676933) (lf 15906676933)) (node (lf 3227941) (lf 129749620686884) (lf 3227941) (lf 3227941))) (node (node (lf 417827) (lf 819738700165857304) (lf 417827) (lf 417827)) (node (lf 7047159881) (lf 105012756152332) (lf 7047159881) (lf 7047159881)) (node (lf 1974385) (lf 1098955282677284876) (lf 1974385) (lf 1974385)) (node (lf 3490135) (lf 97863514652722) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 155655) (lf 3342697) (lf 882808885621522488) (lf 155655)) (node (lf 90068884478223274941366282) (lf 963853888912982040) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 51132458688581) (lf 105013292859412) (lf 51132458688581) (lf 51132458688581)) (node (lf 16309182643) (lf 891789696731381772) (lf 16309182643) (lf 16309182643))) (node (node (lf 24740152582149) (lf 819744752848519196) (lf 8707773037675025088580) (lf 24740152582149)) (node (lf 33538661834789) (lf 819754091852234796) (lf 33538661834789) (lf 33538661834789)) (node (lf 16443285653) (lf 122608700391462) (lf 16443285653) (lf 16443285653)) (node (lf 16980599003) (lf 6936777493816350752788) (lf 16980599003) (lf 16980599003))) (node (node (lf 6641530511650192507012) (lf 900803493189845008) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 102816351084699) (lf 7600923348458071916596) (lf 102816351084699) (lf 102816351084699)) (node (lf 16980353181) (lf 122609640030264) (lf 16980353181) (lf 16980353181)) (node (lf 1056881) (lf 846774590507466788) (lf 1056881) (lf 1056881))) (node (node (lf 6936696433977169445004) (lf 963883575726948368) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 680003) (lf 1135017065582264392) (lf 680003) (lf 680003)) (node (lf 1925227) (lf 129757338239064) (lf 1925227) (lf 1925227)) (node (lf 3195187) (lf 129749620293670) (lf 3195187) (lf 3195187)))) (node (node (node (lf 7158066364012550996100) (lf 3424633) (lf 990900775847247928) (lf 7158066364012550996100)) (node (lf 59926403964941) (lf 819740897712635932) (lf 59926403964941) (lf 59926403964941)) (node (lf 1695823) (lf 1004418175557320724) (lf 1695823) (lf 1695823)) (node (lf 16443662517) (lf 7453367388276404027404) (lf 16443662517) (lf 16443662517))) (node (node (lf 3154239499) (lf 119857706909740) (lf 990902974870650954) (lf 3154239499)) (node (lf 103915996995733) (lf 102259682132012) (lf 103915996995733) (lf 103915996995733)) (node (lf 999917328870719638) (lf 860285396771553322) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 114852675792886373586534460) (lf 81370840236052) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1253401) (lf 98959536521232) (lf 1253401) (lf 1253401)) (node (lf 68723570860061) (lf 7379562420672666271798) (lf 68723570860061) (lf 68723570860061)) (node (lf 942147) (lf 122608163684412) (lf 942147) (lf 942147)) (node (lf 3318163) (lf 134148203675684) (lf 3318163) (lf 3318163))) (node (node (lf 1269903) (lf 8043483061248158040088) (lf 1269903) (lf 1269903)) (node (lf 56630687948871) (lf 1135024762163740748) (lf 56630687948871) (lf 56630687948871)) (node (lf 68727060930605) (lf 6936642381429482881036) (lf 68727060930605) (lf 68727060930605)) (node (lf 3408193) (lf 882798990016839722) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4764852231) (lf 10939293740) (lf 1062970465587003448) (lf 4764852231)) (node (lf 131403384971407) (lf 819740899189112860) (lf 131403384971407) (lf 131403384971407)) (node (lf 630857) (lf 122607492284452) (lf 630857) (lf 630857)) (node (lf 16712130775) (lf 1062926485121859596) (lf 16712130775) (lf 16712130775))) (node (node (lf 5570453523) (lf 1116992774085738550) (lf 5570453523) (lf 5570453523)) (node (lf 93696104730989123407855638) (lf 136347495530540) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398278219) (lf 105014769811498) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445872513900345131196) (lf 8707745989688981749780) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12550643867) (lf 927840484519739408) (lf 12550643867) (lf 12550643867)) (node (lf 139100906021045) (lf 9150666024534118629430) (lf 139100906021045) (lf 139100906021045)) (node (lf 1876069) (lf 122608700686404) (lf 1876069) (lf 1876069)) (node (lf 3326229) (lf 1062958370958917668) (lf 3326229) (lf 3326229))) (node (node (lf 270361) (lf 7084360455804573614104) (lf 270361) (lf 270361)) (node (lf 8486466154191170060422) (lf 14965792806) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 138554573168868) (lf 990868890009763852) (lf 138554573168868) (lf 138554573168868)) (node (lf 3342663) (lf 8707773023381373927466) (lf 3342663) (lf 3342663)))) (node (node (node (lf 109961364422788) (lf 131954482479120) (lf 8117513251714218213436) (lf 109961364422788)) (node (lf 92487031319405306755432466) (lf 927827290380402716) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 14698602707) (lf 122610311200804) (lf 14698602707) (lf 14698602707)) (node (lf 113643749955258445950812216) (lf 1062930883167944724) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10182836931262867980292) (lf 1080973874818842696) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11511056563710617616408) (lf 927837185985052718) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 9224371956933029609626) (lf 1004423675128807474) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056415) (lf 3758407716) (lf 2056415) (lf 2056415))) (node (node (lf 85837127663781805736280076) (lf 981890277923356688) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516143) (lf 963875879145537600) (lf 516143) (lf 516143)) (node (lf 7449944167) (lf 122609103339594) (lf 7449944167) (lf 7449944167)) (node (lf 3162407) (lf 93462246801446) (lf 3162407) (lf 3162407))) (node (node (lf 10773132750418740527108) (lf 9150404799263056248856) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 58829979639883) (lf 1004410478438940684) (lf 58829979639883) (lf 58829979639883)) (node (lf 140753663541484) (lf 7231889365801174908940) (lf 140753663541484) (lf 140753663541484)) (node (lf 3277149) (lf 846774592386596914) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260781) (lf 103359999082552) (lf 77978150488493595035746308)) (node (lf 129204361715851) (lf 1134990677303197720) (lf 129204361715851) (lf 129204361715851)) (node (lf 51132458688525) (lf 860280997248581652) (lf 51132458688525) (lf 51132458688525)) (node (lf 68727597867061) (lf 990868890009927692) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 24740957888517) (lf 1080953531236483100) (lf 1098986069003272260) (lf 24740957888517)) (node (lf 64324987412517) (lf 98961147199532) (lf 64324987412517) (lf 64324987412517)) (node (lf 134154513055892) (lf 115461539381286) (lf 134154513055892) (lf 134154513055892)) (node (lf 16846250203) (lf 7748434233061047418900) (lf 16846250203) (lf 16846250203))) (node (node (lf 5838659591) (lf 1080947480969019408) (lf 5838659591) (lf 5838659591)) (node (lf 9224227824150619963546) (lf 900818886621462580) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827023) (lf 12818645048) (lf 1827023) (lf 1827023)) (node (lf 17249050865) (lf 990889780730806308) (lf 17249050865) (lf 17249050865))) (node (node (lf 8117414155484147122316) (lf 1117010363385823248) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1728707) (lf 9150512912042392404040) (lf 1728707) (lf 1728707)) (node (lf 16040960235) (lf 1062972122370768988) (lf 16040960235) (lf 16040960235)) (node (lf 3326259) (lf 1062952873400696870) (lf 3326259) (lf 3326259)))) (node (node (node (lf 4630618117) (lf 3187075) (lf 111056580591672) (lf 4630618117)) (node (lf 59927477723149) (lf 85767007600668) (lf 59927477723149) (lf 59927477723149)) (node (lf 43435743043599) (lf 1004423673115541524) (lf 43435743043599) (lf 43435743043599)) (node (lf 16712114357) (lf 8707745985290935238668) (lf 16712114357) (lf 16712114357))) (node (node (lf 5301985295) (lf 138549404860460) (lf 990902975675990090) (lf 5301985295)) (node (lf 103366241173652) (lf 1116998268757737516) (lf 103366241173652) (lf 103366241173652)) (node (lf 5973401673) (lf 860290894329774122) (lf 5973401673) (lf 5973401673)) (node (lf 139105067180253) (lf 7305757411287486660628) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 48932092846101) (lf 5100634128) (lf 48932092846101) (lf 48932092846101)) (node (lf 35738221912093) (lf 8855301946572114755638) (lf 35738221912093) (lf 35738221912093)) (node (lf 1925349) (lf 1062954528037240892) (lf 1925349) (lf 1925349)) (node (lf 3244301) (lf 103361072824356) (lf 3244301) (lf 3244301))) (node (node (lf 1564823) (lf 819738698689380376) (lf 1564823) (lf 1564823)) (node (lf 98531217821732469624815622) (lf 1117024657037197388) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 110016824881924623630630956) (lf 666609717644263436) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3522881) (lf 93465468141610) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1171591) (lf 95668450738192) (lf 7305793462074738245692) (lf 1171591)) (node (lf 16174817455) (lf 7379535384781250838556) (lf 16174817455) (lf 16174817455)) (node (lf 925769) (lf 122608163455012) (lf 925769) (lf 925769)) (node (lf 16577781975) (lf 1062926485121990668) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161191059) (lf 102265520750650) (lf 14161191059) (lf 14161191059)) (node (lf 1107989974220161174) (lf 1135024762163740716) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 50033349713947) (lf 105015306289202) (lf 50033349713947) (lf 50033349713947)) (node (lf 9445872510601273245884) (lf 9002920916466635718676) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 12550627467) (lf 900819985864507408) (lf 12550627467) (lf 12550627467)) (node (lf 139101174472861) (lf 9298023806540972556346) (lf 139101174472861) (lf 139101174472861)) (node (lf 7047258149) (lf 1099000917779185732) (lf 7047258149) (lf 7047258149)) (node (lf 3391773) (lf 115454627168292) (lf 3391773) (lf 3391773))) (node (node (lf 10805813401) (lf 7896017195049270280216) (lf 10805813401) (lf 10805813401)) (node (lf 48933166964805) (lf 1004384090159480844) (lf 48933166964805) (lf 48933166964805)) (node (lf 16175194343) (lf 765688905285812236) (lf 16175194343) (lf 16175194343)) (node (lf 3260747) (lf 9003001993354556440618) (lf 3260747) (lf 3260747)))) (node (node (node (lf 5033517067) (lf 89620398571544) (lf 1098981670956761148) (lf 5033517067)) (node (lf 133603213615283) (lf 1116978477548535836) (lf 133603213615283) (lf 133603213615283)) (node (lf 14698569875) (lf 129757338239012) (lf 14698569875) (lf 14698569875)) (node (lf 140754200477940) (lf 846758097832951828) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 10268876947) (lf 136350381572172) (lf 10268876947) (lf 10268876947)) (node (lf 33539064487979) (lf 7084369478396991160372) (lf 33539064487979) (lf 33539064487979)) (node (lf 8389369947) (lf 1062972119552196658) (lf 8389369947) (lf 8389369947)) (node (lf 2023615) (lf 129749620146212) (lf 2023615) (lf 2023615))) (node (node (lf 103914386186389) (lf 109956263641104) (lf 103914386186389) (lf 103914386186389)) (node (lf 1564847) (lf 1135012667535753280) (lf 1564847) (lf 1564847)) (node (lf 7986798631) (lf 122609640079442) (lf 7986798631) (lf 7986798631)) (node (lf 3162411) (lf 846774590507466790) (lf 3162411) (lf 3162411))) (node (node (lf 88255274414894044026257412) (lf 7379562404179991855128) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 120410416439435) (lf 1004413776973873164) (lf 120410416439435) (lf 120410416439435)) (node (lf 7852679219) (lf 8117333081340843999244) (lf 7852679219) (lf 7852679219)) (node (lf 3473761) (lf 882803390479368242) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 1098981670956531768) (lf 1335429)) (node (lf 1053937981793255562) (lf 8855401009271242670104) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 5167947789) (lf 122605479067668) (lf 5167947789) (lf 5167947789)) (node (lf 13724936103172250681396) (lf 7231970430594467725324) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 85771370446980) (lf 98960543219756) (lf 9003074065242245660740) (lf 85771370446980)) (node (lf 64325524332597) (lf 837769590141796396) (lf 64325524332597) (lf 64325524332597)) (node (lf 48934106587207) (lf 120959097602086) (lf 48934106587207) (lf 48934106587207)) (node (lf 2072701) (lf 8707664924895688933396) (lf 2072701) (lf 2072701))) (node (node (lf 12282175639) (lf 819740897712504848) (lf 12282175639) (lf 12282175639)) (node (lf 35738222026797) (lf 1080962874132234292) (lf 35738222026797) (lf 35738222026797)) (node (lf 1056861) (lf 134153237332024) (lf 1056861) (lf 1056861)) (node (lf 17248952513) (lf 103358120001572) (lf 17248952513) (lf 17248952513))) (node (node (lf 516111) (lf 1117024657037197328) (lf 516111) (lf 516111)) (node (lf 97926681079912863791333380) (lf 9150666034429723279432) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040943819) (lf 134153237332072) (lf 16040943819) (lf 16040943819)) (node (lf 3359035) (lf 134148204068902) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1155205) (lf 3416479) (lf 1098989367538040888) (lf 1155205)) (node (lf 11068532865973856010252) (lf 783712102170083356) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 999912930287337614) (lf 1062972117538930708) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16443547829) (lf 8707754992490189996044) (lf 16443547829) (lf 16443547829))) (node (node (lf 13892706439) (lf 98961147322420) (lf 9003074072938827055186) (lf 13892706439)) (node (lf 134153036538004) (lf 963880277192015916) (lf 134153036538004) (lf 134153036538004)) (node (lf 48934106505241) (lf 891817740988891178) (lf 48934106505241) (lf 48934106505241)) (node (lf 141304224719037) (lf 8117414150532183326740) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10805780629) (lf 138546786959376) (lf 10805780629) (lf 10805780629)) (node (lf 68723570810925) (lf 9150485880549023481910) (lf 68723570810925) (lf 68723570810925)) (node (lf 1925351) (lf 1004413780731969604) (lf 1925351) (lf 1925351)) (node (lf 3375377) (lf 909834881834975268) (lf 3375377) (lf 3375377))) (node (node (lf 8191210140627507527822) (lf 83567984345112) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 127008023060679) (lf 9150548944137946316878) (lf 127008023060679) (lf 127008023060679)) (node (lf 110016824881924623227781164) (lf 765688905285795852) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3227973) (lf 7453331375972059414570) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13355901063) (lf 105564055535632) (lf 882808888037507132) (lf 13355901063)) (node (lf 32439284441139) (lf 864776895462899740) (lf 32439284441139) (lf 32439284441139)) (node (lf 12396716463577138528272) (lf 122608834625572) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 2039929) (lf 801722100888141844) (lf 2039929) (lf 2039929))) (node (node (lf 14161240211) (lf 1135009371618508858) (lf 14161240211) (lf 14161240211)) (node (lf 66524279136309) (lf 8043591159733843034158) (lf 66524279136309) (lf 66524279136309)) (node (lf 138003542139091) (lf 882810542271004722) (lf 138003542139091) (lf 138003542139091)) (node (lf 14093889000144529899582) (lf 1062930883168370708) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 15944730714125) (lf 1116992771199516688) (lf 15944730714125) (lf 15944730714125)) (node (lf 9298023808194401697948) (lf 9150548933142830039098) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 7852564549) (lf 1004423676470984774) (lf 7852564549) (lf 7852564549)) (node (lf 3490079) (lf 129749620555812) (lf 3490079) (lf 3490079))) (node (node (lf 1335331) (lf 9297969744653746339864) (lf 1335331) (lf 1335331)) (node (lf 57730333745223) (lf 122604942049292) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911055) (lf 945832893064986636) (lf 16040911055) (lf 16040911055)) (node (lf 3227987) (lf 909824986230226994) (lf 3227987) (lf 3227987)))) (node (node (node (lf 13624254603) (lf 900809545872900120) (lf 1062952873401057340) (lf 13624254603)) (node (lf 8929043885775664726162) (lf 9150566931048665137180) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16443482323) (lf 122606955348006) (lf 16443482323) (lf 16443482323)) (node (lf 2056315) (lf 6567806583544469602324) (lf 2056315) (lf 2056315))) (node (node (lf 99516339658901) (lf 1135026963804553306) (lf 99516339658901) (lf 99516339658901)) (node (lf 94905178124558541550665754) (lf 9150404814656219037748) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389369933) (lf 122608163455032) (lf 8389369933) (lf 8389369933)) (node (lf 2105473) (lf 882798990016725028) (lf 2105473) (lf 2105473))) (node (node (lf 103914654638229) (lf 1117002666804314128) (lf 103914654638229) (lf 103914654638229)) (node (lf 11806492703664705601568) (lf 9150666030031676768320) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 135255904018630) (lf 1062972121699680338) (lf 135255904018630) (lf 135255904018630)) (node (lf 3391789) (lf 1098976173398310950) (lf 3391789) (lf 3391789))) (node (node (lf 56628540137479) (lf 8043645190834743672856) (lf 56628540137479) (lf 56628540137479)) (node (lf 981897982089117834) (lf 990896930777956364) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16577896691) (lf 801717703244398604) (lf 16577896691) (lf 16577896691)) (node (lf 3195235) (lf 9002920932959310135346) (lf 3195235) (lf 3195235)))))) (node (node (node (node (node (lf 155653) (lf 3228009) (lf 1062947375842918450) (lf 155653)) (node (lf 32438747504683) (lf 7896107267041817853976) (lf 32438747504683) (lf 32438747504683)) (node (lf 6241755211) (lf 1062972117002059788) (lf 6241755211) (lf 6241755211)) (node (lf 16577880243) (lf 9002812825677532119052) (lf 16577880243) (lf 16577880243))) (node (node (lf 13624500363) (lf 1134996726496591896) (lf 909834882774548548) (lf 13624500363)) (node (lf 31339638579237) (lf 819750793317302316) (lf 31339638579237) (lf 31339638579237)) (node (lf 16443482309) (lf 105015977410598) (lf 16443482309) (lf 16443482309)) (node (lf 8255135803) (lf 8707628896098669903892) (lf 8255135803) (lf 8255135803))) (node (node (lf 10537312389) (lf 810731499300257808) (lf 10537312389) (lf 10537312389)) (node (lf 103916399583387) (lf 9297996781644673400884) (lf 103916399583387) (lf 103916399583387)) (node (lf 16980353243) (lf 111063492804664) (lf 16980353243) (lf 16980353243)) (node (lf 8658034801) (lf 1062942977795899428) (lf 8658034801) (lf 8658034801))) (node (node (lf 121506572181645) (lf 131948912148496) (lf 121506572181645) (lf 121506572181645)) (node (lf 565315) (lf 981894675969966152) (lf 565315) (lf 565315)) (node (lf 13282196222757368004680) (lf 12818645080) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3457327) (lf 5906038822) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1335435) (lf 3309941) (lf 107759119401016) (lf 1335435)) (node (lf 59926403964965) (lf 9150666008041444212760) (lf 59926403964965) (lf 59926403964965)) (node (lf 51132458639373) (lf 1004411578487455764) (lf 51132458639373) (lf 51132458639373)) (node (lf 16712114419) (lf 8707709956493916209164) (lf 16712114419) (lf 16712114419))) (node (node (lf 10470137988) (lf 105564055535660) (lf 1098987168515031110) (lf 10470137988)) (node (lf 64325524299813) (lf 1135007169977434156) (lf 64325524299813) (lf 64325524299813)) (node (lf 118211661586583) (lf 129757338239014) (lf 118211661586583) (lf 118211661586583)) (node (lf 68726792364093) (lf 909808493555810324) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14429642887) (lf 1080949679992307728) (lf 14429642887) (lf 14429642887)) (node (lf 68723570860085) (lf 7084387493895012302902) (lf 68723570860085) (lf 68723570860085)) (node (lf 876647) (lf 1004413780195098684) (lf 876647) (lf 876647)) (node (lf 3252619) (lf 120952453529636) (lf 3252619) (lf 3252619))) (node (node (lf 1564833) (lf 6715317487938654404632) (lf 1564833) (lf 1564833)) (node (lf 1026930679425286276) (lf 1135020364117164108) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9224444023324234301610) (lf 6272559594774731063308) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3277117) (lf 8707664936990316838954) (lf 3277117) (lf 3277117)))) (node (node (node (lf 13221666949) (lf 3506559) (lf 129749620555832) (lf 13221666949)) (node (lf 11142328850567594819598) (lf 8043591149838238384156) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 925775) (lf 105014769303588) (lf 925775) (lf 925775)) (node (lf 7986667575) (lf 945832894541742092) (lf 7986667575) (lf 7986667575))) (node (node (lf 3422724115) (lf 864791194952532022) (lf 3422724115) (lf 3422724115)) (node (lf 30239992635415) (lf 117653516156972) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526426767385) (lf 122606955724842) (lf 66526426767385) (lf 66526426767385)) (node (lf 139104664395965) (lf 882786896731209748) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 6107389979) (lf 864790088797028368) (lf 6107389979) (lf 6107389979)) (node (lf 106115557187741) (lf 9150512902146787754038) (lf 106115557187741) (lf 106115557187741)) (node (lf 1925283) (lf 990899682979577924) (lf 1925283) (lf 1925283)) (node (lf 3178773) (lf 1098986069003108388) (lf 3178773) (lf 3178773))) (node (node (lf 270365) (lf 7895990173451506008088) (lf 270365) (lf 270365)) (node (lf 8486466157489772093634) (lf 9298276023513268551766) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 131957302051044) (lf 891789696731217932) (lf 131957302051044) (lf 131957302051044)) (node (lf 3211591) (lf 8707746001783609655338) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13490135173) (lf 117658683621392) (lf 891816087292264508) (lf 13490135173)) (node (lf 92484965266054652776169490) (lf 8043681221830785957916) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 12470404365078690807826) (lf 12818513956) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 70926621024313) (lf 81369766330388) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 83417800140907063963435012) (lf 109962102145096) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 66524816023605) (lf 9297978763947629002798) (lf 66524816023605) (lf 66524816023605)) (node (lf 9224371956933029675210) (lf 105015306551346) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105535) (lf 9003074038853966594068) (lf 2105535) (lf 2105535))) (node (node (lf 51131384569869) (lf 900825483422728208) (lf 51131384569869) (lf 51131384569869)) (node (lf 532543) (lf 9150485886046581620800) (lf 532543) (lf 532543)) (node (lf 16443547845) (lf 122609103208522) (lf 16443547845) (lf 16443547845)) (node (lf 3260709) (lf 134148204068900) (lf 3260709) (lf 3260709))) (node (node (lf 1400995) (lf 7600878297068635340824) (lf 1400995) (lf 1400995)) (node (lf 13490512069) (lf 122604942196748) (lf 13490512069) (lf 13490512069)) (node (lf 7584194665) (lf 6567806579146423091212) (lf 7584194665) (lf 7584194665)) (node (lf 3277145) (lf 1062947375842525234) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 548871) (lf 3178861) (lf 891816085010481208) (lf 548871)) (node (lf 90068884532266470469812234) (lf 981868287690899480) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 59928551710789) (lf 122605478903828) (lf 59928551710789) (lf 59928551710789)) (node (lf 9224480056519836713138) (lf 909804095509299212) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 24740957921293) (lf 837759151358033948) (lf 990899676335767620) (lf 24740957921293)) (node (lf 33538661834773) (lf 837768490630152236) (lf 33538661834773) (lf 33538661834773)) (node (lf 134155184259268) (lf 122608834625574) (lf 134155184259268) (lf 134155184259268)) (node (lf 16980598971) (lf 7231925398996240449556) (lf 16980598971) (lf 16980598971))) (node (node (lf 1237015) (lf 83567984181264) (lf 1237015) (lf 1237015)) (node (lf 7010609527555859234970) (lf 8855301945472603127860) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 138553297944732) (lf 12818513976) (lf 138553297944732) (lf 138553297944732)) (node (lf 8657969217) (lf 882803388063301668) (lf 8657969217) (lf 8657969217))) (node (node (lf 8117288054694580748428) (lf 1080977167783411728) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1614019) (lf 7896134315027861192776) (lf 1614019) (lf 1614019)) (node (lf 7315742795) (lf 134153237332056) (lf 7315742795) (lf 7315742795)) (node (lf 3227955) (lf 882808885621522470) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1089541) (lf 3449251) (lf 108858631045176) (lf 1089541)) (node (lf 33538124849165) (lf 837755296490553372) (lf 33538124849165) (lf 33538124849165)) (node (lf 5302214727) (lf 105013293285396) (lf 5302214727) (lf 5302214727)) (node (lf 16980582645) (lf 882782498684698636) (lf 16980582645) (lf 16980582645))) (node (node (lf 5301723147) (lf 131952334995500) (lf 111057654448202) (lf 5301723147)) (node (lf 134702859460787) (lf 1135009369000722476) (lf 134702859460787) (lf 134702859460787)) (node (lf 1108007568553951382) (lf 1004400584847409194) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139105067245805) (lf 1062930883168108564) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 48929945346069) (lf 100059182366736) (lf 48929945346069) (lf 48929945346069)) (node (lf 35738221977645) (lf 864791189114060854) (lf 35738221977645) (lf 35738221977645)) (node (lf 942115) (lf 1004423675799896124) (lf 942115) (lf 942115)) (node (lf 3326211) (lf 882808885621522468) (lf 3326211) (lf 3326211))) (node (node (lf 1564827) (lf 9150287705672744402968) (lf 1564827) (lf 1564827)) (node (lf 47834057990151) (lf 1080983764853276748) (lf 47834057990151) (lf 47834057990151)) (node (lf 62129722466349) (lf 7231790286609372577804) (lf 62129722466349) (lf 62129722466349)) (node (lf 3440961) (lf 909820588183715882) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2617434119) (lf 89620398407696) (lf 1098999263142838328) (lf 2617434119)) (node (lf 1071961176664260750) (lf 8855256896282189807644) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 925773) (lf 12818251812) (lf 925773) (lf 925773)) (node (lf 16712130743) (lf 1098955282677694476) (lf 16712130743) (lf 16712130743))) (node (node (lf 10134659219) (lf 1135007172595253302) (lf 10134659219) (lf 10134659219)) (node (lf 135801968418967) (lf 138546787221548) (lf 135801968418967) (lf 135801968418967)) (node (lf 67626206978123) (lf 122606955855914) (lf 67626206978123) (lf 67626206978123)) (node (lf 9445872513900345000124) (lf 9002893894868871446548) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14698127515) (lf 1080962874132037648) (lf 14698127515) (lf 14698127515)) (node (lf 139100906021021) (lf 9298239977124063477814) (lf 139100906021021) (lf 139100906021021)) (node (lf 7315726437) (lf 1062957277017636932) (lf 7315726437) (lf 7315726437)) (node (lf 3424537) (lf 990902974870536228) (lf 3424537) (lf 3424537))) (node (node (lf 4362346513) (lf 7379508360984463310872) (lf 4362346513) (lf 4362346513)) (node (lf 8486466157489704943750) (lf 122610311200831) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584210991) (lf 76972793561100) (lf 7584210991) (lf 7584210991)) (node (lf 3162443) (lf 990885382684606506) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1138699) (lf 136350381572112) (lf 990895278289256508) (lf 1138699)) (node (lf 102816619602099) (lf 963856087936237596) (lf 102816619602099) (lf 102816619602099)) (node (lf 16309215443) (lf 12818645028) (lf 16309215443) (lf 16309215443)) (node (lf 113643749955258445145505848) (lf 1098959680723779604) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10182836931263069331460) (lf 1117002669690388552) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 11511308769138242404404) (lf 1080959575597350958) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 9224371956382669815962) (lf 105015306682418) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056383) (lf 103358119854116) (lf 2056383) (lf 2056383))) (node (node (lf 85837127663780156267462668) (lf 1080969471201902608) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1581247) (lf 981890277923455040) (lf 1581247) (lf 1581247)) (node (lf 7047274567) (lf 1062972121162809418) (lf 7047274567) (lf 7047274567)) (node (lf 3211559) (lf 846770192460890150) (lf 3211559) (lf 3211559))) (node (node (lf 10773348927599370608674) (lf 9297978751853001097240) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 99740291179273090748661770) (lf 891817738975625228) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1990771) (lf 7305676342096147333132) (lf 1990771) (lf 1990771)) (node (lf 3318163) (lf 8117414167024857743410) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1106053) (lf 3309933) (lf 990895278289027128) (lf 1106053)) (node (lf 129205167022219) (lf 8855364980474223640600) (lf 129205167022219) (lf 129205167022219)) (node (lf 59928551710733) (lf 1004396185324437524) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727329300533) (lf 76972793724940) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 42334217805837) (lf 1116982328255512604) (lf 8707854102468317904964) (lf 42334217805837)) (node (lf 64324987412501) (lf 981883680853491756) (lf 64324987412501) (lf 64324987412501)) (node (lf 1098999269451923604) (lf 122609640030246) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16846250171) (lf 801722103438393364) (lf 16846250171) (lf 16846250171))) (node (node (lf 5838921751) (lf 1116976278524854288) (lf 5838921751) (lf 5838921751)) (node (lf 9224227823600260169882) (lf 8855337974269622157364) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 761945) (lf 14966128696) (lf 761945) (lf 761945)) (node (lf 17249050817) (lf 97863514603556) (lf 17249050817) (lf 17249050817))) (node (node (lf 8117414157133615890572) (lf 1080983764853276688) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1613893) (lf 8043744296414825070664) (lf 1613893) (lf 1613893)) (node (lf 16846266603) (lf 1099000919389798492) (lf 16846266603) (lf 16846266603)) (node (lf 3424567) (lf 107758045659174) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483200005) (lf 3219847) (lf 990902974870536248) (lf 2483200005)) (node (lf 11068316684945203691532) (lf 981870486713892892) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 131405532717255) (lf 105013293416468) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980549861) (lf 9002893890470824935436) (lf 16980549861) (lf 16980549861))) (node (node (lf 11745222795) (lf 95668450983982) (lf 1062960569982451786) (lf 11745222795)) (node (lf 134153036538034) (lf 1135012667535654956) (lf 134153036538034) (lf 134153036538034)) (node (lf 8120901719) (lf 1004406082405629994) (lf 8120901719) (lf 8120901719)) (node (lf 139105067180221) (lf 7453331363877431509012) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 84628054252200188107210772) (lf 113254932512784) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 68723839311917) (lf 9150449851752004452406) (lf 68723839311917) (lf 68723839311917)) (node (lf 1990885) (lf 1099000917242314812) (lf 1990885) (lf 1990885)) (node (lf 3260685) (lf 1062952873400696868) (lf 3260685) (lf 3260685))) (node (node (lf 1826967) (lf 837753097467297816) (lf 1826967) (lf 1826967)) (node (lf 118211393167559) (lf 1135039055815114828) (lf 118211393167559) (lf 118211393167559)) (node (lf 110016382146554406048989228) (lf 8707529812508821061644) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3547567) (lf 1062942977796014122) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1237127) (lf 98966985670672) (lf 7453367414664683094076) (lf 1237127)) (node (lf 1974465) (lf 837755297698627612) (lf 1974465) (lf 1974465)) (node (lf 598033) (lf 107764957872164) (lf 598033) (lf 598033)) (node (lf 16577781943) (lf 1098955282677825548) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013723795) (lf 963872585778118714) (lf 12013723795) (lf 12013723795)) (node (lf 135252682399894) (lf 1135026961187029036) (lf 135252682399894) (lf 135252682399894)) (node (lf 12765696388745191374874) (lf 122607492333618) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 1056891) (lf 9002956945263654748180) (lf 1056891) (lf 1056891))) (node (node (lf 14698111115) (lf 100060658843664) (lf 14698111115) (lf 14698111115)) (node (lf 139100905971869) (lf 900822185156345914) (lf 139100905971869) (lf 139100905971869)) (node (lf 7852630117) (lf 1004413780866187334) (lf 7852630117) (lf 7852630117)) (node (lf 3490077) (lf 115455700910116) (lf 3490077) (lf 3490077))) (node (node (lf 12953329821) (lf 8043591147639215128600) (lf 12953329821) (lf 12953329821)) (node (lf 57729259987013) (lf 105012755988492) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175194319) (lf 801717702841647116) (lf 16175194319) (lf 16175194319)) (node (lf 3342667) (lf 1062942977796407338) (lf 3342667) (lf 3342667)))) (node (node (node (lf 9597722763) (lf 819744752580083736) (lf 990895279094595644) (lf 9597722763)) (node (lf 102816619585683) (lf 1134992876326453276) (lf 102816619585683) (lf 102816619585683)) (node (lf 16309182611) (lf 134153237332004) (lf 16309182611) (lf 16309182611)) (node (lf 16712122612) (lf 882786895388786708) (lf 16712122612) (lf 16712122612))) (node (node (lf 10537312403) (lf 138549404860492) (lf 10537312403) (lf 10537312403)) (node (lf 32439015923739) (lf 7379517383576880857140) (lf 32439015923739) (lf 32439015923739)) (node (lf 6241869853) (lf 1098983324385181746) (lf 6241869853) (lf 6241869853)) (node (lf 1958111) (lf 801734195516096548) (lf 1958111) (lf 1958111))) (node (node (lf 103914386186381) (lf 927851479636181008) (lf 103914386186381) (lf 103914386186381)) (node (lf 1581121) (lf 9150512907644345892928) (lf 1581121) (lf 1581121)) (node (lf 6912794663) (lf 1004423677276291154) (lf 6912794663) (lf 6912794663)) (node (lf 3244331) (lf 882803388063301670) (lf 3244331) (lf 3244331))) (node (node (lf 30239724199943) (lf 864774696439644184) (lf 30239724199943) (lf 30239724199943)) (node (lf 129206509461643) (lf 945860934504169484) (lf 129206509461643) (lf 129206509461643)) (node (lf 7986896979) (lf 765688909446594572) (lf 7986896979) (lf 7986896979)) (node (lf 3490145) (lf 8707746006181656166450) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1138823) (lf 3178869) (lf 891820483057057848) (lf 1138823)) (node (lf 1053944578863022218) (lf 9150548914451132366872) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7315628109) (lf 860290892853379092) (lf 7315628109) (lf 7315628109)) (node (lf 13724918087124272316468) (lf 7453331359479384997900) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 85771370446980) (lf 100066497314860) (lf 108858631192646) (lf 85771370446980)) (node (lf 31339638464533) (lf 864791188308672556) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426915254343) (lf 122610311200806) (lf 65426915254343) (lf 65426915254343)) (node (lf 70926889558125) (lf 9002812830075578630164) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14429659287) (lf 837755296490422288) (lf 14429659287) (lf 14429659287)) (node (lf 35738222026781) (lf 1116991671688069172) (lf 35738222026781) (lf 35738222026781)) (node (lf 1585337443753328672) (lf 134155384815672) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 3162371) (lf 107756703383588) (lf 3162371) (lf 3162371))) (node (node (lf 10551816850932691550222) (lf 1135039055815114768) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 11953940559313576148996) (lf 963883575726948428) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040943787) (lf 134155384815720) (lf 16040943787) (lf 16040943787)) (node (lf 3391803) (lf 1099008059235991590) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1220741) (lf 3506557) (lf 115454627168312) (lf 1220741)) (node (lf 1433647) (lf 6715425576528734748700) (lf 1433647) (lf 1433647)) (node (lf 1071978770998050958) (lf 1098983322371915796) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 9298276040563618513076) (lf 909804096448970764) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 13892968591) (lf 1080962877555081268) (lf 1062970465587003480) (lf 13892968591)) (node (lf 1499191) (lf 1080973869248479276) (lf 1499191) (lf 1499191)) (node (lf 66526426882073) (lf 909832139498405930) (lf 66526426882073) (lf 66526426882073)) (node (lf 141304224653533) (lf 846758100785922068) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 87971199107220) (lf 95662612267024) (lf 87971199107220) (lf 87971199107220)) (node (lf 68723570810909) (lf 981884780365316150) (lf 68723570810909) (lf 68723570810909)) (node (lf 1990887) (lf 945863686705791044) (lf 1990887) (lf 1990887)) (node (lf 3408145) (lf 107758045659172) (lf 3408145) (lf 3408145))) (node (node (lf 1318945) (lf 963853888912719896) (lf 1318945) (lf 1318945)) (node (lf 118210990497927) (lf 9150566958536455831630) (lf 118210990497927) (lf 118210990497927)) (node (lf 139104396091627) (lf 801717702841630732) (lf 139104396091627) (lf 139104396091627)) (node (lf 3260741) (lf 846770194340085802) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1253511) (lf 109964249595920) (lf 8707746011679214305340) (lf 1253511)) (node (lf 32439150206995) (lf 9150449837458353291292) (lf 32439150206995) (lf 32439150206995)) (node (lf 1728595) (lf 111063492804644) (lf 1728595) (lf 1728595)) (node (lf 66528306077785) (lf 81367618846740) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14161436819) (lf 105564055633984) (lf 14161436819) (lf 14161436819)) (node (lf 35737953558553) (lf 9297969756748374245422) (lf 35737953558553) (lf 35737953558553)) (node (lf 121510733439131) (lf 1004410480989077554) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105595) (lf 1098959680724205588) (lf 2105595) (lf 2105595))) (node (node (lf 18143888187405) (lf 1135007169977434128) (lf 18143888187405) (lf 18143888187405)) (node (lf 1135012671898730652) (lf 9298122885732774887482) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7852564517) (lf 122608834904134) (lf 7852564517) (lf 7852564517)) (node (lf 3522847) (lf 134148203937828) (lf 3522847) (lf 3522847))) (node (node (lf 303139) (lf 6863008534118911098904) (lf 303139) (lf 303139)) (node (lf 5973286981) (lf 860280996711710732) (lf 5973286981) (lf 5973286981)) (node (lf 16040911023) (lf 76971719835660) (lf 16040911023) (lf 16040911023)) (node (lf 3277139) (lf 945853783786061874) (lf 3277139) (lf 3277139)))) (node (node (node (lf 11476787339) (lf 89620398833688) (lf 1098981670956892220) (lf 11476787339)) (node (lf 8929061900174174208146) (lf 9298140883638609985564) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 14832787605) (lf 105015306240038) (lf 14832787605) (lf 14832787605)) (node (lf 8389615707) (lf 765693304271880212) (lf 8389615707) (lf 8389615707))) (node (node (lf 10537345173) (lf 1117024659922944112) (lf 10537345173) (lf 10537345173)) (node (lf 94905178124558541550600218) (lf 9297978767246163886132) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6241755165) (lf 107764957872184) (lf 6241755165) (lf 6241755165)) (node (lf 8658067577) (lf 891806189405683748) (lf 8658067577) (lf 8658067577))) (node (node (lf 121506840682645) (lf 1135017065582231568) (lf 121506840682645) (lf 121506840682645)) (node (lf 11806492703664705568800) (lf 9298239982621621616704) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 66528037642313) (lf 1098993770618060882) (lf 66528037642313) (lf 66528037642313)) (node (lf 3457325) (lf 103358120001574) (lf 3457325) (lf 3457325))) (node (node (lf 10847144912193109418018) (lf 8855301930079440338968) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1053955576127045770) (lf 1004423672578670604) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16846332147) (lf 6936777489418304241676) (lf 16846332147) (lf 16846332147)) (node (lf 3260771) (lf 9002956961756329164850) (lf 3260771) (lf 3260771)))))) (node (node (node (node (node (lf 286725) (lf 3260777) (lf 1098976173398753330) (lf 286725)) (node (lf 58827026571307) (lf 9150485864056349065240) (lf 58827026571307) (lf 58827026571307)) (node (lf 7315497035) (lf 1098983321835044876) (lf 7315497035) (lf 7315497035)) (node (lf 16846315731) (lf 846753699786588172) (lf 16846315731) (lf 16846315731))) (node (node (lf 7453250302387237781643) (lf 89620667007004) (lf 8117477227315245695044) (lf 7453250302387237781643)) (node (lf 31339638579221) (lf 837765192095219756) (lf 31339638579221) (lf 31339638579221)) (node (lf 14832672917) (lf 122608163455014) (lf 14832672917) (lf 14832672917)) (node (lf 16980599027) (lf 9002776801278559600660) (lf 16980599027) (lf 16980599027))) (node (node (lf 12147990677) (lf 819738698689216528) (lf 12147990677) (lf 12147990677)) (node (lf 138001394393259) (lf 7379562419573154644020) (lf 138001394393259) (lf 138001394393259)) (node (lf 14832853149) (lf 122609103093816) (lf 14832853149) (lf 14832853149)) (node (lf 1056889) (lf 1098971775351734308) (lf 1056889) (lf 1056889))) (node (node (lf 121508719730837) (lf 136347495530512) (lf 121508719730837) (lf 121508719730837)) (node (lf 581699) (lf 1080973869248512072) (lf 581699) (lf 581699)) (node (lf 13282196226605860044872) (lf 14966128728) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3506479) (lf 120952453529638) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1597579) (lf 3342709) (lf 1062957271447273528) (lf 1597579)) (node (lf 33538124898317) (lf 9298275989428408090648) (lf 33538124898317) (lf 33538124898317)) (node (lf 59928551661581) (lf 909832138022010900) (lf 59928551661581) (lf 59928551661581)) (node (lf 16980549875) (lf 9002857861673805905932) (lf 16980549875) (lf 16980549875))) (node (node (lf 1140973575) (lf 10939367468) (lf 9003074066341757288518) (lf 1140973575)) (node (lf 64325524299797) (lf 864793387331960876) (lf 64325524299797) (lf 64325524299797)) (node (lf 135804116066455) (lf 134153237332006) (lf 135804116066455) (lf 135804116066455)) (node (lf 114852675792889672658288700) (lf 81369766494228) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14429905047) (lf 1116978477548142608) (lf 14429905047) (lf 14429905047)) (node (lf 33539064438813) (lf 7896044233139708969014) (lf 33539064438813) (lf 33539064438813)) (node (lf 942183) (lf 1004418178241675324) (lf 942183) (lf 942183)) (node (lf 3285391) (lf 6979780644) (lf 3285391) (lf 3285391))) (node (node (lf 1826977) (lf 7084252369413516525592) (lf 1826977) (lf 1826977)) (node (lf 1630279) (lf 981902372551442508) (lf 1630279) (lf 1630279)) (node (lf 1941613) (lf 6567707499954620760076) (lf 1941613) (lf 1941613)) (node (lf 3350935) (lf 9002812842170206535722) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 3539327) (lf 134148203937848) (lf 1105927)) (node (lf 11745452175) (lf 9297969746852769595420) (lf 11745452175) (lf 11745452175)) (node (lf 647185) (lf 122606955348004) (lf 647185) (lf 647185)) (node (lf 16712130803) (lf 990868890010189836) (lf 16712130803) (lf 16712130803))) (node (node (lf 5570207763) (lf 900819991971561526) (lf 5570207763) (lf 5570207763)) (node (lf 65424633258023) (lf 119852807847980) (lf 65424633258023) (lf 65424633258023)) (node (lf 12691900403601495359512) (lf 990896932791222314) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 139104127525053) (lf 8117450179329202356244) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10537361555) (lf 900818886352863248) (lf 10537361555) (lf 10537361555)) (node (lf 139101174472891) (lf 8855401025763917086774) (lf 139101174472891) (lf 139101174472891)) (node (lf 1990819) (lf 1004423676336767044) (lf 1990819) (lf 1990819)) (node (lf 3277077) (lf 108857557303332) (lf 3277077) (lf 3277077))) (node (node (lf 2214797329) (lf 9150368770466037219352) (lf 2214797329) (lf 2214797329)) (node (lf 7896134315035445444742) (lf 9298276037806919712880) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 138554573168874) (lf 909804095509135372) (lf 138554573168874) (lf 138554573168874)) (node (lf 3260743) (lf 8707755008982864412714) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1646725) (lf 119857706909712) (lf 8117477222917199183932) (lf 1646725)) (node (lf 92487031319406406334308386) (lf 9150485866255372320796) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 12470512451469747699730) (lf 14965997604) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 66527500640313) (lf 990873288056274964) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10182728842672787832836) (lf 927851487487967304) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 66524279119897) (lf 9298023799943902789678) (lf 66524279119897) (lf 66524279119897)) (node (lf 8191345281055680184474) (lf 122607492595762) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056439) (lf 93461307244580) (lf 2056439) (lf 2056439))) (node (node (lf 85835946946058649289785356) (lf 105558217064464) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 516155) (lf 9298059838636526469184) (lf 516155) (lf 516155)) (node (lf 134156258156740) (lf 1004423676739420234) (lf 134156258156740) (lf 134156258156740)) (node (lf 3309861) (lf 1099008059235991588) (lf 3309861) (lf 3309861))) (node (node (lf 1466531) (lf 8043600154838469885976) (lf 1466531) (lf 1466531)) (node (lf 13490503876) (lf 860290892316508172) (lf 13490503876) (lf 13490503876)) (node (lf 16175194349) (lf 765688906225369100) (lf 16175194349) (lf 16175194349)) (node (lf 3391835) (lf 1098976173398360114) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 155659) (lf 3195245) (lf 909830483788398648) (lf 155659)) (node (lf 102816082649227) (lf 1080947480969445400) (lf 102816082649227) (lf 102816082649227)) (node (lf 42336231399437) (lf 105013292875796) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007157) (lf 945832893065134092) (lf 2007157) (lf 2007157))) (node (node (lf 42333143965709) (lf 864780749122306076) (lf 107759119564868) (lf 42333143965709)) (node (lf 64325524299827) (lf 864790088797028396) (lf 64325524299827) (lf 64325524299827)) (node (lf 120960373522580) (lf 111063492804646) (lf 120960373522580) (lf 120960373522580)) (node (lf 16846315739) (lf 7305712375291212873748) (lf 16846315739) (lf 16846315739))) (node (node (lf 3691192343) (lf 927825091356721168) (lf 3691192343) (lf 3691192343)) (node (lf 9224227824150620029098) (lf 9150449850652492824628) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827035) (lf 14965997624) (lf 1827035) (lf 1827035)) (node (lf 1056833) (lf 909824986230177828) (lf 1056833) (lf 1056833))) (node (node (lf 8117414157133615939732) (lf 1117005965339246608) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1630403) (lf 8043708267617806041160) (lf 1630403) (lf 1630403)) (node (lf 7315742763) (lf 134155384815704) (lf 7315742763) (lf 7315742763)) (node (lf 3277107) (lf 891816085010481190) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1409392645) (lf 3506553) (lf 1062958370958917688) (lf 1409392645)) (node (lf 59927477723173) (lf 864776894657429532) (lf 59927477723173) (lf 59927477723173)) (node (lf 7449731143) (lf 122605479329812) (lf 7449731143) (lf 7449731143)) (node (lf 139104933028021) (lf 8117450174931155845132) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 3154239495) (lf 136350381572140) (lf 1062960569982320714) (lf 3154239495)) (node (lf 134702322573461) (lf 900825483422728236) (lf 134702322573461) (lf 134702322573461)) (node (lf 1108007568553853078) (lf 105014769418282) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 139105067245789) (lf 1098959680723943444) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 31338296188949) (lf 105557411594256) (lf 31338296188949) (lf 31338296188949)) (node (lf 35738221977629) (lf 7600923349557583544374) (lf 35738221977629) (lf 35738221977629)) (node (lf 106994141370981130044981282) (lf 105015977771068) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3350935) (lf 103359999082532) (lf 3350935) (lf 3350935))) (node (node (lf 1826971) (lf 9297861658262689251352) (lf 1826971) (lf 1826971)) (node (lf 98531217821735768226848834) (lf 1117012562409111628) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 68726792233005) (lf 666609716570521612) (lf 68726792233005) (lf 68726792233005)) (node (lf 3473729) (lf 93464394399786) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4764917767) (lf 89620666875920) (lf 129749620686904) (lf 4764917767)) (node (lf 1581231) (lf 9150404801462079504412) (lf 1581231) (lf 1581231)) (node (lf 630801) (lf 14965735460) (lf 630801) (lf 630801)) (node (lf 16577880279) (lf 990868890815528972) (lf 16577880279) (lf 16577880279))) (node (node (lf 10403094675) (lf 864793393975787578) (lf 10403094675) (lf 10403094675)) (node (lf 104465887019158) (lf 1117005965339246636) (lf 104465887019158) (lf 104465887019158)) (node (lf 51133398212635) (lf 1062972119015325738) (lf 51133398212635) (lf 51133398212635)) (node (lf 9445872513899808129212) (lf 9002902902068126203924) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12550627475) (lf 1116991671687872528) (lf 12550627475) (lf 12550627475)) (node (lf 106115557138589) (lf 7379562422871689527354) (lf 106115557138589) (lf 106115557138589)) (node (lf 7852597349) (lf 1062972120760156228) (lf 7852597349) (lf 7852597349)) (node (lf 3490073) (lf 111057654333476) (lf 3490073) (lf 3490073))) (node (node (lf 270353) (lf 810731500911099928) (lf 270353) (lf 270353)) (node (lf 1646665) (lf 14966128703) (lf 1646665) (lf 1646665)) (node (lf 7449731119) (lf 1062926485121433612) (lf 7449731119) (lf 7449731119)) (node (lf 3195211) (lf 1062942977796276266) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2885787659) (lf 138549404860432) (lf 103361073053756) (lf 2885787659)) (node (lf 100617462112403) (lf 981870486714155036) (lf 100617462112403) (lf 100617462112403)) (node (lf 14430134419) (lf 14966128676) (lf 14430134419) (lf 14430134419)) (node (lf 140754200477940) (lf 801722100888158228) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 86321931657363) (lf 113260637044812) (lf 86321931657363) (lf 86321931657363)) (node (lf 11511308765289750364184) (lf 9150548926545760272430) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1810525) (lf 122607492726834) (lf 1810525) (lf 1810525)) (node (lf 2023663) (lf 5905891364) (lf 2023663) (lf 2023663))) (node (node (lf 85837127663781805736230924) (lf 1116998268757737488) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564859) (lf 1080969471202000960) (lf 1564859) (lf 1564859)) (node (lf 7047274535) (lf 1099000918181838922) (lf 7047274535) (lf 7047274535)) (node (lf 3309863) (lf 1062942977795899430) (lf 3309863) (lf 3309863))) (node (node (lf 10773348923200854310916) (lf 8043618169236979400728) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 99740291233316286277107722) (lf 1004411577950584844) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 8255348851) (lf 7453250294686092181516) (lf 8255348851) (lf 8255348851)) (node (lf 3375457) (lf 846774593460338738) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1138821) (lf 3342701) (lf 103361072824376) (lf 1138821)) (node (lf 837765199679471754) (lf 9150512885654113337368) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6241755205) (lf 860285395295158292) (lf 6241755205) (lf 6241755205)) (node (lf 13724936103172250681444) (lf 1062926485121597452) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 81000834017446539126980612) (lf 1134996726765027356) (lf 1062957271447568452) (lf 81000834017446539126980612)) (node (lf 33538930286629) (lf 1080962874132037676) (lf 33538930286629) (lf 33538930286629)) (node (lf 134155184144532) (lf 12818513958) (lf 134155184144532) (lf 134155184144532)) (node (lf 16846119099) (lf 8117369114535909539860) (lf 16846119099) (lf 16846119099))) (node (node (lf 10268893331) (lf 1134990677302771728) (lf 10268893331) (lf 10268893331)) (node (lf 1548349) (lf 927840484519936052) (lf 1548349) (lf 1548349)) (node (lf 8657805401) (lf 129755190755384) (lf 8657805401) (lf 8657805401)) (node (lf 17249018097) (lf 1062947375842476068) (lf 17249018097) (lf 17249018097))) (node (node (lf 270363) (lf 1117012562409111568) (lf 270363) (lf 270363)) (node (lf 11953940561512800755778) (lf 9150548940839411433544) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 15906726091) (lf 129755190755432) (lf 15906726091) (lf 15906726091)) (node (lf 3178809) (lf 1062964968028782630) (lf 3178809) (lf 3178809)))) (node (node (node (lf 4630683653) (lf 3375485) (lf 111057654333496) (lf 4630683653)) (node (lf 11068532865973856059428) (lf 1134992876326191132) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 113813078204559) (lf 122605479460884) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104664461493) (lf 891789697939456012) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 13892706443) (lf 837768497676632116) (lf 1098989367538286666) (lf 13892706443)) (node (lf 134152566751380) (lf 109956263641132) (lf 134152566751380) (lf 134152566751380)) (node (lf 5973401625) (lf 882810541734133802) (lf 5973401625) (lf 5973401625)) (node (lf 141304224719085) (lf 7748479269057321205780) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10330573028833030774806) (lf 131948911886352) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 68723839311901) (lf 9298023804341949300790) (lf 68723839311901) (lf 68723839311901)) (node (lf 1876163) (lf 1004411581708681284) (lf 1876163) (lf 1876163)) (node (lf 3293453) (lf 1098981670956531748) (lf 3293453) (lf 3293453))) (node (node (lf 1564815) (lf 864774695634173976) (lf 1564815) (lf 1564815)) (node (lf 127007486189767) (lf 1135043453861691468) (lf 127007486189767) (lf 127007486189767)) (node (lf 110016824881924623630434348) (lf 9002677717688710758412) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3178821) (lf 1098971775351849002) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1630343) (lf 100066497314832) (lf 882808886963765308) (lf 1630343)) (node (lf 16107700398) (lf 9297996768450533867548) (lf 16107700398) (lf 16107700398)) (node (lf 7583899665) (lf 122608700391460) (lf 7583899665) (lf 7583899665)) (node (lf 16577650871) (lf 9003074034455920082956) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161207443) (lf 1080966176089964602) (lf 14161207443) (lf 14161207443)) (node (lf 35737953558581) (lf 1117024657037197356) (lf 35737953558581) (lf 35737953558581)) (node (lf 12765696388745191309338) (lf 860290894866645042) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 1056879) (lf 990873288056700948) (lf 1056879) (lf 1056879))) (node (node (lf 14698373275) (lf 963870381587218448) (lf 14698373275) (lf 14698373275)) (node (lf 864795044787683484) (lf 9298059835337991585850) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 7315693637) (lf 1004418178912763974) (lf 7315693637) (lf 7315693637)) (node (lf 3359007) (lf 120952453791780) (lf 3359007) (lf 3359007))) (node (node (lf 12953329817) (lf 8855247886883911794712) (lf 12953329817) (lf 12953329817)) (node (lf 5973286983) (lf 122604942032908) (lf 5973286983) (lf 5973286983)) (node (lf 16040943823) (lf 76969572352012) (lf 16040943823) (lf 16040943823)) (node (lf 3211601) (lf 9003074050948594499626) (lf 3211601) (lf 3211601)))) (node (node (node (lf 10403029131) (lf 837759151089598488) (lf 8707854098070271393852) (lf 10403029131)) (node (lf 6863008549520194945170) (lf 9150512887853136592924) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8929206034056095482002) (lf 134155384815652) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 17181909238) (lf 1062930883167961108) (lf 17181909238) (lf 17181909238))) (node (node (lf 12147925139) (lf 1080977171206242382) (lf 12147925139) (lf 12147925139)) (node (lf 67623924949035) (lf 819754093328646196) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725718605901) (lf 1099000916571226162) (lf 68725718605901) (lf 68725718605901)) (node (lf 1958079) (lf 93462246801444) (lf 1958079) (lf 1958079))) (node (node (lf 121508719730843) (lf 963880277192015888) (lf 121508719730843) (lf 121508719730843)) (node (lf 11806208975238779568160) (lf 9150548936441364922432) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040911047) (lf 115461539561554) (lf 16040911047) (lf 16040911047)) (node (lf 3326251) (lf 990889780730806310) (lf 3326251) (lf 3326251))) (node (node (lf 56628540203047) (lf 7600923333064909127704) (lf 56628540203047) (lf 56628540203047)) (node (lf 129207314768011) (lf 105012756414476) (lf 129207314768011) (lf 129207314768011)) (node (lf 7986896947) (lf 8707628891700623392780) (lf 7986896947) (lf 7986896947)) (node (lf 3514795) (lf 9002893911361545863218) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204359) (lf 3195253) (lf 909834881834975288) (lf 1204359)) (node (lf 8633913991695749628042) (lf 9298122867041077215256) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6241755149) (lf 1004406080929234964) (lf 6241755149) (lf 6241755149)) (node (lf 13724936101522781798452) (lf 846753701665669132) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 9463480452) (lf 100060054863916) (lf 1062958370959065158) (lf 9463480452)) (node (lf 64325255864357) (lf 900819985864507436) (lf 64325255864357) (lf 64325255864357)) (node (lf 48934106488855) (lf 12818645030) (lf 48934106488855) (lf 48934106488855)) (node (lf 68727329366109) (lf 846758097833099284) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12282159251) (lf 864776894657298448) (lf 12282159251) (lf 12282159251)) (node (lf 68723839311931) (lf 1135006070465986612) (lf 68723839311931) (lf 68723839311931)) (node (lf 843877) (lf 882810542942093372) (lf 843877) (lf 843877)) (node (lf 3187075) (lf 108856349229092) (lf 3187075) (lf 3187075))) (node (node (lf 1319067) (lf 1135043453861691408) (lf 1319067) (lf 1319067)) (node (lf 11953940561512599404548) (lf 981897974504865868) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16846250187) (lf 1099008066416705644) (lf 16846250187) (lf 16846250187)) (node (lf 3473723) (lf 801734195918815274) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1613957) (lf 3359103) (lf 1062964968028782648) (lf 1613957)) (node (lf 25841409253391) (lf 6862999529118679597084) (lf 25841409253391) (lf 25841409253391)) (node (lf 1071978770998018190) (lf 1099000914557960212) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2023543) (lf 8117477196528920117260) (lf 2023543) (lf 2023543))) (node (node (lf 927837190347636870) (lf 1135006073083625524) (lf 129749620686936) (lf 927837190347636870)) (node (lf 31339772796967) (lf 1117002666804314156) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120901705) (lf 1004413778987139114) (lf 8120901705) (lf 8120901705)) (node (lf 141304224653501) (lf 8707709960891962720276) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1269787) (lf 927837185984806928) (lf 1269787) (lf 1269787)) (node (lf 68723570745373) (lf 1080963973643862070) (lf 68723570745373) (lf 68723570745373)) (node (lf 1892547) (lf 1004418178778546244) (lf 1892547) (lf 1892547)) (node (lf 3440913) (lf 990899676335603748) (lf 3440913) (lf 3440913))) (node (node (lf 2214830105) (lf 1116976278525018136) (lf 2214830105) (lf 2214830105)) (node (lf 127008023109831) (lf 9150666037728258162766) (lf 127008023109831) (lf 127008023109831)) (node (lf 139104396091621) (lf 76969572335628) (lf 139104396091621) (lf 139104396091621)) (node (lf 3293509) (lf 8117414162626811232298) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13490135175) (lf 10939367440) (lf 9002893916859104002108) (lf 13490135175)) (node (lf 63225878454323) (lf 9298023790048298139676) (lf 63225878454323) (lf 63225878454323)) (node (lf 63228026216531) (lf 122609103093796) (lf 63228026216531) (lf 63228026216531)) (node (lf 66528306077753) (lf 846758097832935444) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 7748434236364146507923) (lf 981890282822516800) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524816023607) (lf 6863008546213539004462) (lf 66524816023607) (lf 66524816023607)) (node (lf 138003542139083) (lf 1004413779524010034) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105591) (lf 9003001981259928535060) (lf 2105591) (lf 2105591))) (node (node (lf 33537050976269) (lf 864793387331960848) (lf 33537050976269) (lf 33537050976269)) (node (lf 1135011022429913244) (lf 9298239979323086733370) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 6778560549) (lf 1099000917913403462) (lf 6778560549) (lf 6778560549)) (node (lf 3178789) (lf 1062970465587003428) (lf 3178789) (lf 3178789))) (node (node (lf 319523) (lf 7084369463003828371480) (lf 319523) (lf 319523)) (node (lf 7047028805) (lf 860285394758287372) (lf 7047028805) (lf 7047028805)) (node (lf 16040714415) (lf 76972793577484) (lf 16040714415) (lf 16040714415)) (node (lf 3293523) (lf 97862440910898) (lf 3293523) (lf 3293523)))) (node (node (node (lf 13624270987) (lf 107212584878104) (lf 9003074060844199149628) (lf 13624270987)) (node (lf 8929061901273685835922) (lf 9150666010240467468316) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16443400389) (lf 122607492284454) (lf 16443400389) (lf 16443400389)) (node (lf 8389615675) (lf 6936741465019331723284) (lf 8389615675) (lf 8389615675))) (node (node (lf 99516071190661) (lf 1135039058432458864) (lf 99516071190661) (lf 99516071190661)) (node (lf 103916399648939) (lf 7084387492795500675124) (lf 103916399648939) (lf 103916399648939)) (node (lf 8389369885) (lf 122608700391480) (lf 8389369885) (lf 8389369885)) (node (lf 8658067569) (lf 93464394285092) (lf 8658067569) (lf 8658067569))) (node (node (lf 103914654638221) (lf 113254932774928) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953559201) (lf 9298276011418640646208) (lf 12953559201) (lf 12953559201)) (node (lf 108807751488355205487820872) (lf 1099000918718709842) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3359023) (lf 107756703383590) (lf 3359023) (lf 3359023))) (node (node (lf 10847144907794593103878) (lf 9150449835259330035736) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1053962173196812426) (lf 105012756545548) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16443662547) (lf 7231925394598193938444) (lf 16443662547) (lf 16443662547)) (node (lf 3342691) (lf 1062947375842787378) (lf 3342691) (lf 3342691)))))))
set_option maxRecDepth 524288 in
private def p32070 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x38428aac01700f640cc052840b031241028a8c727208a158c81083851e4607740f7854b223a22ec3db871f0ff2448c708807b00f240cc7d785910a5e15bc7c251238a96443482381ef0ac6408488e88bb0f7e1cac3b38f2303ba44fc01185390a6a45447d790cd03e208b414082932026448c7ef51518f7e1cac3b38f230ac6446481050e3827606ea45dc385072d1c9e79185a703de44342a581dd2236159c39383890b1a009c1f29029080e17942b685b50fbb14bc40688330ff1009e2c68407004d1c9e8198f8503de01ec7088031010a3ebc2c785a7221a159c88d81dd00da008c823854b0a7214d42b790cd0ebe1c7c3b587730ff2083429782f1001a0e2c100903d057a09fc7ef82930902108415b88ba83df4434823854b0a7214dc29990e31e4607748aa91512042158c01f90450056455c753803522ba3e142b781ef0ebe1d9438f87270ff21f741c4858d0a5d1f763ee9032a2bb17c42f9903d01ba3f7a8adc69f0c3d1f763ee83fea2af443482390e31e46455429c853722a2408401f802b01a23f7c2f9854b0ac641148ab81dd22b238440f6822f226e404a8acc1dd006208c40f951578eca1c9c411861f0d3e121c82051558a7214dc15482931d4e3f7c01e80d1005545468a887670e561efc7918039070a152c1ef839ca2a738442079032a2a33c8c01c81dd0a9607c28a7c03b013d45360ee82a5044207ca8a5c385073d450e2c7822b0b6944d60e9813ca1c744d479180311c2244fc82290e32286404a89fc5631e4600e481050e3a27e3ebc89a8057205215b47c28047003e3c8c114858f0006077c88690470a9614e429a82a503da1d7c38f876b0ee61e24100820d21c60af4178827f1fbd44fe89a8f8503be4434823854b1e4600e415290210ac6411489f822f03d945261cd85b9228f1eec8a0c829102144d68a08f8503de408489a8f22a287015402980151a1a343c8a1514582fe026a8a1c09b02fe05d40dd51359f0a077c02a8053003e005488690470a9614e429a8d0d1a1e07c414082a9054a0a4c75390131fbe09f417f83011f5e06ec88c813b02f643e470841ef83be4434823854b0a7214cc2b18f23208a07bc0f88225045e0a4c89a8faea2833c8c00f804700ae40a48a090210ac641143af871f0ff21dcc3b58f8503be15b41c38015221a411c2a585390a6a080415e913f1f5e163c112852f0be63f7c13f82f1041a01bc04f8e10a2831d9c39587bf070e152c1ea839ca27f14cc29c8057205215b47c2875f0e3e1dac02381df03fe08f410d513d854a44be350861ea21b1584822910d1e46159481080390a9644bc866513b83a6075c1ab512fa25e3c8c2b29021007207742b090450a9614e42998231044a08bc7088faf2026087417f8fdf03e20a447539139808244de0c1809aa26b087480982ff1fbd44be7918565204200e41c28561208a152c8979135223a0e6a89acf230ac2411488d8565204200e42a591338f7e1cac898c767219944be2068427225b40cc03d8e10a21b1d9c39587bf1e4615948108039070a152c20c839e8fbb1f74411910d0c3e1a7c820512b8e4e208c30f51298a964332893c20d0ee61c7c3db839ea24b195c09382d2a2470bfc13e512184463c8a88fc7cd10661eda88ec3df20852cd613e8fde804f158c8228f232236410c2a5853100da0e242f280270b6a2cd41f6511b844a08c47d780791c21009e013801d085610b41e49028a23300cc0f082230abe07ba88bc13b027206ea88ac55b006e0e7a889c0c701d544462ae82a903e5443e32b81270959443626484d9207a442e1c585f1018e11a2884c0eb220f1d943a3c8190e8d1d660ce87e710761d62882c097089216d2881c043074919b60888641026e19b4417c74f0fee20ba880c68b09d143f603c809a8b77101c00445b7872243f2290c5bb0a4216da87fc58d082216e287ec5a3010a0ff287dc5250b0543e608590f78046026a87ac0cf019a06ea877c4a70cb143862b790f10b0a43bc3b5443d8bbe10f2369c2291e011b4636886dd0da5437e0f382af21bd0026004800321c11dc6289843c8e5f1cbc3b847c98fda1f22879c8330f991f0e38f87c2a1e3001c000856f03fd438e0038005051e438a877c833100143b64198772a1d71f143e750e9823a06ea873c7270fb943960048001100715b41d847238e46200a871c2f30be609aa3c7c7270f1d1f1639187c4a1c316341f6476d8eda20d43c54b358f9a20cc4064797906a1db23c6c8330ed51dd63b588330f2d1d063c688290ee9172e40d8740824b0484092802a8b8f172c29985c68233048c08f802a822f046408b802a83371a2c0a684e88333066c0cc867f05fa1aa43cd8841106d0dee1b2837a93d7023406049df93d62cd417382db13bd2cd64f58b3505b227fa4f5c2e505ae0b8c4f550df81a2180413d50dd834206a40c850dba1b6408c2079034a1b7104c212901ea1b3284425b8ba8a1af05240a683fea1ab435481c8427203d435620a840f204d434e0d181ab0321433e1f1905aa19b07740f750cba19a433c86550d19bfa37041498e26a19f433c79b82851fe14336866829b05060a5c78c50cf85120a7c78550cba1964336866828f054a3c22866cf2b05163f9a865cf1b1fb20a4c80d50c988b225ca863c44f12f10e661c28398a18b431472584252179431621384231c8d) (ReplayFast.packedGroup 6 0x1ce23c9c7a70f251c863f687208e6f1fb439b47df8fda1f7a3c2c81b0f091df640d877c903320ec41c47e790761f9a3cec83b0f391dee41d877a8ff321043fc472990821ca23cdc8410f351ffe40c88228fd720643f547e590321f923d2c8190f491e6640c87988fd320a43f447d190521f42399c8290e651f5e41a87d68eb720cc3ad454b9066152a3ecc8330fb11b6e42386da8ffb210c36d47fb908a1b6a3fcc83f0db514be3fe852e8ebb1fec297475b8ff214ba3abc7ff0a5d06763ad819c8e5b1d740ce47298eae0672009c72d00251c8639480128e3b1c84009454b8e3a004a1b3c1dd0aaa152a17cc36705f10bee1b382fa85fb0d9c17e43ef87120fba234c38b08d1468e0f291a2a33f143c8cf519d83a246728cbc36f232d44062879100a3070db48c151718a2245c28c4c1e5231146161b791848ee71c3c3b9516b8b2245aa891c391224544a61c89128a25b182c89648118722204288ac385222945662ac91588e570d9c3954b3587222cd22b3c3870acd19e61c68678a2070e3488147f58a1e1fd20cdc509033509361b9824c842f079410b421b83ca086a10cc1e504310e961c683a489cb143c2724401872210021fdc39107f50fe61c883f88877144c21d44398a2610e221fc513087d0b461b882d085ab0dc416a431586de0c52187c36f061d0c361b7830c843b079410e427783ce09da13dc1e704f511de1c9847687970e3c1e544b18a2212c2257c511095d12b628884ac859f0dc416742d386e20b4a13fc1e704fd09e60f3827884fb079c13e421f83ca087a1e6c38f07990f261c783c8878b0e3c1e243c7871e0f1a1fec39107f90ffe1c883fe8953144425444ab8a2212aa1c1c36d070513b628784ec89d3143c27444e78a1e139a275c50f09d5435e1c890d6a2f707948bd510f8a22443a0cac1e7032944961b89124905b09a48aa80ea8e9b20b43a651a9806e0e728d3c53d0c791f8e3fb87e28f2b20b43ca51a58c3a0e743df8824a347091c03e821aa34316f42df8548a33f055488040b9817202d4015439d870a0e728cec70f0a3944862269120a3371a2c28486cca333070c18e814102d1462e0e8918aa32f1a3418751958ba617442a4519386e2046c167482b905a20aa8c8c7890f6d463e1c2803701d245941ce518d8a22194c1dd84ae96b72ddc18e8b5aa3171c3c28e87cd06f546261c885a30a91461e02090fc86230dbc18847778f4e1dda134c1e304d1461634683108e4b1c4c39251838e2a0e0a8c0c36d03ae0d441c1424581520912189c36f062545fe1b7868d062545f60a58190a2f7168c042821ca2f315442c251778bba17642a451278936131a843c1e100de0832587c97314c2023455b4afb8456449a4e5c41f0836102484349c993be27244e58af305d22bea4e5c2dd05c22c3a4e4c9df13b2272416f89caa2eb1b9c36e8676a2e72eb42798bb4a2e30474256516f8826103c84a516d80660e7a8b5c1e100e608321cfc557073d449e21385570b1e0e140f0806f0066449a3dfc7ed0f7d45a606380350552444488380e88e931fb43a451678ac21b0c31e51658f821d2e3d3874a8d3314cc29a8698a2c71c5436751618b9a0dac0548242a2bf1c0c1bc515d8aaa1a842dc5157a1da1d7a8aac7890e89454e1c785130a220f323c4c8330f113d167a2855d0ab2426a7a2cf430aaa3d1289fc5490c461702896c0dd08ed0b2e1b482ca8ee70d943b9512980f60fea891c14d02920fea890c459088a25fa88dc7a90eff21043bf475390761d4a886c6890d0e1522871ca3309ea2b1a052c59b0bc10286050801701492cd603d83fc89af050c26b443d8a2602f421e481180f60ffa3fac68f08e213a23e6c7b10fee1fd23b9c1d106f91dae02090f500551cae342814505f51c9e1b786950e4b174437c471f8a1e0dbc34b86f88cf301141d241958c16037413d41938326067c0ca46758aa607c22b3c57500a20eca2a5c2a5045e07ca013c027208514de34686f88a5b19e436f86748a571c4c3644397a2821d8a0f7c69f085216e2013d10d208e14e429b85350a6234340f7801d004601b439385270a5214b42f885f3207a3f7c1cb90210ac63c8c822911b004e40cc042807b1f5e384401891290ebe1c7c3b58773041a0bc47c2827f057a0804028902907ca0f2c25284a305a9009e0f783972042158c82283a1004d0e5e88690470e4e17cc7ef85f1207a14ac29481ef00da008c00b854b0a6e14d46868d0f072a1c94820912d223a0e5c3db87bf0e3e1cac3e687671022384403d807700ea01e48198faf07de159c264913f08ee3c8c24b914d2026060c15590f9023a438a408c725208207bc89683952246159a392c7270a5614a40f7854b166a40cc042807b1f5e3844890841b07be448c1cb90450f76179439288110b6945463e187b6966b100c0f78b351c2201e47d7910d208e1c9c2f8903d002e152c88e88bb0f7e1cac3b3847d1d4e00dc791914d202606240524567a21a159a59ac395221a103c89185668e4f07bc39390450ac640848a88b351f5e01e40429152a25b1094205912c966b454439390451e4607742b19021227e07bc0368023002e4434823854b0a7214d48aa9013044245343af871f0ee6455c708807b206602942058591208208340c282f105e60aec59a5157a2a21c9c8228563083640828aad1550836)) (q (ReplayFast.packedGroup 6 0xa1464047338e661d8a951c18b02be290451f831f148d4a861b7836d06b14a6632e894ea52701e410b528181d2441c33a4ca7a5264a046449299194e253a94fc03501d24a7688381f0994f32040d981a5192e04f4330848b194d4a660d986e5034a1bcc09e848b0ce54a06949812b0abe00e40f887670e924a64607928101d14a6e1ea856d22f14a669418c7d0abe00e40f8875f0fb21d9c3df9298a4cb00e4932529999021b943798c972532329c3398661129d4a6664b9291129e120c1ce8c9309724a5e2fc80cb08cd4a5609980e8a5270dc41b68c8113924a4637286f30ced4a3e37286f30ce54a0e1b7837106da09e413b92150c02030c6078ca7055200d42ae81f10ece1d943a487ff01d24a0c095865b13923202946c1f325171874944c7ff0ec94a1e651823117b14a163618358a5070dbc1b882790bda180430e8ca6a5030dbc1b880c3018a09dc63e4b91820604f24bacb9108b211144ba4b9192f2111c5c8527f807244cc45d51e98c1247a293ec67f0d5149ee01a81eaa4f3189c31a9176a4ef439c2975275884e3b12939cb51089e257a938c3e122f149be0ab869709d149b6388926b8c5a19ca907c701241d08de11b837c8ffb050433f82fa8f3b1e743fe52698ed21d5a933c2590c1e0ae2932c55f0739498e2798bae978b130c25b8bc4a4c30464015826f05a51dae03c81e50ed5287650e904f0cc2430a50ec65d0cce4142502ca1d1409497e26084bf135949760b181651b5d496e27984ff146928762608a1ca4b313cc4d74137839604da502d257172e130c5025257896a12dc5034a1d897e12cc50e52558c8219aa929c1470315036e26190d881af036c06b81ba943f289c25a8a1e95b316b42d48ad894fb13ec27e84f114f9494623584a8a49f493c27d84ff1351493e50984fd135d4936083818aa18b4314846498f889e11044c744f78e0619f427b80f8a3ef02ec2ea91f6977b052c1894997977a111c4cb524b944e13cc510524983aa460a8fdc21b0bae47ea923d247177f266c2238bbea48f1164222898ea48b177c05e843ea38b0c6c10291c4a48710f405e85df22f60932920c17b21e945b6140921521950bf60e8820506361a140a2916d05fa1e743d5523f80f248ea91ec1d506a6460a901d203073548ee2cc821aa3e30d348f8523983a245b23bec2931f6d1de6102831b04721de43be877f0f5e090c36b837aa46f48dc4c7844312f548de22a8447172548d6220844f089625d2917d22f133648ce2268986a463052c8c2522f889e11645d9522d85ae256a080c0f3020200aa915c03b013548a623584aca44348840a88276a44f158431e5221832a488413c52258cfa1aa2911c4ff09f629ca910c60909d1487e01e806aa43b047c167521b86b2063a90cc2cf0ca209f290bc14701ea0632395c25b0e5548560688276a427049c2575211823a12ba907c51d0fe21a9a0ccc20503314826102916124120bf2906c60122cd452602e8063022e4522322c01f0215045608a86452279482e27581ab0ee148263ce8780a40f1c8c3ae520588d6443a901c58524031c8c3dc51eb86de47aa8ffc03d227e00aa8fec45d091d47ee2d18770a3f3046c09e51f7877210fa8fad1d3073918163028658a3e7051c0a4802aa3e3052c8bf51ef8dbe1b9c36751ed8c9e1be28f5c691062247a630286f8a3cf173c121517d83aa45f28f2c58523c71c8c3b051e18be61d6a8efc6950625477637384aca3730cdc8dc51db8b320862874c51121d103e61bd86a910321eaa077c0f901de00aa8ecc20505f92c76391880e929f253c2278b1ca3af06ac88051d583e2474e3b487c0a3a30de48e7c74f026d473608c82d4a3971a5c27651c988d613b28e3c041013947160a2868505f9470e6f882311f9d45be3bf879b22de090a8e0c6270d9146fe13a82cea37b046c16a51bb846e0dea8dcc70306f546de0a684eaa36b1b0c24b51b3846245648d8c3970b7120de0e980fd0319066633f86a9033220dc3bf8242a35f055c34b84eaa35b0ed421d51ab876a10fc37784aea2df1b6417e42378e861ec211ac1d10e1e0dec3d5877b046a108411b423b86f608ec3be87aea2db1c3c1bd516980f6028a8afc68b09d51b5636a837aa2b7152c3db474f8e9e1ec28a6d0e70f79135633e84d48fe320643f85149805603cc09e514580fa02143b8513f80a601540dd513d833a1fea888c5d5087d27ae2ad91a4908f17542f54845876a12ba421c4ff0a39210606e860b04f920fe3bd82369077158489f4839870a4522336c4bd0cd920d62aa915a9067157489e41ef8aaa07ba414c1c113d5208e20a916e8e4b109c8b646898d121c92122c36b04890d961b2915e903707748b4439f870a0e7a401c38710051fde01a91108fdb15748a6467583ba19d23dac03b228909960f1826483d707740f5437d86ca0df2121c36b048508360f0820c8417078410543af870e0eba1d9c387076508060ef820083fb077c0fe41ff83be07fa1f6c38907d907c60ee81f083db07740f641f383ba07ca135c1e304d5099e0f1826686f30d941bc437786ca0dda1cdc38507351ece01b839888cf0e2c23343b1870e0ec2231c38b08c511961c584648e5b1ed439647a78f6a1eca3d1c7b50f4506763fb819c8eab1fdc3aa47438fee1d0a3a7c7f70e9d004e3d380128ed31e9c3b447398f4e) (ReplayFast.packedGroup 6 0x457634d93349a37207402092eb188a1bb40d688210b22317403d8c8909d20614051482197b2077c3ad856f18d920562a192eb188a163c4108005262a302c1558c510d4208a440a87bf0832452a410c54325d631142c792b918c217c414092d318160aac62886a10452187c40a88210fbe45042348d1b22b94b4e2a192b918c217c414092d3104a187c34d9306a5a717c4969530786de0db4350869f258b31449628c6898f34ae41b7837104ee485413c80190186008c3008c7906de0db41ab81890929205640a84190b714b4e3ef87bf08d2445468dc4c9081a204462e4c7998ea318462a8c0b006e17b462882a71a3631e499a8c709a371a6c30f882501461d240ac911298f300dc1b7836d054e1a848978b051622209418e92d2906717bc62a855118d919b60998c648bdf09642f7855f0aba15645f492ef1aa2353414082ad055e4cc467e8d1f184232dc01a8d7d044249ec3b3874901d204cc6a045efa5720dbc1b8930710664cec01c8c7917ea2f4406385ef1a36301a2f7d33b10664c1c63c8bd125722fd4063803906de0dc41b682a90be207c433687670eca1d243ff80e901d6187430f81bf0bdd31e695c8c351aee4d2415480c7007207c43b387490f7e03a4075839d025605641e78c78a6934ae46bb80c700720dbc1b88d9b1a37180413f8d1b0032007c0f887670e921efc074839d02560f3c03553478032008c04f53458b1e16d29a1c01d013d31e601d8c789a370dbc1b88281053a09e43008d1aa683452c8a385b4a67f1d9c3df914aa1ef180415682789afb030c6be47fd803243da2f7c2e105d217bc1958b248bdf183c95c825906de0dc41b682e105d22c940a0849509de05ac3a8879b05f61ff42f7861ea67b0f74686466d855219b299dd3071a9119b60f885f1018e1d7c3b387650fb21d243ff8467222603a430e861f037e1bf4336533985524bba897c5f1225d20ce98388331a914cde0fb82090eb520ce1b8836f242a0a0401c8833181e209a419c37106de4854155930521be366c69785ed0502187c34d88331b2e4cd629a85430b914bae1b7837325d54cce32f861ca60f4c1c01c8bd90ade0f7c1ce87b90e464ccc2c152bf807219d43b387bf257d4c1e12c836f06e24c1c140921525de0aa46105307a57234f41c58be917b215bc0ef836f06e20dcc9838277242a09e40618023184217b42a18035043e19d465b875f0fb21d6c234858f0b2213246a68c891a714c1e5f493350cea07b401a8c2125620aac98353358ec21c8c5ec856f2666160c1f18d40a667178c992533186de0dcc2cc92eaa65f08c486641ef8b1e07ba996c4cb07dd4cae1ef839aa6530a0433a4397872e16d2971d2e3102d4b7e2b685e525bd4c9e04c84f921fd4c961b9836d04ad4b7e1ec8582a1d72fa41118cb6a1cb199c2c24d698b1e163466592df1ad116ee21685bb21d64392991c8010b054c865ee92df17e14c7e2b68582963b15342b683d90bca160c58e85b4a63b43ac1f64c7d8d4a31f298dc1f12633474c1cd531796560b845b24d7d818e0dbc1b892b904fe18046be5315818a031c62492b918c14c4e0378071196e4b7c69c5311853e07c2987c2e105d22a72986c53b0b914c2e98585530aa23152985cd490abe31b2984c5310a761712983ccb70442347a982c36f06e24c0e068827e905f20bc09a53018bc6160a97fc6a30c3d4bf606280e8a5f7197c4a752f98a8618f297bc6c325414bd68f18580a5e700e48fad1f503e14bc611290cca5df0dbc1b88d51254e336a976c2ad1a3d4bae03c821ea5d301bc04b52e78e46160a972c75725c71da486652e1a3ea433296fc36f06e64b762d18085043d1f8e3f187faa5b7101c2da5207a40e161296cd1e30b054b5e2c7875aa51318749448674a5ab4b2c06d8a0aa5a71d2407551e58aa60a748f252d18b220fb2967ca1125874b0c5a052cd8ebe07c2965c499096a4362964c4cb14dd4b0e16e82e116e1327e2a78295193d4ab61d984670f8f439c3e352818aa647968f286749327264c25b89148e3b1f1438e5105920e0b7c4844ca7818a0a449404c9f8be64af264dc7210ecd325e37681ad08fe12142744c8f991e325c6c6865f1b09325e33386611b35323e6868d130cba346a644c59710212f665ec8c9b0a2a325a63ec55903e60e5c87f4c7980d6310600e809c981f1da40f84bd99882329c1408c79220a32242af803903e61d9c3df8c9f220a322463e8c0f0836100c5ec8c8f250f01040c29168a20b31f42438c0e99471d7c3b3876321e61cdc8a0910507d9327e1cd83df193d321626c88109903015c1e54c7d988200d463e8ca7050232049614c7998820dbc1b692ad250e321463c82250446328c5ec92c78d8e4b160c4835ca587310401a92c31882154c64f52c39882329c649c28103e132063b387491902324c07452c183120dbc1b686c506b94afe1ef839ca57b197430e52bb86562a9a4e1c37106e60db457082e113854a1e62092b125564a1a649c133192d31f606380c5192631f495cc36f06e24ade06e860b04fd4ad601f83a4a56707c489587648e671ccc04b474180060014106874104d54ab6620822f04424ab2958c36f06e64a4a957cab305ba2a8a956cca318f24aae1b7837323b54aa60c18356a54f180413c4ca7994e3102952c06f01314a0e179858f210d329e9418c7d194e))) (q (q (ReplayFast.packedGroup 6 0x2f462c7822b210d2de634686ca96bb17942c14b5b882a0fb2581c74b01d12b9e0418085062520ce02b83cc904300e40f9474181960a2c135882103e5098e3a0852303da1d7c876878904c51d0613387410f1e1d940f5481597be20541458be709762fec419848317e920ce1458be70502157c01c883325ee300c573842317ba2bce8a6914a95cf0a041458be725ee300c2af803909964bc499048158abe00e45ec848317ea17e40658be3057e4d223c8c82103e112ee158836f06da061c8c8426384ce0994294800f041903b633685ef1a8200e42af881515e603b45ef8bd117ce346c14880c503e61d7c3b387630ed21e243a4914101d6058c1318bfb04d611ec2fc8bf481db03b425d828b0522307225dc55f007212ec0f887670f7e0e741ee8d28897703b42af803917b207c43b387bf073a12ec3c882bf267913161ee83df1b0912ee01c855f03e21d9c3df839d0e921d7c3b480ed09760f7461644bb870a031407580e902c612ec1ee8d80897718e4319878903661bcc1b9836d08f612b425d8d710bf209ac13482f306560c74661821f15cd12ee1b7836d098a12ec5ad40ed8abe00e40d986f306da305c66b8c75054607c43b387650e921efc3d2914b073a2c0c319863916ba03b40b1832b063a33a45bf847b095a339425c8b7881db305c0d281ad01d603b4063812b19c211ec0c7925f19c92d7666b8c1716ba03ac1a080c719c211ec27d8ce896bb06cc1b786f306da058c674847b24e633842568ce5066e031c6188b5c960706cc1b786f306da304c0b18ce908f633842568ce5018e309c5818c31897603a2613c32b063a2c4431684bf129d304e9758cd28f230dbc0d281ad06e20db43c84af39872304a3c8c79115e22bcc0c7850b063e2bf2609c55f007207c43b387bf2296112c1ce48159a8219b42f78815056e30e496387650ffe1d9c3a4855f00720dbc1b8836d19560d5c1ac81590d3603ac07680c5025633d466989c90cb6188240ac55f00720dbc1b68cf12562205414092c5250a304a40ac55f00724b1c3b387bf229620549608c31269e102c98a8c26902b00e496387670e920dbc1b68d0919a64bac0ac881506ad4bae076813319c94b1e2af803903e13426062855f00722f643af87670f121d243df80eb01d2452c1ce933d057e09a42fc8d0908f6130427e8d809a1334240998d7099e32f7c5e88be3018a0a440f887670e9203a40998bf690671d9c3df8832998f0dbc1b692c6995730e495f8c3498734cec60b82a919e9304e6098c39052233c2609c55f0072331c8a587c10ed232ac6098225260d32ae14893511955331e9a78cc705224baa9a8c22525d54d3e61884231871331e1128423198d350633685ef19b63504610534d857e33f26a0cd41006a0a44062930b03e21d9c3a480e9026633f29a5c55d0be64d260f8826910431e243af476d90421d7c0f885230a3e09a43b681fc90431e343c48820a57f157c95f533b85260a4461e53158d8631a25eec0cb17b94c1e2af803921994bae2af803919d2108c969d13322954b161b7836d03124646362835a97bb17e4234426385e64c845ee80c5070a0dc41b9836d02c60cac18e8bfb22ba300c3608b3715ce098c10f515d881a16342dc421f97b2077c1b7837303ee07d43ab854b0b1601b410f515586de0db45468a8f063a28a268dc221045e2f749558c0298f30afc1774c7584424ac46554c698ac231862cb85c890630c7c54747a78f4e20c2336c5ef18aa19b462648138ffe204a3c9c26b0f261d5a605c7090cd620c43d3837c96531c241be4a3d866e2ab24e1c15906ad20ce20b914a905b0ac41ad479186de0dc41b68af115e60c7451e466d98922f6415f8bd50dda06b433685230aae156c6388c75106620b44e18b291816120c6308489019631a4274826919121e4462e87df099611a2594c0c5006e03a4592d15504d1270e9988c4517b20afc1b7837106da04ac17489c3164a081454e4833850e4574605482da66231141b7836d10660bcc62886c306b20d7415881591816031401b882c90670dbc1b88af10c662ca2336cc490cda2f54605915d18f231d44198d1b18c120ce2f98bd9057e032c4194c7997b20afc2418c61019631e28aec36f06da0a0414192a918a1346e23e8c690a2a3192419c2690f1220744194c79890612246308c6918ca17e420b83dd04d2464445d48338c3a1984632466d98920314143866d231e0f74632482183fa149c13448158c720d722f7c36f06e217bc4198c5517aa31e4140881518ea0abc30082ad181609fc6be80190046026c4108561181600dc0d281ad02b2063c07586c10e8e1ef48a585c90b2e100c62e4821981631449588c4518e2163c1148419006e0dbc1b6914b0f821eec3a5914101d616e419b832b24e520562f792b918c217c44198bd518f20a0462a8815260a302c1b7837104fe00640618023006e457468d8c711912132423487e10e96208268dc5ef257231842f8883317aa31e41408c55102a4c14605836f06e209fc00c80c30046346c30f869b06da44bc41a92c4a2bb31748ae87bd080644528aec0370e8e208268dc037104a1d24410c0eb02b2028a40ad2b918c217c414083850a864bac622881518e2346c8ae861f103a1f6423484c9102231742c888209a37205463892b9262a302c2a18c610be20a041c28d1b0c3e) (ReplayFast.packedGroup 6 0x126c3d98d5c80130ea49c58d9d0aaa0e349a48d6b0b1a0e244c585110a1e44b42408cef186e078c2f980c5052a11e46c88411106a1ecc40e88251aba43cc3ad87490756002407447b38a22144c9c443a9931636641d48c01143215843d98d4b220611fc6bc8d8709364e0a3d9c7b322574e3c6c347b39b0e0e5450c8d99269235ac4c585110a1e44ac61b8037261a0e4c896847b19de3644062840b26ee1eca986c5611af2123c24d86c11aba015c9869152a25728649a48d6b036a1bc424484831b2235e42058c6f099600e49b44a19875230046cc850f1b3a4dfc6c893851a96156c50c818508fa14346bc8d870d361b1c63785f1271e34c401c933d054a44ac3de4a199b3a4dfc6c893851a96156c288850f186e28649c68393225a33bc6c380c5231e4e3e4d583d31ab94e369bf8d91270a124a9c3c53126194e166cc8479270a35e28feca4309ea2c624cbc0c5052a03a21d4c9972716352c01993491ad64e1c6c8841300e20e244c585110a1e47f46bc8393225a120c6778c3703c603140b080e70e8a1d1c2a587bd073226ac1d48d5ca3fb4e1c9c58d4b00664d246b58d910826262c0da86f1099647f46c3849b1aba26ac9b4c3990f6e1f645ee9368a717262c288851308fe35e46c3849b1aba4e2602b83e5078d4e1e24480b1270306d40d3813c932f36649bf89971b212766207914a932f27646ce93491ad601c44c586e30de2143c289848708fa352c6bc8d870cde103c019855b22961edc5818461096a265a581c5130a22262c24d8d5d1942077c9a48d6b071202c42a5804700d20f1a4eccd9d0a22143c61b802f27024e1c1c9912d08f227646778d4b018a2c0c88a53879af2124c9c2c98b0ac6361c24d92b527070f946ae5381a69210246b5537f8a2a361a9bed14b23a620829a4d34926f74de46bc41ef845607ba9bcc5110a1e144c1fd83f90046150c23b4b0396061f029bbc7c10e9603a49bac29118dd4d9628885131b0e20cc9b253738a1e144c9b7c0850b4610029adc60104f94d661118c6ea69302c44c58d8709363574034935a94330aa463749d98a22143c896847d19de0a5461b49ab8a22144c9a440b194321a6c4d5898b0a1e14340ac80b11b0e4dbc2598485091211ec6a58c371af200dc3d980c726b102c66c3850f1356286434d850d02b2262c05893511ad62764242848908f6352c61b8d79006e031c07387470f7a31bc2af84b307394dc6289937293b3262c37186f10a26276250cca1901631bd437185eb016211042228a0e8163144c504844d142902b605680b10a952866287851326a235ac9b88a2314320fa45095371a6a235ac4d586c113161b8c378851326e2361c4ecc66f13b20fa49b9c4b5142d2766287898b0dc61bc46c3866f13b14dc64c5936f8dc61bc46c3866f25954db617f8358a53b4a74072536b8a22143c9ab535b8a22143c28983c5078e14ec00e8400a5a70bfc1ab524b80724b4a510c4252295276625a8a2093ab18e436649ab9b221bac37186f10a1e26ac33889d90d9a27541aa924b144213d44d6524b9b22345437186f11356276437589d50d9a0d541a881b50a1e492c4fd82df05aa279a925c4f509e226a24eac9ab1b3a34546c8935b0a1e275427889ce93b336444ec851309e62864223891693b3143c37186f1135619c46ce8d15144219846c349ab9b22143c9b589d9249618e44d584f509fe288a925d36b13b234546c881a7035e492c083818ea49706d4378850f06aa0ab41a782d32496279c4fd82df0c662882925c50f09e628044f682df0c66492a4eccd911316143c4ea84f313b618b44ec84b51b0d4dae68a81b50de231bc14e8285186e4da6677936785aa437a9b2c49b1ab94d8e5ce8d6aa3cf06d40d38487027902ce05991e6a6c314442878ba709e62eaa9adc29f18dd4d668b280e6a6a706140504b9d8a1e144c89493511802109c6cc498b8a22144c5ce89810882262a5cec5110a26111c2278b9ca67b12241ce855b1b391cae342879d0e552ee628885131772111422c898a977314442898bb9088e264294dc33501f12fbe6008bf926b24d6c9a98c0117de154494d88090f7e22ec9a8933d09122ff29a9cbf91802302432e9352a6bf034c23b535397de154494d88090f7e4d4c1ce535ba6b630029aec57f0bc6170a9adcbd3006e2fbc2a8839d0f721c8c94d8bf926b3199c5f25357872644b29aac2a903e14d4e01c8bd6a6a3143c289934f8b2e0fe25f7c5110a260f3c1ea934117dd4a6e2a885110a264a6c5f78bdb0ade16149a4c3cf2683015c1e3533d881610945f946ab8e021aaa8e7c1110e120ba48e7837ca6771a5c0ab831281f31c0c33e80f8a4b316342ab9340935749644d5532d8e2e19da29bc7130a6d4c1e9008582a5e30f842a890e49327130c4c952eb8a9e4af296dc2f104391f7e3a487df01d212f423341ff80a207fa960c25104354a160388413265949ce3af90cc9947105465151318e6e44c2651c0710b1a328a655c22d1955497e2a1821ca3230bfc8bd514d8e2e19bc6a0c6ef0bd5346e233800b07653426152822d03e533c6153815f222533a62cc85c899c316642e24cd78aa64332655c2a302be44240f94c758b2e0ff261cc65d0afd30c62d183fe984f153496f8c1da3c6433260bc4210bca16d2609c58d0bca4b6a5fac2ff04f92d6e038858d16b5)) (q (ReplayFast.packedGroup 6 0x16442a88033081e452c3db87c121da1f64234839f19d6032c2fc846700261d6c24d80470ad2454c6ad446985e2421c1118c6a81b7001c2458483002202c406d8d3b0aa200cc212914b0f821da488c8c5e81b7164406d8d3f09964a143ea87d30eee439c5ee8cdd073e0bc4843822318ad036e2c884130aa200cc8a587b721e64a14631822301b50e7e30080d1055e09f2058c6eb035e32e465f8cc1198a33242a88033081e132c1f089d90f6e1f043dc87bb21e61f6439c872322824a145ee84690a4a32b4667860101a20abc13e831322ce196c8bc40118906122c37185110de2143c008839f09ae350c69f8d3b1a8e132c41180b089af001c26b8c6b0eb30e14392823101b5135e1c287250f7645043e087390f6e43cc2138033000e15342348d6507c2135c93f8c5e89af08c462f446980e2163494283ef075208c463143a980e24c9a1cfc6e30a221bc42878d6d1b26362c6bd8d4f081e132c058cba7096a19dc5d740118906122c0448007034e06bc287801118ae31ac6318c5f0aa200cc2128a21099601c43db87c10f7a1f6439c87eb17ba312c30080d1055e09f417f819118a6059404c850306762912008c561000e00442458483016202240d381af0a1e06441cf8d3f1a76351c69084cb02ca28d21cfc0310aa6036c1ce8a2102630f846c140db8062154c89940b18062154c11680db1a4234b46938d25099628843db878d21e61f649428bdd0a4a14a466c846921be002c15e8201190d00463618ce8800f001c0588c01002231bc1168223046234c46668d9901b71664004c5610d861722003c9971a960044637855f000e30dc2448d911b0e28649c7927e800f00244cb8d4b18de157c0588c010066001c071812d0ece361c3df938f073900264cb8d4b18de157c1cf8c370012036c4cb8d4b016230040198011000e11ec6bc8d87018e4e3c1ce87b70fb204c2004c0db0a22143c05881a7073e06bc0c68a790012001a1cfc0db132e352c0588c01006600440038483091235e46c88d8714324e3c1cc87b70f821f6439c8099001e04c625b8464825b157c41040db825a36440088d8701b6001a096c9971a9602c46008033075204b420783990f821d2c00885110a1e132c6bc8393225a120c6778c37018a05849ba80ea825b35ac9bd80b1180235ac9b98ccd00de07844cb8d4b00660e140088007179e1f446c88489186e361c098812d018e4d446cc8427073e1edc3e0854b0e7201bc019822b15f6026404b81450d0a135c05387588fa302c46009373199a01bc1d489971a9600cc50c83990f821ce43e88c3715a636642ab822b0b1e026427c883895a728640588c0126e6333403789971a9600cc00880070256143c289859726b2100404c8017004605640b2810b056234c23e8ca19016230044cb8d4b006605849ac92a48753265c8958d4a8163361c00880070162364406dc4890fa102c600384b714322c0c3e087690f6e1f648798011000e04ac28783a9090601046bc80b118de036c5ce810b03062b4c6448d6b09961194231800f0a520fba5cec9971a96157c64940db8022120c6bc80c301a2036a569cd9909de1bac37185111a621b3c352822f15a502c64cb80b11a952c0e4cb8d4b271e02c41cc4a19932e352c2059362875330dc1d48006932f4e2c008482580a215d41d840db99de17e423340118022352c06d8b9d080635aa008c0db0022300420484211ad64d446cc401181b6001c37185110de2143c28991291ad610146c884791b0e19bc0088d7907d21ecc6ae849b1049036e6c386f10dc619bc003812b0a22036a412c4c317751f4661b83a982663452058c03918dd004600386e30a221bc42878d870cde130c25b8bc0801312dc6c34007a69235ac1d4858d0012352c20680071b2200446bc84cb000602c46ce85f108d2003c00283ef223e0e7a058c0111af2001c6c893491ad6132c0048d4b0752000c5ee8cef016230dc157882518dd000e206858d0fb6439c3e887bd07de000c1cf4825816230dc0048d4b000e36440088d79269235ac26583a90aae10342c68039073e1edc3dd90f30fb245041f78bdd00e633bc666860101a209f417f8d310d4a08bc2dc40b18012352c0088d79269235ac1d4840d006e031c1cf87c10e9603a4637829d1a2900461d493491ad600246a5840d0a22143c1c9912d19de004461b8037018a4ddc1cf40118a22143c1c9912d19de001c6c883a90012352c2ab93491ad6103405880f3090611dc6ce8d870bda1a7c9c788bb0f7a1ffc30f829318dd001e0038d7908fa265c61b4007a69235ac0038011104a1edc1d480091a96155c2c683891316286461b84891b3a17c43ad856926c92866003800f000620943e0874b01ce05649a48d6b00e633340388c01075700ec87e4007904a1edc87983a9269235ac0048d4b081a16341f78007186e265c1d58d78932f00246a58037104a1f043a585110a1e0e4c896847b19de265c6ce4007a69235ac1d4858d0012352c20688250f6e43cc1f785570712262c23e8d791b0e118422f849b16063574003875b0ad220d602b9152904b0ea40048d4b0aae4d246b5840d10490eae1d480091a96155c9a48d6b081a262c22f83ab0f6e209689588ba87570ea40048d4b0aae4d246b5840d0b1a0e2487983ed085a357402b8ca122a6077c2b4875a801300246bc898b1b0e) (q (ReplayFast.packedGroup 6 0x29e43e087692652346400386e30de2367c338865f053e253a2ddc23118be105405380070dea1b8c28985e50bd6134e5d084471309044e243811288670f642dd40a787d6004424380a70866044e01881128867134c2198007090e05a423e8c631432061c3638489189e31dc53b851707be17c48d2828105120d7c17f8c4a943310cc269847d18c6001c243816918a6122453c8c770f7a17c43ff8a190c3a0cec30b4a198cba319a269c489045a088c2198007090e05a453c87b90e46134c6c78517143249c2269c7bd0ffe1f043b48007090e05a423e86e30de219c499484d31a4e28d467d44d3830e1b1c1af8517129e0a7c1498cb105fe3352219c007090e05a423e8d3f18ae12246a98d430be21974944829f19fd05a62a98168814f00441f58487000e10cc08980a702d3154462b41138066315a053c01107d610cc2438c57083600441f5843315a61f042438a670f6e315c3de87ff0fb2001c39c8489070a11f42778c4b18ee318c5e48c5f03c6032c2fc8bdd00e2134c00984670132025c053811303821ca463387510cba05a4147861c95a7121c5698a79081234ea569c433090e001c9958c56886711f42448031000e154c243843315a6354a219c031000e154c2198ad3a26629e2219c00714ce121c69f8cdd019617e414984d70ebe1e24134843319152b3e2c8875a94f3106c8a54a7798ae31dc6318c5f188e0e142a880330be227640f085910f6e1d6c2b78c4294cf299c2448487000e1b8c37885130cde315c63b8c5f18ce15440198071081e276432e87c1159e1ce4223809694cf122424380070aa600c486687650ffe1d9c3df936b14ce27646b08d07146a35ba533c5531aa634fc67f8a358be20a7c99947cd83a21c3c1be87cd23390fae008800718520fac51a8c230aa200cc20783d507361edc3e1842d104a3042522c1e30eb617e42f98c2b08f630fa51ac0070dc61bc42428c3f185e19bc32e847907d2126c615499791f2121461f8c2f0be2197490347d58cba30ba1f5cc29184a0fac3d98c2287d7001c61788f90aa200cc20783e107361ee439192f11835004604481a7035e00441f58c33185206343ea48f98ade30423eac413187e001c37186f1185e19bc32e88230fa91dde1ed87b31849146627a8a6688d3143c28983d9085a2e3a1f5c01108d20fac26785190826120437186f10cde1ddc28887d521b203f4411c4f514e51f562878bae8eef104c2878d7309962eba28cc46900220fac26784130902001c28c865d1ae6132c2878513173e10b43d98d588a33363c6bf84cb0a22143c25a8ba68a2f1f544118d8e899f14546b244cd8a22143c5cc8b9724ae13d407e8a66893f15bc64844618a52149468d43ad88c20eb42a5449d8ade322a1f5c4690022001c37185110de2144c33787771a76354c6a1865d1916127426583eb1a7e0f3c1ed88211a6e14f41e2449d991606d428886f10a1e23e4246912d19ba0b4c5a48433857e33fa1f5c56f03be19742a78389099634fc41083eb0bda481a218c5110a1e144c5c98b99172e10cc21885190a2e133c266849f093a44f23bbc6f100221b8c3378469000e265c3bb87d58cbe197468747778066154451087b90e461f543bb4997800e265c50cc56f1951265e0038d8f0066154451087b90e461bc4371866f0eee208e3338d1c8fab1544293856f1952123401985110a1e0e4c8968a210f7a1ffc30e8c7f0526310a3bbc425006615441c285110a1e1ddc6b78d8f14421edc87987d5091a0e4c8968cf703c61d6c5d783eb8a22144c1f58bbb09ea12dc53b80fd26e12086288850f26bd1f56288850f0a5217b4942935f1afd1dde019855114421ef43ff877709191f4e068827c8eef1544288850f072644b406984770bda150c29a86170c3a1a6c34f87d3052633cc3bb8ce68fa715446398c670eef0f849ae44698022001c6b38d950a9e11a43bb87d31a8e103c8a587b90e46360c32e92708fa7001c6ca86e30de212046ba866f1b0619741f4849b0fa31ecc6ad43e98a22143c2898bc117760fa45d4477788d2000400280331a8e12043d98d751b06356c2f8849b07b64ab2234c56f1939036e3618d2c816316642e140118112001c0d381af002230cc614818d082601c40588c3b08d21ddc3e8847f184615440198a210f6e1f0439c809902ca036c60f47d1986602240d381af031a30ac265850f146a059492d8c1f0d862b523bbc07108260a043bb87d9181a154c01884d70ece1cdc3df8099229605946118c1f08fe0ab461583a918311dde140875f181a135e2a9803103e511a60088c33185202240d381af031a02c461d8469183e08b460644698ac21b0c606822319d230521d4c4cb17b9036e36187d921e6104c1af80db1856132c9428bdd0b22306417f8c1481b71b0c2b086eb0a2206bc2878393225a11fc2ff8315184630bc8b381e50b321544019914b07c2196c2a485c30f7215a42f187230afd02c60388413000e15342c680b1185611fc611803322961edc3e087bb21e61ce48a083ef08d20ea2058c58d0712001c26592850fa643cc87387b7101a2f743928c19184615940588c1501b611a61188c0c81b7153487f869b0d4a307c17f82ad06bd02c630080070a9a1b8c378822b21fe1a6c3528c1f055a19dc31e4011800e122c2418011016201bc0f080db1b0635d46b38d470716) (ReplayFast.packedGroup 6 0x321c57d937319222cf465286c30b86178c2bf866719052cf61188c1295f7446463d445f8a5e031c0ee90f3006e15441c28a1916ba32442018afb18f61644039875b07de117c4c54afb807606d40d780790056087491580df02b20bfc07582a3190d2b3e4e983cf0f66322c53388f90a760384008846917b6310c6528b5d007210642f28c9124b208941178c7b190e29de03c913894cf23e42a0853f0a762864654854f14ce32343d9805713a6326464583cf0cba2b3c0708a77188631fc01c829323492b3e6548a670a22143c2978493006e44b48d2829518fd29de1c280110a5e2f6c621803d01a22d740ee8039005632441ce80790f6e2b3c63d4a678a22143c2f885f3192a44b463f4a35806a4d52135c0c72529078e3c481e30eb609ac2c592da943315a42b7856d11f320d464647778c5a0d823aec03501d116c68a085b0893b00e41f091f488d314bc00880070a1e120c2348c6317ae3224245848918be315c6358551081622ec3db87d907521274625449f80f2086a24ec9ab0a5d11a629786e30de21274140846909123444142829719d628d46964469893a001c2a9852f0022143c3ae8777191223e42348d3b00720e743dc87231a0e127c1408553050a0a5c2c28cdf1a4a196c90648f98502120c37186f10cee342c142829719c6483469344698eba1274003852f11f2274c265851508d235624e9c5110a264d0247cc2810a22144c1f38833135623e429e86e30de228624d5c1b50de24d9a47cc8f9050a0a5c66c48f999f60a2c66a478f857e2cf224ec8f90a5e001c2458553090606d4378849d1a7e322c16a8cff21be33742fc80cb057e09a43c5878f0f2e1d94100800103e1265e25a84c313a523e6003855325e51dde5f78bea8ebb122c297c011000e2f4c60687771876265c2978553132e2bec6118039073a1ee439187c10ed2158447c875d0bda29dc60a9179219a07c432d82210502459c60f4997879e26ac61187d58ac6440a3aec50f191230a41c4855303ba23e43db87b90eb61c8c2c88a77182914be61f89970a1e00445e98777187632246148389000e30342a981dd11f21f54611804314ce1d7429787230ffe30bc32e857f0c2e178c34d85c694ef154c47c859926021712533c50f00222f4c3bb8c3b191230a42c88c15148b01e404f47d5932e143c6448c290712154c0ee88f90072100c1cd87b70f821d6c3b4858b0b22305403c821d03e20a4c1528a6718311dde0088bd30a1e144c53b80070eee30340ee8a45000e154c5a488f9187e265c1c4875d0e4617943ea857e948b001c3bb8a4496bb143c289807b08012d262c6858f18524dcc60a47779356308c3bb8c2e9607154c93f4a45981a00445e98007148a308c57dc485186614546174a798a1e144c8944a458a1e144c5228a77a25230a2533c2ff183d29162a988f9007210341cd87b90e462d724cbc5110a1e17c42f98c2b26ae306241ccb491175204e2c6875a8f2707842a692d68a4309ec18a437985c604d43a7837886cf041c05041ef819617e43c9401180224d440f78c2f03de148400880070dd61b8c3788367187e19bc32e881318661b24214869f176d204e9b98c150b1e078447c854d0722204c23c877718560e2c4cb48138a22143c6118493070a1c9489687b7148a30621b3c01103de001c290836708f630ac1c59373182a163c115854d090a308c53b872486cf07bc28a8c3283df14841b3801126e6001c6238a7918d620e462b848118c6319c0f7848b18ed07be2a6865d0be207bc4098b029073319c5338c77006610a42c7822b00de15341f0883907362bec3db87c105e21f6439c839f0132312c27c8bdd0906318a53cd373188e163c115854d090e315c019842718ce0f8453c4b49a40245e2581c69f0c2d2b561f0927124020e6a53cc39b14ef29dc3dd4a67870a07bc8a387248a430d9c63943eb8be218721b3c011000e0fac1b38521187629e453393791af529e62b78ca494cf143c28981dd0aa64dcc5338ad514f2162c1fc4ad5a6e6299c018855324e52b4e011810a94f30e2c876875b210e17e42f882f119e60e7c6cf49ab93560f546124a77a282305a290c01107d60d9c003858f26e6299c2a98c170062154c56a436780224dcc1f58c1526e600c45338ccf000e0d9c53c8ad3199229dc2a985e509fe148456ac8170ed24cba569c0070aa64dcc287851307f214342c584870d3632e466283e1107129e621484271992121c65c4a778062154c287851314ed0d9e018855326e6143c289815914f20564018937301121bac0d381af03220c4c65a8ad30ece45641b3828b19a20e7c6564ad38e6e4dcc287851307f601b404c8487084e32e253cc187199210a453bca770ece1d8c39b9141013201b4200858b182d29de0188553265d299e1188223199d28d63008a198cee459a1f5d351002105a6068810a822710b441240a7a4020e72008c01107d6001c05381691432044c51a841514ce121c53b8c570bca496253bca190b1a044c003854d08fa077499783890ebe1d9c3df89d91a7e354c24e85f10eb5299e008848907d528d60898a1918be122423e8d61000e15346b785f1000e341c32f829f2519286650c803118e528660038a190f821da466b8c729433001c2438d4f0aa229e22ddc551265505a6053801107d616ec0898489090e001c6a7816918e6))))) (q (q (q (ReplayFast.packedGroup 6 0xcf4517527188e22f021c9c393071e12a2935d30f255d496e37086ef0ced22c645788b10a912b4625f84b315a1496609284aea4af11b48b852139db649d46d7520d88da12a2903c11d2451480649a8443126110a62148e2ca3eb01f410d51d1a3a20ba417289b0a3a326dc1738a8ea39f031c21751b98a1246da49fc441127d20be417866aa34b0bfc10c4aeb888e113c575518f811e28c28c0c023003e02fa395c6e10dde19ba1b4c3690e55457602b843aa2670f447a0512f868e0d4413e512d83520b4a165c10f0595128632084a0a2570d54366511b8072452a884d0f5025143fe26084c316c943e617182dd1515435686a8e171c1210347064d4b8e1e352a873c12705a9436600f806aa10f0d3436741ff8aea07fa7a8c4c319e53ce685a8e53081e425a690c0d91a410d960e1833706c91f9e3f387aa832f00c489892e882df0bfc15b416d82da065c0b74d9d806a43326ccc2a916912f0e51284b7178536465018b6305d22e226c3c2ff06b935e64a882db128935ae0c483609abb35746b5890505b6241a6b5c2e105ce250a6aec95b129e0b6448a4d4f9696253c57c82e113ad2d2e5a582e705b627a25a5cb4b05b228925bdc9fd05ce2dea5fac2ad17e9352e0e491d0995701dc6554d31807e01aa693c1570629329e6538f511e86102c7af498d8986244a4c2c98d08822612690c30104f9346e3a6879510560b2c09a82950cd53456321810f2279310600a8c40937b12d44de4cf3937e12dc5684cab82ea026a3e4c04119551dbe3b787c90acd33c634f8acc993f005c64f4cef957e0ba45574cd985be26ca668c3050439333e25f89b88b532a642d48a92999b034413d4cbf8312028265cd0f5021532d628580a0995b197c8604cab830643e206bc0d708ed32a608182ba994f329c79f84111e75329e20684231e9932960a58310955b32941988319155932965538325156932865668aab063e2ac264fc01d00d5326602b83c8992b4c1c1cd41ef871607ba56ac55115a91d062fc87409927166c1ff4c918a9e4cca5c9c1cd172520562f7881487d300c41f4449d8aa2127225cc4b9239d3236153912e99170a4c9a54c178a9a305a643c035194d2e5e22a8b9682d713d40b54c8380624cba1d3c035074d14fe2b0853e93b300cc4ec453786de14da63fc56f25e131ee0178cf0944300cc5104c798a9a4b7a637c55722b9304e2a68c12988f08a49414c158abe3052105c22b0415048e09182d498870d3c9244c37838646e2392c3850e491fde0ee87f6985f1c548c0419b8a1e066a60ac039073530461ec83df1e7130060f381e517df0d645f5c36117b7052c18a4bd3808645a25a4c55f1691082e037858f04152f3e26c83fe9797195c9094bc9850a31e25d4c50717510b2e32182ca975311ac5e04975975225d25e0c14d09d10f1e02d83c6977706a40d0818c97531154229844313192e862bb83c8973b01640dd497f88961154221897e97331154229844b13092e5e2278459170d2e565ca8e95051639925cac2a3051a3c425c9c37722360912131cbd91a26332c676822105e60afc1314815902a2fa25c7d1e904f9282e32d92cb0986282a3edc40b09960ea428187e90fb52e362eb854889c3020c27083fe969300e49be4b3d80f2087257dc6e10dd21b22567c7110cdd299e0ea838294cb18cc296416b828607140b54a63880e10b45d049ab88f2360a474c5f304d1198e1548295189517d62798a128a33126c4c544cd8a22143c230c5ff08ed117e063929e8863180431e442f806a44240f843e98462309a1d3c29d03e102b60568c9881cf10b440140ad88be0f6c1d380ad191610c42888513002214bc5ed848114f23254648849b085a2e32056c3a708be0f6c50c86e30de2154453180ad0a5e310c0ee80e7192a11f42418c9d0cde299c26640e7870e126c1ce87b70f861f64230875b0be217e465489ab18fd02b65318551074e117c1ed8bcb070e28642888513073a1edc3e087bd0f721f0c3ec874b0ffe1f9439183e9193a2b3c28c8c950936119c23288e9171a0ecc2fa8681015a013c53283db01ce449c3318143038a067421787fa8a3314442878393225a11ec28c4acf8a22143c06380c5192a4d5c63f4a65874e117c1ed8a190a22144c261857f096e11145c643e988be0f6c1d385110a1e0fa45ca84f117050fa622f83db0aa21444287849b192a0e4c8968c7f018a12dc8c7829118850e9e22f83a707d20f9a531c0391885146663f8c9f19510fa628c8c9108be1b8c3788515193a12143378a6708f22bec1f4451988be0e1c1d38a1926e631ec0f08a7917b600445679351194a15342c783e7090a11e46548c95018e126c2f8927708cd10c622f83db01c21b8c28881a7035e1bc42878b3d193a10c46488a7917b606340b08a6314ca12d4279851924d629a259ec45f07b61b8c28886f1090a19bc5338b9708f22bee24d8c948863117c5e58c9d08622bec654443187b61b8c378860f0cba19bc2184afb890a2b3e28a8c9c94cf32a432e8c9888bf117c64649d3a5b207c247cc035195514fe36185c288bf310c28887b319163264567852f0aa223e429f850f08be44b463f82910939117e567852f192a031c50c87b3191632644e983cf0aa200dc1ce87b90e461eec8a087c10ed21d2c3db805714ce23e42a0853f0a7614c422f8bdb1956) (ReplayFast.packedGroup 6 0x194c0d481250a920fdc2765421895612a40d886ef087d12c60d884b0a397055c8e5468f8d1e1a4c2a4541f8baa1dc2a0ec55d0d460a9488f541b8b2a165c27254198b2e1522a0bc3e5256950562f386f88faf06245e947cf8fae1f3aa09c5d528231c5c2f5540f80f6453a3f2c7e5100d503603c914ea363163c8d85169808245a2a05c07b0082027aa04c07b013d501e2f9829304cd501603d802aa80701e4015540180ea01ec3b840d381a600aa8b4c18322d117e62fc8268a6e316341f751458baa451491d5235a6e248d42238b80a7ff4c9c96e8770a7fb0dc432686f89863021461853fb8036009404f4e379c5a38dc1ea8e48a31f02448c7528d8aba4a32303c6070c061be22fec5fd0bf61be292ac1cd0e1249541be53f98d1a0c52687c1cd06360dea686cd0f1a1a06ea3a7c11105d21d3a9fbc6490c8e15229fac59916794fce38c93c48c471c5c8d086470c4619c29f8c64b0cdd4fbe1da8845036210fa3a7c1370e9e1dca250c111097a1282921d24304ad4fb638886c8a7d70ba43b953e9991e253a9f3cbe3083633f29f2c623159d4f8e7ef904705263c8a9f0c18d011203b23f4c7e90a052ef61a48bbca7bf15e437c4461892e118424753dd839a0dea94ec035253946ee0e691bb0181016602c8438a7b70cb419d8b66a7b3180413f53d78a6214ec2e153d584523cca02cc3cb00b21dc2418ca8d10622a629e9c59f07f14f161a78a66932b142c368496b8d164f144b5825513294f4637486dd0bd526563458995089a260a9e7d1251082443a9e6c6390da14f161ba86e90dba17ac12b40ad815a001a22fc55f08bd326e64d81ea96fb1c2c3808b7c949f293c81283d1205932362aa8c8ca12f157c84b539f8b4e4e7a9ccc68d27314ab632792ac85970b84165520d8c9e4832641c559190549c63479270a3731a2c8dc50e78cae439a918c34d24610eb61c383ac8fbf031c3ef4f5185661b0c15b4cf38d8e1b0415d49bd99e63d444de4e439c8610649e253cba79610642108e08a797409c20d8e16a79308c477b4baf880e407a411c823175d33be8458ceea78f00ec8b453c5880e10847154deb9bd608c41158efa9bd737ac1128dc2a76b2b0c2228ac8a1174f149da4fd59ec63f547294e439c86102420d908a9c8738cc2018e42a78b08cc114822f1b754ed69da8dc1044a37a29dac23127694f0e83783df20ad2e8602b8ba0a7830ed45e553bf9e66388c1118fc08fd31fa43dd531b8abe00e498d53bd8806371a9d7d3af044208b46f553b38be23ada8e1d1c327654ee69dc93b696d727d425b8b6aa77708947d953b99dee08ac6df53b79e52385c1118fb4a76b08ac1198ef8a387470c77f822b1b914ece7e78e4b04463d6a9d8c421080e38f225cc1c909714b4603992d0a75f3bec1138dc2a33f387c79782231f7931d68cf8c74a75b10945a453ab8ac649da9d4c5532185425e2ab85511ec52f762a985590abe425a4eac35113a9000e0018bdca23f17c430f43eda23e0fb29d3c6370c5246529c2d3851711279616f89e49fab088c7ea51c3844a470a9d2cf431f8a088482e53a3844241c29d0c55903e14e7e2ab8f44a73b3eac1128f1ca73717945c34a5394a629645578327169d2aa693589b694a7294c199831d1551294e518831b14a52cbe1708b2e99b349ac66c89bea7330d2c1895397a0c241bc8388e1f07d23cba80ed04f04623c9a527c3df07b240724d2c9a5149d4e5656584c313754e4e71182311e6533be7128fc304463cd24d2c2e9134926e667789b8a4ff157c93f5391895e28129c7c2df05d2278a9c6c355020e0aea9c5c56f25014e264df84c1157d4abe3178672832f088c0cb5185a32e4abc8c24f5784463d5a9c2c4c31405333e2618ccea7074e0c20b840520a94e0e833840320b14dfe06e8492949f293c16e89aca45348a4286535d82a24d72939c5610861495e92b9272a6fb24744b8537b835206c40438116a6ef0144100491f820e064a421c6fd0986210a48ec91d123e0cac4af43938726281248ec31f066e2472581c3df160549563d39254a6eb3a7c7ec82911e3525b64b6844d12cd48b6916896fa6ea25bc1738908a6eb0b8c1728914a45b253c4a282e9120935e69168d7912dd48b691682e505be250a916d22d129d4dc691a897f12e54da6136912d06212dbe22c844f16dd441601d806a92b7256c88282e905c225424adc96f122a0b744ad52758dde49d45c64aef896e2bba4c9c12b13254d9e069848ca6cb21041cf848e86831a941a051c18dd21b848e0536387aa4c7a4d2c9a705be26929afce65006236ba476c8ed0982220a762c039006a3b125e1c31f14a5286e5e184c3096a286a9aec47309d94d66300827aa6ab048c93052599392009a5bdcb7b16190e4e1c99258a6970b9459d4afb8c6a2bea9a4c07700ea06ea99ec59d04354cce04081baa25718e4895532f9d6a101475d532b803a0f22994c4fb09e62c62993c59d04314c362d585ad163d49c628392709a37043c3218d1aa60320cc1f352f185b22a7296fc4552401178629e85430bc120be321882ea5b70b8c4a752d78a0a1fd2516ca2d14520c745464a2d865e0c6451652cb8c7a432a957c15304354ab623684aca52b06a418a52898082042a941c1e705a149de2c985c4a4eb0ed49064b8d8bb62e32139c273062149ce1c98548945f)) (q (ReplayFast.packedGroup 6 0x14661b883731506096c542443382b60574002836f06da2fa42f780ed2562336c65b82f32552347a0adc00518aa1bb40d6837106e610cc28c8d1f17d203b40c192b10e4232dc11282051a9a28e40ad8cc71a8a13ac27a8ae282bb0a040028c5517b20d8c1b8837306da186466d878b150a2a740ae8be901da4ac40708cb705e60bd411f8d1f0562060c6a88a2b0aba17cc0e181ed02ce1d7c3a887890e520324134415d8502315401881eb0ebe1e340ae800b0f1616ec5ec415d8ebe1e2462a803126260db41b8878b153a227c1b98a850c32336c140800517b2077c1b182690a9623a429185270d0617dc057804d1aa233f46a4870d196e0bcc0ae8d1f05623082386cc5500620dbc8bd92ab1a72328c6a6415d8ec21c8c3b2879905ea09040ae8bc90b0204bc386913c82bb1c2498786db253a0574396478b8c32336c9a68bd88c330a040028c5517b2077c1b7837106e60db495b85ef1a7a00c41c5878b18420aac98282af19fa347c2f685431aa208642ae81eb196e1d7c3b287ff0f22186499b8a888c330c7c16f86188f230a041b8836d153a0c7418f8a2b0c3203ec98789b28f170dc41b792b71a7a31542f7828106da031c9858cfd0f1649ac94e881b02be4bb46a8478b86e20a043ae836d153a001437286f30ce20ab43178d1f063e2a923aec37106de4adc69e838b18aa2f642f780312626031c0ef837306da07ac3af87670a961d240fa8a8919fa0b743ae400598aa2f640ef836f06e20dcc002878b184203b401a93130a322a1c45181f50f220a040f5875f0a9603140638cdb256e34f23c8c78b01da14646108c5506de2a3414893388f17001462a836f06e21c843c59215151a11a466d478b800a0dbc390836d154e06cc0d28cfd05ba2e444da472197b214642f7934d19b500161b78371153614642f780ed000a336a28ccc55011208c487592ab1a990016002837106de2a6c2198d1f18aa2f6428c8281056209946a8878b19161e5c00085bb840215bc6a4451986e20dbc62a8af108d30a1467e400586e20dbc54d84331a3e11a466d800519f911a6061836f06e24adc13b82ab1a7a031c610400598aa00141b78371018a0a146108af1056235442ae8791280d10ce62a822f044235349558cb6872f17dc89e41e38ab20e5c64141e195422ac416f8aca837f15bc2c1415b97d245a4076413186ea3362073c41b082e394206dc58f0b71028e2b782bf0b0a20043c687890402002c134404b809631aa027c1e100de152a025c0db1a8e1f440038553009e028c289804b079e039c22693b48097001c02580db1a8e29e46b380a30faa364c2198c26809f013c2f18131000e039e02580db1a8e29e46b380a31432160c400880b0f861da486680010f66039c6ad41318096036c6a386f50dc60f3c3ea85ea81b7157c01c804b0146143c2898007219a1d9c3df8131073644a42018d6680972ff406d8d470f66356c0258d6726a2364c64187610e4631e4003404b8096013e2a9800680972ff403880db1a8e1ecc6ad803101460774866801103c63654a1b80a3006243343b287ff0ece1d24038838703ba2f34a1a82a90e424a7c075861f251a013c02581bf02b61ca43f7884283c71d9c3d98d5b070e1464a1a872100a202b206dcbfd0062028c2af90cd0ece1efc4ec8d670e4a4d446c940a381b6356c41a853b0146359c5ae937317fa088c66440a383c6036c6ad8007106a15a429e8d831866028c6a3855f0072100c64e85bb15aa0a043dc865b0e46160c2f28d9308d2459c1518d2c81b730cc0518d470072078c00380ad00a233ac664822501b6364c634880299d702b402880071866028c6a3803926e6200e6b38403085a16ec8a888029867028c6a3853f87be001a051c0a31b060f5c3e840a38146364c118822517fa50346644519891630ca051c1e308fe35d41c581dd01462ff40188223045a332469693730b3214fc6b385e3000e02b400880710aa628642c19435100233ac2a540a383c611fc6ba848b0086360c05186c3270e20d428c8d5a8147069c0d78d2d031e088405180791991078e6ca81e3199208941118d9317fa475414f8d1087db100c1f68c14a3ab143c6448d67193a351c3ea8d950dc61bc428983e51ab6001c6c1866f085a19744c78ba2993b1444289840326360f3c1e893411ab5078e6ca855d26e6359ca1d80350552078c5fe8071193a351c8ea89d8993b0aa401a94350aba077496693731ace0e242a58c9d19d701443e841e39b2a50ec154943528724dcc6b38389286e157403c943f19d65104a1e81e2a8830aa401a855d259950fe03c82a9006a4dcc6b38389286e15740ee82ff043a162ca1e875b259950f650c8006a87750e4619801114ee2ff2a1ccd950aba34b411682a5045e2ff46c9923f047a32740038a192872344432f90e1250150e61e783df0faa351a06dc2250442036c6c95435818e0314a1a54378be617c4a1acceb26d635d2a19c039006e396aa18c5a70bd550be27f81c5241d50b631886250a9150ae1b985dd0df150a6158813c82a305540a8540580765012598c64b0e3219da4fdc7430181279e4fd82e905be279a4fdc9fb05c22cc2258c4b1087d0fc6347854907e213aaa13c1570d2e0c42a12c1d70705508e2b085eaa8330e442b09418a7df1b8436f93ee82a30544015525188d6483492884ab0dce) (ReplayFast.packedGroup 6 0x4aac661822317ee056e0c180a080931bcc372867306e20db40818130801b00345fb8c6502b636249558cc3044601220adcc65001a2fdc1188048801b0034024c259036606dc0d281ad06e20db4686813d056e18cc098400da562330c6328259000600145ec81b3036e06940d68371044a36246638d81056e11fc98a8c971ae2358c68684cb080a1e3a001c39502b600340018bf701da0ac404c400380063624006815b0d86012414092a08093319400181f51b1100360ad8c65001a339401c855f00063624694804903f207ec11682f30e8211ec6b8404998ca00346728d29000636240ad80390abe0e541b98bf701da48fc66182f3044201220fccd8118ca0034672828b045a4eb20adcc651b1a07e40ad41fba556330a0fcc0031b1236340068ce5052607d69558cc300df088c037415b98ca003467282930072157c0018d89072a2fdc076815b1a52331c8b48d811ac64b1c205933e82b7000c6c48373247e330c0068ce50be60a4c01c855f04421fb4179875f0eca1d0487687ff1ae245ac6b18597190a4bfc6c0412f85e62a3204cc36f06da4aa2026c6c7254100361b78371001a3634026828105524854616404da57200341ca836f06e2013490a8492809b0e542f7804d055634a4116806f88362d22026d2b9001a0e54249400d872a17bc2af836f06e2183c1cf8601185a09e46be82ad11f234a2001c39506de0dc41d68d8d000633942f7860118ca109c13c823105022d22001cc65001a02240018cc30aae0e5401c822501da01340f987650f4a01bc0ac8183030a34a46c082f3068101be0018cc3044a155c01c804d03e61d8c8a0800d01120e5407683ad1b1a01bc20c80da80df089434d806f1a520bcc024406f86de0db4416404d801a02241ca80ed0006330c1128039075a36342ab836f06da0a041458d2903064b141ad8d810d36433421191b0801b000c661858f0aae0e145ec8bf7084e00cc115806f18ca00340ac92a50e621cdc876876717a2082c0ad81f2801b000c6618bf718ca0134694806f045600cc213858f0aae0e145ec81b3036e0d8c0d281ad025e43b45e8820b05ea0bdc120815b22b246cc3b387370132343415f800c82b7077c12f825d0eb607e42a5412f86de0db43af880d03e6036c140869b06b50136623828b21da1d7c8ac40138d360d62001c00300664ac45fb4003800634a41b9836f25ba358c20683ad1b1a155c00992b117ee319403882330b1a0a2c8ac91b30ece1cdc04c832b0093120c3a08d708027000c694837306de4b746b18c2d051a4ac4206855717ee08cc038815f01321cdc3b381f318c9000e1b9836f25ba358c20683ad1b1a155c1c28bd903be0dc49588bf7006601c40018c2d018a004c25086c51b02058451d8a4b13b207d48ad4013875a36341b9836f25ba358c5ec92b117ee000c6168013062e06cc0db8363034a06b40ac818d0d8a343415f84bb009208c46324049850e0afc0628071006610342c68557070a077c04c87310e6a1ce43c490f30eb6152c3a38799102e09941f78b5b0d0217dc026804901ca31bc0a285cf025e056c89e401386e60dbc96e8003185a03149588bf7062e358c20683ad1b1a2f6423386c5002607ec0fc84ba80270dcc1b792dd1ac601c4019840d0aae0e145ec81df00261f048a544bb89de0dbc1b8837306da2b7c5728ae10cfe074490744a186de0db41ae4467985a2fdc5ec81a5035a0dc41b9818d1b02058451d81f71495000e6b183ad1b1a12ec6c084831ae2132c00143ad8aae0e141b7837106e62a1466192dd1ac6163420692b117ee00cc39280710f6e1f043de90f30e961ffc1f78b5b145630b41d68281052a0a9c6728d2904f2150c8d243ad8fb216345ec81df06c623a467292b91ae217c40638467223e13441d6875b0c3a03a432084a10d3a15c43f148e98f12077c2f980c50eb6152c0fd88e894571da4632836f06e24564140829314552a1620c8c6506de0dc41128b49050228e61548293185a28ae90a8ce49443096c7ec49b58a2247b2451d1e904fd227e24b8bcf092521fe2ae8d089087157c51040d3807a034a40dc1a9062109ce3488272902b1a348b148038e32299a3fdc14d237214240c7940b03211fbe10b807d26651f4632686768ebb1d7472b84191c691e5e43f887d00551e463c892db14211e4617282e9139d17e620f841d1c65032e06585f88f17102420d8f3a8ebb106c210909a8eaf165c1ff475193ea2cb416c8b088e5b20545ea4729a21206ea390c5450a721722386c70d1c12100c706470d8836102480f46199b9e08846fb40e78832039a2ddc2331b7d15ce2b98acd063e2aaa2b9c33506362d62098c131155114662af8553204911a621084191c5910ce20490b4872f4ec47258409215d0bb656c8ad70b5e2f1a137c531079509a65588acb05d226ea130c1e5049907ae32682d282bb09bc16740c99bd63f147a182231c65003601881eb0ebe43b4105823f0b1e15643b191410f121e343b481df032e4d140e086ff01920804006804d072e1d5a064c5270ae609a43fd80c90339056e38186fd05d9001662a8371000a056c0ae8433262600c42348c2104c2336c97782a90eba2a2a130cbd906e20a4428c8261151511a662a843300624c4c0ad815d000a2f641b78371242a336c28c826108d22a2a130c1df04c2096c0fa889b1935))) (q (q (ReplayFast.packedGroup 6 0x2b9442e838d10d6077c221886295cb0e341e78ae490bb114c1c6c38d10b919c638b867095f31c449574af38dd21b32578c64d05a92b9622a885c8a3b1c0428e4ae3868a299a570c34704ad2b7e86d8e1295bb1b9c36648eb863a0dea473ce1b081638723f8c701066a46743f8922490bb2174223845911ce077c4754adb85ce1d344158135054e19aa56cc34515092b5e7d182931fa52aae30986a695531c6c9e24aa787c6420a552c62d0a592a8608182b2953b18cc15a4a9b81fa2a560e9818b035204f2353cf2b1f6e088c70c420d8cfa1c0c353407180e2088c2c8820c951b08c479743a98072157c1d44a8b846238421d4c40b15e60ea2544c2b106c12a1e32682d0950b052c1864a8387a20f7c84e4a3b87b2423a51cc55f24950bd617a9085081238b2515c6c10b91206e13682d1059e1b9c40d4a1588064c6a1c8c64d26590e3e2ba9376871b0e341c783e683bf0e3c1c889c2809b077c02649fd833e0e0a4f4cf611e260a2479249d9835206840c749cd8da641dc7df82251e611b4e4e686d31ebd2736110822f1fa1270e2ea8438927f4d6c42080d9220123a60ea834f031d05be0b782ba918315842e2489f913e0a94026489f913e39b41478e5a913f0a341538f188d7b1af435986f8913712fc26189cc90ff0b54416c5790cae3202413c6b5270d205e6cb842717fd1f8e18f927c8fa315e43258c8088c714a423147a58baa2e822c9c5930b2a1be209bc4c3021e0b8409b47318abe1cc23c7c29f052e41ca3adc597113e1584a0c86270b911d2e35686b3092d16ce29992f889b313642d982dd05b22c323a0c29d04b91cde03e807f0b49097e05b825e8e6b2f7484b8f430a9a3d02398c03925c11a76227894c8d033d6432f8f5c8bef32b485f45cf8e321f422d9c9d705ae27f22d1c46f092515c638a8b7889b32be44f482e31665134645d856f260d12ee2bc864b0799128620d80330735119e0f28057071e00eca01441583064a221fac419080e42221f7c50d09b2124a1e0d35d0a19025e0388096875b2bac49f4363883636fa1adc5510ade32521a0cf270cba3caa17ac403083638f212fc3f50ee109762af92f284b3111c50a40a38be60a24051421f8d2a0c520fdc56f21c907e68c7893083eb02142d1821a83db137c9e941df85260a941548e8a809b013414882a31fe10136760828b1d3901262ea83c1087d004e38c9424801b085c05b93fe800701346c080031b1231940248d2900262fdc9588cc3044a1564006836f06da10740fc8183185a00d41ac869b25c6036a026c01317ee0124694818903f1004e1b6837318ca000c6c48231009a0dbc00680491a52087c2ac87632282095c2f180130b650136632800319063622001cc65009234a400692f71b1a07ec001804d1b0200340fa8a92809b0124694800d0099000e0248d29001a000c0268d80800736340fd855d2556330c0068bd903be0dbc1b884ef000607d4546889b151613c410481f7152a07b4910875f23c233920fac4ef1b1a07ec2ae80491a5209640fa8c2d092210bc95c80c519c9000e00684ef2556330c00180050dda06b41b98a83044613c45fb8adb008650242754259809234a4006836f06da270a10fc36f06e6163c2c68cc325ba358a0fdc00d06de0dc451c41f9801a0db41b7804906ae34a2024c003000a06940d6831703f230b4024820b03f6058c2428d80841712140c741fb83f600341b7836d147e290418d915483f707e461682a318c901260fc8c2d001a0dbc1b883731b1a0a9c63280350aba07ec0f8875f0eca1da43ff820b1b121a846468b0511822bf456e8d712572339406285f305e60122105c1f9185a36341538c65006a15740fd820b03e21d9c3a4800d000600141b7836d2662330c110821f0d46360423c8d7122260cdc1958afe843f003454c41fb98ca07e46168d8d054e0c5c00180050dda1b9434d86cd03f611e46b8420b83f230b418b800d06de06940d6836d25462fda0fcc003000a121c1b7800d06e2485467281f91b1a0a3c18b86ed0dca06940d6836d1b021b343518b0516220bcc18e8cc3148e4ac40c841f98006122c0024049843e330a006c281001a339495c8d7103f236041058d2904b230b41578c651b1a50742ae88270ed201240f6425998ca003467292b91ae207e46c0820b1a52058c0638281006a03ac3a38765009249ea105c00d19ca4ae40fc82ad055612420fcc00d19ca4ae46b88281036606dc0d281ad03f236342f8820b1a520aac6328c2d1a1a157401a81f10eca1ffc6488d84841707e46c6800d19ca4ae46b88281000600141058d890d42121c6168c6503f717c40fd420b83f209641058003000a158c0068ce506de0dc42e48543268e09fa12cc1f91b1a003467292b91ae2000c0028bf7090e30b40178c7b0e8e1d9443f8c64841736340068ce5257235c40018005090e30b42f8869b050231940fdc55d006a4aca006c00d18c907e60018485000900360068d290502000c002836f06e601240fc8cc325564b7410c92b11b12358c2c58bf70ab2105401891b318fa1a846c084851b1907e60068d2900922f640d9836f036e06940d6837105e62a6c15f8d0c809308bc11081fb1b1100360d981b7034a06b4632800d056234340fc8d89009208c41128bf72562330a0fccc65034a06b40d981b7001a3434158804903eb) (ReplayFast.packedGroup 6 0xc340a281cd04c202a41b581e711322a8454e8873115e1c24174837d0f6206740878111113a4494454430d826a071c18c831b00261fe4389813f1156466c31c8898838f0ae40e3844f11b90ae60e3813510a6216a09ac7f904aa079c0f28013232e04d446c88cf11420cb454e88b6826b079c0f28013232e04d443b81c7119e2a8418641c784aa1fe209ac7070572079c0f28013232e21643fc8135038e230a15cc13f03ce0794009919705d248f446741c783ce07940099197224a2354320811109861c4c09f81c7116e4f1446792550c1e0ae20e3c4c3038e079c0f28013232e2b6c3d6837d04aa233a09ac4c303ce0794009919710b2071c3fc82e104aa233c1be87ad1a3604d445b47f9827e004c91e820c861b22dc19688a085ef238437e88c4858f464c43c4241919e0504447413f827e079c0f28013232e22245bc8012838b067408682ce827f0c3444381c503ce079400991971142050409f80250036214404d823f110209044388dfc84830984120885101520dac17b87f9113a0b1c387825511491fe6130836b03ce44944548255114a1c3c91c86fd0f521fe445748818036009404d8851110e3764438c08f114d0c36186813e840f081c42c482f88b2235a103c1e703ca004c8cb8206861b079c0f28013232e0984165c20510b2081e22788d2827f081c09f8255047f214422c88ac840f081c09f81e703ca004c8cb8261114a221c4288bf7028202a491c916f0f510836130823d04ad081e09f81e703ca004c8cb88a0827f079c0f28013232e04fc1068207119d08360f381e50026465c42c845904aa235a09fc0250036026c103813f03ce07941938f6d1f4237a4046885b11ee215c15f825b17222152103c01b004a026c0f381e50026465c5fb8de9027e02340f7c09510bd04fe448844f109d004e1068013004a0794390914f19dd004e09f820d0026079c0f28335067e2fa4542888e827f083400981e703ca238c09f831b0666236c5428896827f0834130801311c6079c0f2882f040a236c18682cb029604fc4668897038607bc45f82d7047e1ec41bb41ef83ce0984106882f040a081c15a863303ce0ad415988db09060a0416588cd0026238c13081db12020b7c2458fd91e363df4808900b03ee157c0f7482f8026238c0f381e51eda3e847d482bf119a1bf48c9890105d2221218fc8c30dfa236211fc26106d6079c0f282d71fb23df47d482c5047e0672164c2c90339083600981e7114a22cc18f8871110e30dc3d887ab0eaa2064417889905660ad4070860f041a22ac0ab88a123321404453482f80262294459831f10e2221c61b87ab1032079c865882f0c1e2a1c106889d115622040ab88a090e321c4450801311660c7c45281e7174222644178881150e2272440c2d7144121c60f381e515090c7e45281e703ca0c7c19b830d0296221a417c54703ce14e414092ca863f0c7c45247f98c821fe237ec1e7150d0b2e0f381e5061e0c34373912c802709840f385390a8a079447b82cb0026095446486fd15b2230c2e1889d0b560ca41028fc28dfb0b2c00988f704aa222c29c80250a8a079400d85c30136227419f8cee80270b2c0f3825500262a7455082b3056a0384307887110d2220447e81c7021e0b8426186fd105d21c60f3801305662a740838aa104aa0b2c29c80250a8a079400d85c3013630cc677833f10e2470a009c2550026315445e401384aa151c0f380290a7200942a281e50036432c31e87190026299c1c1810b033e0c342e1809b116a33bc9ba82d910e5315622c8854859721bc47b88cd18aa151c0f3853904aa23fc1658aa10c7a432c45f48f783ce1e5616882cf0dbe1e0e0d08382859722140e38c5512020984054878311b60b2c45947838e0a09842e6836b03ce0794187830d0cf604fc68a42cb910a315448082e1038e1c14130820522c21e0c3ca82cb04b622fc47b813498ab079c01481e500361c640098a9d14ce0e0c5438885117e225c085819f119a038c18682d9116a3a7a616c88d011a2162550c1e715412a760f38a9c90e321c4261889491ef221426189009113222447b88a10672223247bc3210646221a444c899116e0c9c44448b5916a226445b8329117d22d645a83250676228245ac8b30642236a429c31b10a11f8e73582871e2d09864298c2d04c2111c128886884c3098412888f6858f0bdc16282c7227903e63f180f91169311e9fc8356985b214c1308459185930ce22c8850985b11144304c21820e06325fec47709212f6e0f381e517b50c7e18f88a097ef2fdc443831d11412fde18d833311192fa645288e30652233a5eec1b1049922d6433815710b1098605e85df04c1214e45a844f10a52f3e1118fa8979b41e479882931fd92f2634586cc9743079c08382b2841b13e41064b9183ce14e42a281e5056a095478d8fa90c7208942e190188573041c15c486383ce3a241498e5c82af055c4314b798c72079c15a49fd83ce07941a5919690571764126466b8dce1b7c1a189fd062104d6321810f0e9a1e544158135059619ac070926696bb0d4c8b14b5b8916120485d4b4986220c342d0849e96673f8c7f3865d1fbd2c362b785530b092bf622c844d12652b960d181ab243521ae286846090c7079c0f28697062921760ef81b1016e02ec069813c88874fbc423438d9e4641141128fae83bf)) (q (ReplayFast.packedGroup 6 0x7de29c85450b8618f40a18369047e09840f381db05f62274450884b1166096c10486110c2a3c246fd8f711fca07dc9348c82828b004c13085cd047e050c0a2863d004a006c04d870b022a0d1c18f8245114230b43218dbe848b0da413081e703b60814104889d1096221c0e7825b02823c246fd8f71048a00c42ae81f70d064b9218fc1e703ca3f9c353889d04b6228208ac0250036026c31e814306d20a0400985390a8a170c1af82f1022a3cac8288e1917a2455c64141158502004c1af82f10a7215142e180250036026c11f814305f6045444e42fb8c86214a164c2a91d11091613080a900260c5c1b582fb0f421e7c3d18785048a0b2436d423f857a050c11f863d04c2151c0f385390a8a15040f286fd11620da416882cf040a1b9c0d48315063d050e11f854703ce14e42a2854103ca050c15e8a8705a20b3c47e86e703520c5418f88b127f619f20a1c23f002614e401285450036050c16c82e3118a22743c0831f068a0d1c04d85c30c251e060a182d9113a2324095863d0502004c13081e703ca081433e88650f920a241508e7a828708fc31e814311e209842a381e70a7215142a081e5119622c412d820510ca0a7c77a467d828a18f4009831704c20814309916110ca169c3c0829f107d15f646582d711c1050e2be879d022b08fc1308145015218f4009836b047a095c45788ad114222ac1c085cd068a0d1c44388b30382050c37f867d022a4fc4454479d828a098411e801304ae0e043ce8ae311ae21dc034845711a11e76130823d04ae05140098539004a151400d809b0c26170c1a3882e8c27079c0f28613053e0a246de8ef504563c5a309c63d10ca184c111868584563d9a309c63d03ce21b4702457d847e051431e8261047a004c29c80250a8a006c18f861304ae213443c8345068e15f404d85c31cad184e0a281e7053e0a241508e5b0efa36f444e857d84c208f4009808d04ae0d14445423f828a004c13081e703ca08fc17282db05ce0b1c1c0884d0afa184c14f828905423bd472d82050efa21cc3428dbd011a222a2bec23f05b60b9c426863d04c22194102887311920b6c17388750f3a01a42be88c690e7079c0f282d123260b3c373929510ed21b631e8287050a39b43be8dd090cb079c0f28fa7050a3c1a426c1e7113a464c439479d83ce401c1428f648e0b04441bc423f8e0a08fa3bec013004a006c89b47058c7a004c0f3802503ca006c3828fe71e561a9c148809b03063aba382c2610c7a004c11e825706d208141c08539004a151400d86130c861a1404d8dbf10a630b41a385c28d0b004c571835311b5190e31e83690026079c012801b04460a4c1548dfb226e218a1b4c1e703ca3e7c3be8ef6828b004c18b826106d6079c0f288690b9a23c44368705109a219c1b4885705a20b3c31f86e703520c5442c8685028a21443ce91d886d32134433886911e221b438282610b9a18f40098317047a00940f2801b05b6190c1b4885904ae21441a2834701362aac437484d91e221b40ab88590c7a079c599884d17d20b9c42b912510ca12f49f14b338c7a079c8c9885705b6096c5994be984b609840f381e5109a0b647cf820510a123c631e852c89f32fa4456436589f20d9231ec8f10c7a0a044308717108e004c361932d0dce095415c463d8502218400985470a72459c31e86bb108e23c64788869089a217a478c459089e23c2619c3ff0ee123be0f38e6d1d3a0a14757486190c230cc22788ee9867111c4304c0f89e6216c3818013062e0dec3d58819286203e2430c8610882217a600c46b095522ae450815711552fde12a835691ff09840f288f111ae23fc2d78091040a37da5f4c20511ad2e860d681a527c12e7623980f5091d016e02d8b9c93ab1c544ea4b9191b206325c6cad903191f9e79b82951e15135605d802a86cb050c26a87e706c91dbe2548bcb0c9e09ea2c4c07b0b0f010c04f40db844a15643e087bb0ed2450409680db05021a6c2d945778ede0e3a28fc5890a3e161a23ac57727bd077e23a860101bd034e0ef80d296fb077ca164b7983be50121f8c1df07e11a3e0ef868e95b7077c928415183be054256cc1df23e5188e0ef86229543077c9fb4a9d83be4732542c1df274d28860ef937a934b077c93a499783be4d524bfc1df171924060ef927891ef077c93040ef83be03ba080c1df02011dae0ef876a91bb077c8bb48d983be47fa46ac1df2291230e0ef91a0917f077c8ca483b83be20ea45bc1df221904660ef8118822f077c08b412583be0492015c1df005515260ef8548916b265c4a742c783ce0b1c462489f86a222ca444c3df0941221611282311ba521e600988c311920d1c43c48819b7208ac77348798b562332438cf6f04463782429c1e527711fe601983988e1f00cc6e546418c964cb21bec317113d0c662a99310861b25fc91a42b99802004a024c0bb0091097e2a983a682bb047c0ae42078c8e4f920e3c70f16f904fe2eb825e8173077c11e8261017104d61ba89a481170f3c96f4013811609840e38207040a079409a87f9027e004c42f93fb04aa37a442d841f05fa3efc2848866811709840e38207040a079409a8ef903ce3e847b687f90bc611549fd8de901163f042a9856f0b063ea44058285181d081e453844f10a1071e0f381e50026465c1034135826a0ae40e3831b0632) (q (ReplayFast.packedGroup 6 0x13cc15c42d38a26090a165c4f509fe2ec2163c19d0a1e0b169948b1e85871bac37186c905834d1c2664235846a07da120c2410a1e144c89484ce84830714120819d0a1e144c2658bad057311145cf4241833a13bc37586e30a2635ec12286c90c4e1b3c63182c10c720ae41a682410522338c9a3827c85730674287835705720a4467182ff1982089487142c18dd61b8c27786cf0d92318c5ae89d50ffa0ae41a3935b0522338a15cc19d0a1e47f2122c19d0a1e144c8b9823f0b56090e2228ba4847f2b1c2798acc838b143c0ce84ef0dd61b8c28885c7038a1b3411f835504b609149ab8242848b091461f8c0d0526306212dc513048109163318cf7052231da121c4ef038a1242120cb1b088a2c5a11fc209038a13bc288850f0ffa2ff211ac44514e213d45d642098a8614d42e241c58b8e143c2778511034e06bc2b086c30b8a063c29d85430ffa310423b915309de069c0d7818f0a1e144c894819d038a08246128d231aae058c964420989de069c0d7818f085a07de0ce850f0a262e7c27a8a6a838b06bc27781a7031e06742898c291a4a058c535844514e106762878513033a0fe40e284050a26143c0ce83f9083e105c5f98d3b0a26143c1fc85630b921f5400386f113160f946aa8d6524da126c4c78d610cba11fc6b7419d880a06742cb853b0a861444289841f082e2fcc69d804303ee35549a183cc83ef1444287898b268e11dc6b0849b1ac907be00a934283b717c42f98d3f26d633720cec19d038b10742028d6c833b143c2899129083a107c6024199978629620b5c66b26d20b4c36e878282cf17a4a0a41579cae088c7eb414582fe43f208ac0b701760402086c0d1082903e613f827b055a4cea055c76f024212aa00dc11500260c5c13080f9021a21bc42a835113fa0d5442d8859109e21440e1814100361e843d886d523b1006e1308145015602bc086811510aa004c07c886f06aa213c4fe885902822144102835110b6070c012801b0136212418b81e703b607943aa8157021a03e44378013022a2154428835503de213a0abcdbb1bca059c0708035018a3d442a58df70ebe4e820a2c10d022a215400980f910de0d5442789fd10b205041a88851046a0984102885b03860dac0f381e5028a215c0ab81991ed1055e130836b03ca08fc0ce4145821a045442a801301f221bc1aa884f13fa21640a0835110a208d442d81c304c20dac0f381c4821b0454086844f1171043608a80f904c202a44308013062e009400d815706a227f41aa809b02d604340a28887111a081410493dd0f521dfc8b088930e26224404881f70ef1082600983550e122254317852c828b051422788a6828b045407c801302ae0d444fe8355004a006c04d810d041205143d8420980260c5c91c414584c202a43a18828821b05ac13080a906d6079c0f281450482223c467808d040a08d46f28dd3033a0b1408682cf118905ae0e681c1111d055e07c801302ae07340e088e3069e225a0abc0f90026082446d81570692225c4598261015220a447d88971166023400983170e7a1d4c0b5420981f222cc13080a9002608141048141112e0d3c47182450e76172c3bf87af04861b5c687424584c202a4060809111e908261308205015208d4130836b03ce06740868209059e2332104c1e5041208fe16082c51ed508d6130820500260c5c3c387a1041b090c36c91d88413004c18b826106d6079c0f282f91ed21e840ccc19d05863e7a0a2c0131132227c45240f9828a03e442f886910a216ac37f82610b9a045442a8013062e08f412b8343069e21644278501033103e642f825510b61c0c0098317247213ec0e887ab103203e42d7885083ef169c4234145889e1a6c08a8013062e098445c88a703ee09541a1834f028a234c448867f028248220fbc8a70d361c849fd886104c208f40148021004a079400d82570baa07dc2f5871711e601a43cb84c3238507de22a88e4828b045445e85390a8a1704130823d002622b49fd8257068623fa08ac1150c7a079c0a2825503ee14b410482c705ca220c8c988ca84130af416d857c83ef0b9c16c82e305ed051608a82550502045410681f700260c5c130814510a2229405481cd047d051611a8261028a004c1a681150502083443085d50bd6082405485a717b619ec0ab81f7062e073c12288e311be1c0427986a913f620f2122c013039e09840548317047f0ddc4fd87b0846b0984165863d06d1083638d820c83ef0454430884703ee051431e872100260d34130844f114e234c102836883ef051408a863d0502004c18b826103ce0794428825510b608340fb8209069a1b1c42c885f040a08d420f8ad684130a0408a820d10b6004c437835902ae219c0e88208841b1b7438982b883ef216c0e8885b10a2218408a85d50c7a0a04009831706ee1ea43cd81f710de0d640ab8c0f10cd082643081150baa303a0fbc261047a004c1a68859238a219c4b585090d9105161408013022a09541b083570a8a0094430815703ca079c9fc81ab0baa30ca0a1cdbf1c320a4c6fd4115828618f40098261028a07dc1068369115a0454102834711ad07de0a281430c7a098411e8257002609841c08ae309f20da20a2c23f028618f400981e7041a0e040a28ae306a607dc7f38f2b063e0a443be88ee83ef050c0f381f70efa218c14a82a91e11) (ReplayFast.packedGroup 6 0x100600386888733001c393438b800e43d217dc0070df106ee00381ba81af001c30380d684831c4c3178af90dce192431186ca835f1b0c54440db954219ca056cf11057e3bba025c00702e232e2008ca7d0481001e056801100964afc003404b815a012c2a88006809702b400383df035e0bec45d87bd0ffe0e64297801101b6012c633848918ee17c495e42cb8bca450a0d7c2cb015a00dc0d780070aa20e7217dc0ad08061064287851318e64d3c62f41af8f721c8c0d782cb015a001c50c855118ce439462742cb8a7e02b20d7c0ad0a22144c0d783cf07a20f749a08d58839318045fa41af871602b60e486e3015a1bc433780070a26262c0d7865d058f263c5d18447130d06be06d804b035e11e43d980ad058e357a0e4cc670392036c02581af007e11e46b980ad1b1e121c2978011006a028465f8a4502b234ac6629113220e1fb20e4c1af01b6012c0e484870a5e11e46b980c70f663564289850f269e35942168007015a363c2a786e30de219bc0088bf9099a2c5c5d1865f18ce23e43e68d2b08022da20e4c1c90dc602b4378866f0dea17ac0038513059617946cf865d248d0b2e0e481af0dc602b4378866f0dea17ac00387b30a262efc32e8d5f1b3e298c6b7937917720b1e24d8d7e839306bc0038a190dea1b8c2f587b3015a036c28785131356363c6ac8d731b160e1c2f885e514c635949b98a7907f233145fc858b045607220d7c1af1a85076e0c4922a83931e4c17d41b580621cca0d7c1af0a2614441e79341058d06be05686e30de219bc00380ad1aa6153c32e81db0022187440f87230596178c2899246815b06bc28880ad099e28141e781b501b6012c2448c230022001c50c8cff0cce072462b44cf81b6012c2449380899b143c28984210812362c9a78d64882b1d84391931e8803036c025850f069e0d44286439981b6012c631847d18190e2e008825c86f30f3c12e43778462109c93f41b581b6121402540ad81b6012c2428d42802302b40da8d1d002233ec1528c4e802302b40088c4e85f7203460b4111849e085a008c011015a06d468e850f01b6012c1548c1b030e1432008c0ad036a3474003854f1432143c288811119aa4d5c68585f10716036c02585130d361b1c68c8c4f03ba0aa40088be50a2e44a430b8d07102620720dac0ad0222335414080db009606d428886f10a1e144c300800705aa437c13c827b0046007c17d8c4f0d8a0bfc65883770a6214cc2b28561079a100467f8d191a06341c206822507aa49fa1bbc6e30de219dc218411182220a440568c4e86d70f6c17b43698f7a1fe218fc911096a2452088c0ad0222306a17cc0150c89044606d804b091202b40888d1c834f241c16b8908821b00f40348168815b02b408681a7053a14ba0d3c10d181a0be406d804b05020bec36286f1036a0b541438c4b090a315c01b8c67034e04f437180070cee286433389df24e62b5412a82ed18e50be617c8c770542303217cc29d053e30fa086c369063e1bc40da82d506d20be406d804b08fa038414080070022199c1bb829f052e30246bf8cf71a6a0344086827b0256479c29e8d53106a0f8463f836b1abd0dde003866701c2004406d804b08fa1bc40da82d518c62f5c6258041030a03440b4827b0256479c29e8c57106a0f8463f8c5b06d71f94893436981b61224025431f9b1e0a7c63342fb85f60c7c60d8297183d0c7e14e82a319f50bee6278c0d0532314a17cc289050a31da17bc49b05821f1c94b42438abe0a7412142d3807a042a165ca1918710b1e1eb8d368587154441c40eb806e03ac8b283988583126c2b342b980624a32121d11b23a64b1a11fc02308ed06660cc8a6883ef4b1c2af91d32235072601a9280838f072438241b9888e26220d7c6e30de219da0cec4471245036e06d850f033a07dc223898301b607dc0ce844709ea248a06dc24301b6067437186f10a1e06bc0dc823505720b1c9e281c705d208fc31986708573067428782e304aa071a0dcc1af0486067491e81b9057209163c88b7113ea0b9c58441b989de09120d7c515037206d40d381af1a190ae6378926c84b726242798982848b1bac371912a848701a4289830c847f498c5db41c796da13cc5b941c58c5a19c2088c293189d036e06d81590585036e0e280e1033a143c161824501b645cc07e823f038e08d40888107058d04460ce9361022212dc28785130486072c279833b06f22db206dc69b058607140ce84ef0a1e144c08385150572096c241862d18ce350c6b980390abe452c3de87eb0a06132c6b2935126e60fe46c580db1989096e277819d038a0b0c0838515057203d434d86eb0dc6143c28986c90d9a4d3c1048183069a096c410827d0582318c6258c570fb6317a160c2c1052635fc6a983a91add0b065f08ce319be337442184cb0fd10ae607a86eb0dc6122c36486cd1b1e319c104834d04b609f41498ce6848b06742878513048a11145cf84f3247a2e92122c19d0a1e48f48b942358bea28320e2c19d09de069c0d7850f038a063411a4241859629d42798a6e838b090437581c50dc613bc12286c90a1e144c8948c29033a0ae45d684cb058230aa161c19d0a1e08d215cc6eb0dc613bc364850f0a2644a4614819d058230ac26582b8848b0714120824518750906287819d09de071412082c322e6143c0ce851305a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a9a3b7c76f0fb600e46df4a0d806e368242bc3dd22390486090885693fb48344fdc54910b7194c42d49d59f9a3d5c72349ab8a1a061c249498b8f164ef24c2c4170836384a4c1cfab1c12088c78e496b8ac64ad24afc36f0375254e31693ec91ff23fc11788ff044a3f0243cc18310f20d824a2c6e50dee17aa477c8ef1de523ce4798225045e3db24a1cfa91e36089480c487190e23bca496c3e32385248636f8d40922b14ec1e6491186ba0d8413683149213101c720490780720d6a482c225046237d247fd3d51e0523f6156843090f30aac43c461999de1864113822d1e0919fe6e4867f1c3d23ee0a7835c91f3379c1148e068f9f4e8c7e7445b885a116c3e792d091eb0ef401540738b2201ca479cee704523bb2039c073085a4c7408948f19f6a088480c48ef9ede08847c943d187a20322472c5a10431232e71b83d707ba38a2464c8c9119629441948a5e8f9b1f34584467da0e219f47ad48e3845a385a470c22f0462381a46fc94f0986273a46dc231204d23662b283a491af08c47ac48d39b9a08ac78148d191a208cc1138fb491a340641158fa8919f4edc467822b2791233e6df82251bcd23368228a8b1e45232e18d833514ad15ce2b98b5106522dca464c333067e0c9c5a948c78432085c29d932a918b1c4c36548bd9156281c4f082df13e522e619683390676297a459c609056922c62de85bf116e21a2457c6b50b2a1722094c64b02510bf65c28ae916c60bf45aa48ad84ea0d62455d31705ba0ba459d4645a59e19149c789f48c8b191496148a9897e27fa453c08119a122960118216914716942a4485788de12aa2adc55b0abe4e7c7b34691862a1a4442b48a185fe06541fe85a4913f102c857489d84da0d7244dc0f70055225637388949027204c2be48998de606cc9c88002912f100c71f43078b420c1a44ac5a5109d224e28291008d2f1a5c693488f982244cc7a44851949e214468983df0009223687e8079068a085a41fc17f107d222e2b7856d1f01221e2b085b30b85220e29792268ba317444214829803a20a2327c4750796193c4614307860e086243cc31506b921de1aa80a090eb1104585487390a2209c1e4486f9c92197c726486d8b7a1c4c2df86b510d3213c17d42959e563c2414a8e5c906b3ca441a8eac90cf0e2c27c40ab832a02aa432d1cb0a19218e2ca86910a9121864da86530a911fc627987f090bf251448282dd12851e7e3cf8b7e90b70eec2bd4859888e2da20e5c1cb1211215e34a85488bef28742fb48559c22197470a46458c8a0b845964853a48a4dba428c4750791213e32a86510a910c1611e826106e6083c182811703750c7e4c9831e909b0544275484b8a8609fa424c17b099920f6890883c90872df4395483fa68e027c094853e907b113c4c24839890a14b241ac2911fc91f9e3f38e14905f16642a44829804604a2410cdc90266368240fc65d1c31204e18281ba901b1ad435f82fa8ff32cac16d8b648fdf0cfc50047eda0160f8480947b38f661fb483e866120dd1fb632f866720e51fa60e9818a8fcf0f7c70447db80661dba1e9c3d320b60f6c82943d387a60f8483247c79f560f7c7d946878b921a1c2a445b18b62201204ac095012224823d9d01b202e197480947b192be0ca44b840a38cbe153c05147af8d9a1b9c2bd88b68f47164c2e685c88f4301e45a482168f3f2cdc1708a008f3b06ac3cbc1a3031d1dde3cb877714b11e5e19a833314d11e4614e929e8f0f158451547858ade3e3a3c1c1d321d11e0680d82a91d3d1df635b852e8eef0cfc5b3476f8aa232523b5c551260e12823aac2a11e6d1d0e29f809e8c471c5c34685bf15420bec2e986228e674cb4296856115411ca656c81ba8e4f0344015472180a64572385c70b1b9e15346e6470b8aa6156472947058c661dda381c11722691c064a9897b05be259237fc47f09551bf613a821500551be6497892d05be24e2045c08b24011bd61b08d87056d1bc644d894e89d3054427446eba42219aa371c68f09c91b6e14e82a11eb91b665ba82dd1689022e0458447157111962ae8a34801f126c265800e88c7132c2319284801f43cc3ec9371001e119204bc0312262025a36bc1250955025e01880968dab17c494546c9810601fc28946bd8a1e09ea354c35918420d7233dc67b0d5238ec1118fc68d5308941188dec8d131a3c2754683908246bc9ab467f845e19f61168e4a8cf737147a5822b1df919ce7808dcb04563d7a337cfe1018a3aa2335cad1157e12d455d414f82a6053c01546438ce6191c13d409d808204e409d853f0c8602740b884cc8cc7020c1ff464585ba0ba45a0430f97d60c3a026c04d0fce397a0b5c26d068605aa321c01b0a7e0104077809c8c7b047409e40b981720932317c1ab2246435c2eb843e8c3b156c8d4461782e206ea30ac03d0be9184e34683470d99184604081ba8c0f19fc195942e8b3f07540a5834503150ff61fe83fb0b3e13a202dc64b0ced001e003805a88eb001c23a45fd800e2e420b3c00702cd17d60038cb88b27001c2c945cd800e1af22e0c0070e5115f600387ee8a97001c4514547800e50aa2a2c007171d14fe00393488a6f001c303452f800e17f228bc00727f9144e00391168a23001c29b450f800e47a2284c00724811406003876a89f3001c46c44cf800e47aa266c007227d) (ReplayFast.packedGroup 6 0x409a470c8e111e2250a455c6c7236922a650288a921ce256c22a88ab13c20b7c5034ac195820aea64bc6270c6a1522625c493094a312a4b4c2b526060aea42cc96910b13256203841d21552ebe5b28baf204d3246810927f1e453236805927f1e3531f681b865d207531ee36085c698ef407470a478f8e62402a152c78f054931ce38d884698d7075c38d838298d324848de4c67a4b65042632c5d52802471a631c2ab25a5084e109824c98bf179428f43c7909e0b521e2d0e7078a0f1c2bc82d498b7338493b824c98af08c47164c558bbe3152206c40d215530e661c8c571f9e089c8384c57846608ac7de4c399be2392c1148e1e8f9f30e43e7822f044a3ef261ccc391eb5315605e824c98a724843444c4fa3be1522625c493092e128c9144aeb95d64b52623c2fb08ea1962612c84f05a11a166e886851e0d23e628a8e6691e308a41178ef691c716ac51348d191a223e470b48e191e23ca22ddc5bb184a238c794462196ba09fa2ddcc2511c216ea30dc6210a46186a44dc1091135215642a8e18987f08644674c3b84924cf261cceff04523cba61bc7170a2d30b606c83128f1f1e3c797829b1eb91e063c08f1a98571c6c53342a59e46404c152904698532d7413e4c259c0e3c6c1189018984725fc21c4c218836417260fd0e127152a361168e5291af392446b90be8cff4e4c83d43dda7860f74867467d8cfa2a3433f4ba58c3226f22bbc49b0aed17e683885e520dd039e07385f8837306e45d24969889e11044b44aeb889e0c7a2fcc5f9212a108471749d38aa615bc4e943fb95d624f20a8c15107f52a361198a8c983b15748614619a116186260dcdcb0a2a372260ccdab08123ad21bece7f1ce63acc0398eb4809b0df40264a3b883628ea0b1c22d1c59057e0af8e2f02c636b20afc16502be3b1a4ffc6b70d5a21a24fcc9f9096a27fa516c1a914593006389887b0bd5243e6008a0484b3243c22c8258825b0a8c096417582fe05d40dd48958dde225260bc531234d178613e85e10a892d7606a8b5c982312941f34adf90b622da557d0db15be2abc2058e0c981f3aac79382911fc530362b085930d5a170a4afd3590c02036406a895f04f12706420848c907720ec29648438e2a27022cdc59b0bb6210a269d12109a5302658685531839301617492da97f30cfc1998b1097eb03449bf490f922611144874bf38d82221a507c90d08b2283a5f5cb1b08b225225f0cbe103e92fa618f845114352f6e5f184271a2d2abe86d8e088e2300e45ed40db8e22036a518ca31155d21a61b8886897cb391c0af8ed697c349142db4a0d806628325edc031006a36b25ebc34903b12f4637786e90c1a25fa5a7c12113790cde19b8b4e979f25fc21f4bc38ac21adc2c985c4977f213c3444bb9959211644994bb1a6be00bc6e44a3f947e2ec479f84131b852ec6205840f1b9528fe6e38f3b084a3d32516c1a103151dae1ef876a8dfb079437e42cb8a9a0b2a42ec1a310b916a698685a8917328fc516432f91720cba5cec57921dd28fe1968a3e81f3180407c4a3d8a0e2e72304c60914792eb608f91be8c271c543094ba380ce01845cfc01b005521ee2df85bd003615221c9c87b0725078e11881e28e9f12f43a748f7a50623da5cac44714112e465c884471746130c5044b91921a130c4c3485990b2259a5c7d021080640ca5b9ce11081240ca5b8c56f1f012db615182a51d5d11a623490910836392a5b4d20d13792d9620c8403207126164c28b6496af4cec9ab48a38036228a54ec07d0102144a44bc493092e141c23b428f854a0a3c78946998d32225a4c2c417083a409a1b1c3631e39137628684dd09251a269418a9c89db13b423c86888ff31fe416b934a91db26145ab841f1c1121ee47684c3097e21ea5b2d04b0832408a5aec0d90375148601181530a412d5e4c2902295a3384c2049034957f2e5475c8f2f05223faa559c635117d077e0ef922693e7049425649cb863a2d5a451c8bf114522a687f88a913e5136e26d8492912f2b444e58896953f2abc55f82e5152128be55f8aaf05be2a7a4dad1d1137e4b6c55948c38b7e1c4c46188b71369218643082fa94532a645148a8e90632ab4418432f865e28bc55a4b51954249b2560c2b7069609fa51ec30304f10fee04183fa934326844db4a37863a28f2514c3371451231634688c493831a2c17d46cf8dd21b3a4d0c9c1066e2682518cac1066e28c2197c331065e28da5a4c0ff01e200aa5a2c4190842386a5a0cc4706c12cee708842120892cce427857a91f72b6447d4b2d999e4e22595c98520412bee57d91c1117d2c5e1ee800495af26ec25b8ac48ba717ac2e8c5d30ba12b464e58e2e9577372c1138f00957308b41108df29557404c791822d1c212a9e0d480870231291e45c8a41066a291a52cd2ab14b12a2e1938a409513001412e866c950733e46578221189928fe18d8333147d29f67038bcf1e3529e62df85bd0bd22a8406d86ad02cd29a67df8e2104463cc2396c72d01d9298e8cf8a631be208846e44a63844e08b477f4a5f890a0f9a52ccc5117ce088c6594a5782a2198a528c50b0325262e12e93ae8f171e2c4c58dc29477100c7204a35a5ea19d2087c10f1a9528ae13d8bee8d33107c20284171c550c26184835d029a1a6250cc01d07990f5e1eb8a83147642021ebc3dd07ae)) (q (ReplayFast.packedGroup 6 0x266254eca9d020119c65508670947728ec5b34b6d954219da58acf311fda0a1480a407f80fe2f3a557c18b162922c61b888b08db32abc36c404b835a012a556cb0b24ad250e8b682a6923b3124658424180260902165c42105950c861908aac9143194c48e459d868a45f2109c507128502d605a82128ae30d1c2b8424b8b3a092a393c1e70e4d20be0f2882e86030c044504851879e2142327c6df0c9d13b634784ec91631c4c45846eb8dd62cb2025c19f0095043e16e810e8c470dbc31149fb88da27ea309d1db0c2602c25a9c7ff0c352cbe7dc82231c3526c64a784c313612b4e33386611caa08b47b248b7916e0a9a3cfc79f02692aee81a902b1f6201cc7c34aaf85d22cba534c3b916b1288e5118abb14d125a60d481b11799198e5ee82d489a7005c5694321865a0c8419d8b5285eb041407a802a82c71ff494440a584f630b413c404d8b32468a022c069009a01142e391830346310c050801b26122abc38a866305021e04052832b079e46b491787b305ea4b5455581630d010bd65f482f4814b1e042e3804d008a460c0d181a1049e310c050930903ea029453191ab15dd055622892d4814b4d3c05284d2808b2abc0268209003605542b180450b8a03dc2cb8cd882ab171c5b78add155e013400d810901ee12340aa8b6d0412171c2cb83e700ae2e8c52b8085273225a20aad3090412171c00d899721ce11dc345815509d60fcc9804b6f809a171c2828b6f0b8e1acc026820912d233145b64b6f856a09b45b69243269d2db6195843d04ad058e12e816295fb08b49d78221081637ba253c4a703752ae69a380a123e209fa4b6cb6f12d92abe15d804d809a1a7245bcccd2195198e2b18487116d0136331804d021a432a547c45912452a2e0c888290ead036613d827901b245fa45cc8b915fe2a2c5474a5184ba386a3fdce0904ba36fa331c2a70d39092e12591f48323198c5bf8756809b1a740c8804d008208242e38a4523e21f4c865404d8ff6013434e47fb83224d1c10485c704fa47c40338a448f032ee457e844f126d06463c080fd0b8e29440ea87fb0321288e55c8a688323171c0ea8a2321a62bcc0c886631389294612b87810412171c51190d321ba2bcc56e82d5199a272491890cb17d6093462d917b0ac62aba511c50b0b8d1e0652885c68eab13c451142a7854e0a6e672829b0eaa397a14dc29b053239b2153c78116da3cac1538e5c80cb0194675c05f00552c2e36f8b0a99cf48b422782448f1f1e3c78d4a7b89fa13c453d486390c60c4a672c29d052e0a7c7604c7d98fa40ca671d04d208219748244cdf92b6023c09a4a418f66253a4b1ca4105d2268a48ec3bb09510c769be891d12c60c744944cdd836e1bdc3b84cdb876e176c21c4b158292021a584c7710876176c1e5433196120cc458a4cd98656335626a8cd192fe1dc2667cd2103192e662048072864b2e641924b19a162102472644cb89962c620bdc17b02e61332664c01921b12e1e82c81f71e612d6626a843e9613114c22a894c94230dbc13b44c1897e130450846058af21812577cbe925a92b7e26a8b790875295623a8c80938f123424b8476800f05e4003483d94aa20f44e34a5589862bba24bd367092d272e00287310cd91e5e21f862f0f2d27163b8832a90eb41642079066864b2e1c22690c686470c8c192484395be218241ec4b509862712269c36d1086141456e433790ea2c22195c83d09a5062e0d581a3031506660cc89cb066e0bc41958198867b437c0ca848e864b29d41928a5486470cf41918b58809f014402744d5816e13525c3cb99170d331e21f80b70ead2bce3708af295bb1b7c56e4b87a1922e1a63acc75269d33165738756895b2c2c256433188b2251a0e3c331038d01c67618dad00e23a025e6c08702492d9e84484091c6122de45b86cc95bf1ba456f4b019e621cc482c49cb93962d9a209c413084a4152521c6df0dce1bbc430428b85162f32147cb1f14860cac580428b851e3d84145900296171b9c37786f310c1131626280048cc7165c331469d97d6113434e4aa793ea08d48c549d1929e27441748b0a954705e43a145b5954e16d2524ca4905b20b9c5514a9395262b2c17389ba98930a0c14b8c488c4716f43114cc388aa35e2660cb6317120b945894cb983ea507a627c44f12612c3e33086671ca92c1e2d7861e85bf2ce45b182df17112bd61ae82ab0d2d1fe63fc8af48c2301f43084af5929e2bd416f8b06899f133c6274a3195262b2c1728ab0943347d440949af8a7e471a3f7c69703ea472a04ac095161d0cce19989af134d0cce19987ee834f069c42f4777827e28620fcc7771461025604a81f8996f2ac41748aca9967007c05f8b5c94f329e4316928e996331341458cd2995b028441fc09f003a20fa651c771184602ec1e547858ada1e124d7c335135d22ce4598968949326cc4df82db1361242e4bd82e912150b860468135826a29244d382e114b932862ea9400993b01fc1ff4c9b92b6115445e4bc19266115455b4aa7a28e0e6a49cc3f3005524be0d88aa68f3f0cfc199879e920724bc49c82e912052dfe03f81ba8efb1df4356847510f525c612881f48f631ec419a897095872b0c2238932940f28041738b7e92e325c418d89628ae715cc65049e18c8a113c4ad400781ea05c4003802a928711cc5e048f1a73a) (ReplayFast.packedGroup 6 0xad207dc0fb079e0dc486f808900d24a44097828109162a22097d2b106de0dc41b688611392334c67c8caf1506247409740fb8006122c0448b1706420dc4958836d2522453c0508c9f01f6060c3fc8a8290c34ac40d6836d03062d02418cd691b2d0ca632d8b0c8643122c4e5406583a6006c929806486370c84194831a828f074c00d818f032601dc0a3803b19d50c6e5888a9906362c12194c69b10620ca419a8afe822f018c0e980fd027a47e429691750362218449a932d0c92006c08b821516f924d603180fd03a604f48fc852d22ea06c4430940d152a167c182825690c3052c5de886088832b0c2278441126913e600d84f8841f083c12b4643a1be190a125c439049610ea430c95f062913d60d481ad1025129e25382fa82e7033c0b94135826a13d44f3478f94fa1e3a256c4ad0366218268dcd1b046208bc6ec4d1b9f2608b46f04d198062088c97446138b2e184a3eec58f0fba4d1268ac5e51e4d34460188c089a1f0a9c4a74cf5943a2c3260bc53b0a6227fc60b4cc7829e45fa5a9d4190a592b3e2a488dd016928560348a60914f06c401d874290f3331c9a74877948612a2343c5950d9a17222cac5950d0d219e0d181b102791cbe43b88788c5f008c00b820f01710ec688a82a116a61ef217cc92f112a0b5206dd0071a1e3c6406d803900623fdc70283b105f240221d8cf1901b600c470280351d3a00e47fb8001005a006c7bd90070ade154c67a85e50b0620043e1878d21e208f439788491ff2044c1d88ffb085601ec5e980bf0c5e05e4433484980ae0f94035472f81b63c640188e05006a3a7467a809c81b73dec803856f1e32154c06d8e050e5e40242f2858310161da456786748e5f036c702803b1e32401c2a994091ff60be47fb8a1508064c6456742f99fce00eca0490070faa161c1f28075087640042968667058d036e78c90071ef615bc2a98cf501b6160c3b5880110163fdc3e18769007e335c33a8c83044608b48048fa71fe2166445391a31fce0e9c74e851305f212040358ffd07ca3fe416090008c27158c2e240dba00e3f9c78c8f7b0aa6036c7fb84a11a221ee206dd0070bca40247f38f1910920a7474e90cb0502178c00d8cf50ac61cbc68a8cd704463e9c2cc88a7234602c4612851301b6272412786129a2b3c6480385531ef61d84688c72303f64002424cfe71ef6401c2b78f1910924a02687c3e320012b3e01d82811e3233d47f390cb04be32ac74e87c9227201d428944158aa610546ce4a918c9a2b3a424c66720011cbe36385c685f33f9c140801f002a33d48658f19053a3a7417c817310910b6e2b787cb0f861cbc3b48801040207c416d8b0c92572a4422a892a881b103485e4d0d9d4a3f6c1488f209a171c4c2f54d0999861fe247ac9f311e91e5e3cb8b348cd31c2433446d38da64e0a667c01b0032007c9a38b8c994f1a348434a29999e064a369cca714521b4c110822f08163f2a5e1c8dd04ad2bce37786f715e62f0c2144d0794c62f92681c03d02790d061a086670cc23d9267fc98d133533f619787b297cb064c5f289188b6b17941ef85b48253145c0944a338e2e1e8c2f54919923228ca67dd4012455246622789189183165c4604cf79822123246dc8db1e3917061c581730b81236e46d8e0895ef36946da82251b4128363888a0c94930a045244425884a4312370c2ab0d790b7616e82e315ed1b3e011923a88531b843674425884a10a48484425884a108c7254cef80624332672d1f50ee1337e29b886108ed2af655e8ccd88b224c205fc053017d32960d580de955b0efc5564a4789a6291a2d0c21b042e16846524be5999a49745f24ccd9d72387c0b0906c99631044842439799620e5a5d9ce4303ea0322137c26f07491a469eb80b10d21180e3018492956b0bb45db85ab17650c8e95d8ab4851f0c8c1474cc58ade0802301c4a30af2180c32c40ef81de04f2658c1f523851ba637086e90d9531267ac85e51eb5307623a83ca8ab7156c7a248639f623c94112904a8d23004c431430b855a1a42040c0810616497c61442fd85fa2ada514c221045e3f12197c32f1451291e91d8b40913f108c44f4a29948e28a21e8c3d10cf5303615092fa959b14344e34915842e086400e8914958f1b9c36e8c0c9097045c080813c8ca74d0464c865322e11a4e17f884b23491396937917b043a1a4c272490584663732469cfd5120a234a53dc56319c124164828fd4904707c49d08c1c83a329ec41141cb83a2072a06fc1b101be1352558c2251bf10d965668a3315620d945634c21844a3ee25a2cb4518423892621cee1084e36ca616ce77084e368a4f9c02308de27ca055cbcb01552fe605081810e852cce2df85bd166622c25fad2d5063e02444de4beb8aa222ea5f4cbf50d79291e5fc8a4694a30ed46114a118836105c5fd41cf94a237020e5c1cf039508fe11f83fe8d7b284435e4aa381420104551417382e6042a5eec075017d2f369d78f2c977314dc62345478caa151a595cb2b192127964f289f696ff337c3224a81a4462a045db4b6f89fe13f44c44b37924613ec4944b2185b22cda4ccc66715a913c680b900b1c0e3df42b7876a858b0b1499484f1164108de0e682370181096e4cc825a9503488c27e8a8096cf41b47f6906b20c641d41b58f9092c7258c4a7494b8882252a4ccc4fb09e2))) (q (q (ReplayFast.packedGroup 6 0x3b3477185530bc60f541019362881f106c6db43af8ada1f1439183af096a15fa205c3df1dc50f162a985e5084243ec0f143698842106c772896b1d9909061208ecc866f241c73c4241807e073c77183a512d614c477282411d9e015c42483c9079618f41928edd0346074c1f1941f012a2f4c6db42419cda3b8c1ec83e918f236dc400940f0f863b4c0898e78839f0f3c00d81cf1d9a0f9476e8ecf048220043e1878d00c201a4757852d1cf2044c2b382c1071e07fc76984991daa0af415f823d01b607d406e9357256e06545bc933b06920d0c5bf8db684833b8c0e78ecd07ca3b3c2b68e6d079e3b742a985850cce3aba101c8090f7e49920e7c3cf1cf2073c6db8edd1dc615bc7368eaf0072199c9c58d1115aa0a9c1428223081e036c74391911da5073e7718e790ade019c7368eaf00720f3ca048ed31dba199c9c58ad5054e102c65f8ede839b4d1c66c41c5850a036a084c5bf066e4ad405940d7930e24344b384b9130102ce05986c701ae0904282850b0d661b0419b85bf0b7a1c4c00d85e704aa21a415d8ca9056a11f407b810903b212b450280030a1e2a2c66a830c81af02cc28586c70d820cdc06b85bd0e26095412885e704062fa48c281c508da0f720e2c09514a643440e740b384aa0cdc2de85bf038a073410185e701ae02cc1b48511078a1ad435688b319850f16262816686d3073400d85bd0b7e2c2c37986e7066e1c4c52a83d6840716fc00d85bd109e0dc42f3816711621a2c2bd83c7237a0f1464f81b11865073606b8337016616f42df81c50e26006c12885e704aa07341018699109e21a48de868b193e1d5a0e2c01b15420712101c8bd0ff2040c31c82b7057612541a592b6839b16fc2de87130b4e006c55b897315d22d8c05481cd040602543bc8b550c461a3443482de84072d8c1018193123e03f458982e31405080e2df85bd0e26006c35a86c306aa21a433887f8816723b4059825104060da420ac4551265080e1018f1c86d31f9c52780570e26178c116822309e21f1c35a914510a1080e1ef8f26816723b455b8415156e25cc2d3825104aa2ba45b180a9039a0da43b987a90efe1e6c059820286d325cc55b85e3012a298470a8dbf0ff60ce43b789070ad62e4a101c15923e211c45aa87eb06d21de2059cae9040645140598b8088e31a6c8f88b55040a47142818fb0882b260c128914506190cde06b85bf0b7a1c4c00d813516da09442f38255066e01a420a86c70d6a1b0c43489c911da21a41f3848d13f64b540018bb8882b16f400d85bf0e262db41e784710d0e105442d8c17139223b496a8aab192111c62df85bd0e26006c2f186c10d66142c43489c909e22fa4236d0cb230a22e219bc1350bce16f400d85bf0e262db40348639066e0aec15a84150d6611f41f384ad10d218142e6800317ea17ba20ac5bf0b7a1c4c34386cd0a7a216c34589c6866f18e403485e70b7a006c2df8713026a2db406b86c70d6a21a41f3848d13f62ee4001800514224b5209ac1bd090e16f400d85bf16a2120424583a3079e035c389869b04a2179c12a83e50f5e27f4599841500d2018435a84e908da0a0408380f706962d648ed8441026a2bac4ea41358bc6074409a8aeb0d4e0cdc821446d890e1204245801b139205cc52380f516b231d4575903d20822dcc81993e30995105606885e70b7e1c4c00d87af16661b820dec1bd0c7216fc2de8713003610542f3846d191e14dc238446d837a01a420a85bf08f2179c2de801b16a2035c389846d08e3152442d801b0c7211c4345847310d22b02238d3571ea111b62df85bd0e2614f429b846d08e21a1c0018355137a0c7c96a81d101222fea20ac1bd0c7233cc24843378a9e0cdc40387ff0c3e186c88f85f30cbe3f7219bc54f0a3e160c98f865f16e106f62de801b0b7e2d440de83a301ae01a442485bf079e16f4389801b0bc6179c12a8b33108627245758f231d4e40a48218553082a4c7c555880b0d861da42329046837b0e8c2df85bd00361bcc0d9800316a201a4424818f895e2baa06bd3470142142c06b81ad034a1bdc04c818f0d862e843ea8589237206f429e885b17f906f606b80990142142c0d681a5031e0d545d086f70e261f541b893470d7a1b0c37686f30b7e16f400d887b0c1a11b40018b51028f01a457540d78bce035c3ea814701ae036605081ef008203f403540d78b7a006c2df80a10a1607bc9a3871301b201a40a3818305ea05e4551868700ea1d5406b848d114227fc41440d78e26304406b41478142142c0f793470b7e16f4389801b0e96123c3aa8cde81b3028428587130b0e16240218075237203643a1833701ae06f407e81470d86124219bc50b0b7e16f400d88c314862284406848113b106f602180d90e86161c05085bd003616fc28587130f6220a44ff83e50f5d03662c3807500f202842c491b90b7a006c2df8b5104aa142c9a38713037a06840bc817f03a61a1c29e918d08ee124430789ff0d5a1df431c80d905f644444e4863f066e2bac55f4337916a0cda3d8c0a1003621b441f4337929e302c19b475580362de48dc472f8356068c0c646878036325c343427784ba402a11ac7b1127504be6ae84591a9d03ee11a84fb0ea902661b78371013203441b38276813303ec947836f06e204bc04c832192864fa2097d2b101f61bb40d6836d0e5e) (ReplayFast.packedGroup 6 0x32140e78eb70cbe17c414d89ea836f11f41d941b388063ad20d2c1a503663cdc118907e836708b41198f66834b374472b822f1c4d063e14b82830532396a09eca3f14462bf420988e68133415c83883771e5d002e1a086811e45001632f81ce8007000c948800503660dbc0d2837106da04f4245810301fa323c005894e80074a4400180050a062262005c3571285000e0058099000a06cc37281a50de60f9433b8003027a063a0d6c6d913ca285a076c109063901be96c806e801700141f2800a80df154c1118cee80170f3c5ec86f7036e10fc0058bed065601bc2ba8bff0bc62fc40898bd50f86154c991400b836e1bdc21f86e500164aac2f5832a80171b941b886f306da002c65d8c59044601a433b81311a01002e1e78bd900a2002c0378ccb197a044c622855300620b6c657400b879e2f645cc800b00df06dc37b843f000a06b4379801b0af60cac4a28563269e165c2a492d70639002e1b886f306da3174992822300d24cb40988d04800b002c00280ed01322ffa002c00b00de30d468982630b9a33b40028c6d050a4b1c3b387bf26161314250406f8016098c6368005036606941b9826708da344c665829d00dd099e00280890016098c63688171b2e08c46cc8d9b05e633b414881f68017002c133800b189a0014044832117b60da468b43218112002c6268263000a06cc0d2837308da32bc9f382231605002e5ec856f000a109c07680990c2e19b4005829f180d0bce1b7837121ed002e5ec856f000a17bc30b866d01da00e433a80990ebe301c5ef878d057e002a15cc5512405098e1c292ab04c600146898c4d150600e466b87670f7e16d4133c0ed01322f8a131d30b000a0c846978ccb18da088401c90cd0ebe1e2413185ef252234bc6368297000a0dc41b68131257235dc095826708be30d2133c37121be4c146cd8c8f0bda0ae2131c29719962f646768263057e0bcc29482668643001494885b906de0dc42f78617056a0c82053cc7f07c2029a2dccbd90ade109e99285e30ed50e161c28427011216e42ed8c708b7308cc1188c50884f19b4076809917ce08bc601438597b216e42b78005070a109c2f786170cda03b401c8cd701321d7c3b18c0717ce2f7c60191410d4217cc63787932641109e00280330b72109c6388cd70ece1efc2dac5511111109e2dc800506de0dcc213858b0b1e08643ac8c44884f001421380330b7215442da45b9800a0dbc1b68d2f1b2e20c42ab8c6d007208bc8668763228218342dc869b0ae518366cb8005102e109c30646178e5a183604c80ec81cb031407245db845a296469945d98462157c01c90cd0ece1efc39245cd86de0dc415592148b8730541cd85511e4d08a611493a48b0b135421d457f8d3e10745da42418a9a0902209c41310e913462a884d08aab45ec0fa942710a508a6114822f184108a677d82291e59002e645800b04010f6e2b683db0b09132621083eb9b9a1074727857f083a393c2e185cd1b6607cc2d38555099230c446983eb0fed173620e84871c9d0fae2ac83eb1c91170e2428e548aff11e4722456b855a4d6a0f9c40703e50fd6055868283e70fd420e90b303e6121c76841f38ad607cc8564555855215542f8910b0fc21f643b4881d160e1fda0f9c4071e9e0fd40218407083a42cc0f98225045e32fc5228fba83e700d420383f5083a42cc24290b7055215540f983eb08f242a21f5c7650ffe1d9c01a82a90be21f7c1f5456b884224222a7c013198d00960128ace89eb06ac27a453d8aa24d8a287c0991545008600c89f2802b008400a409d81320272025c1ab0095140604c85008a0700fc42444f3868e2052275c395141902d62ec80b4899f05e404c861686031a5418044cb92fe328a25cc6f30c9d12be01d8ade800f010400344ad95ea0d8224dc013099d005600a8a68892b02644d743338666268223ec56113fd11c6227894680ff0ffc03f83f888db16649558a18885b0954192440f971613cc5c2440b88162f341ef82268817102c9d78221045a0f7c6fa440ba77e0f7c59742279b9a3c0c11393be863b158c63040b3863a14ec29880b30b890f2e75883c787be3af2059c0b3063a150429d8732863b176c3b880b70362068c21c83c319b60f1c1e5910483330c7422a8198878f176c21c83c30ee2068c0d880b7078e0f2e09e854102010f1e66d85310bb610e41e18771016e02cc1df857919ba487c664926d078e28cc19243c78a624ad42a081a3035617f41e393d106490f1e0d584eb10d502ce21e83cb0bb61dc405b81b119b6150429d8531078e02ca1f8c2251d0502ce95a914f07e2171405985c887e3390c19282551782233c46980c907be0b7a1eac2bb1692487a1e5c5db0a7607d467243b38ac2170a101c2b702de4ada0e7c203039e0c9219bc7f507e109062f2842d18260ebc4074203839e080c12085e308160cda1b4c23114710cde73683371dc5080e1b482031d990da61d983691b6d0ece0f792b50a6614c44b58ee5007e3b8c73685530bc644141e58c811d9e15b420e8edf08f23b7476a83db09364c7c400880b0f861da41d9800107a90f2e7728c3d08da3b7c248841108d6204476942039dc639b42a9839504063b3c1ef840f1cda00e477180570bc630f401d9105082e3b7c1ea87610e46160c2b483cb08db04745fc43d58cea32fc15342039cda)) (q (ReplayFast.packedGroup 6 0x95c2a38c5504c215242d2847f07f910a62b2860103ce0e6645f8d0a804b0d1c2b286bb0d6218040f38025073211d432a84cb0af50e660f386010aca152435886bb004a005c15683471a42047c12b88bf07321cdc16683a5037601a40ec40258a8e00920bac0a1023f18041078355069a09f49a3820f069a047c8bd860106aa09f4011839f0d8a24fc1a98a290346324c1268d0b04ad047e300820f06aa0d3413c827d023e0b54107834d0c020d5413e802304f2047c214817509c6079c31a889489c7091c10b4429841e0d341cf860106aa1b1451481a304fa079c13c811f004618d416a86ef112a085c12889c4841f083c389850b194e10a49e692a68853142c1078713194e0e7c4ec91ef05a9083e28591ef249210a40c990df073e04148f88123041e1c9a214d1ef0c0210a48f88a45003201044ec93cd05aa09ea214d1ef0c020e7c4ec8429148a006416a827e885310a48f78601247a184455c41cd8d5a1adc0cd82fb02ce1b0c009923d1202095a0cdc56102121b0c360819b21a616ba0cdc4e30082066c64481090bf61b0c00985610399138e08485610d861b043ce86b714ce138a0cdc5fb0dde1b0c00986c12372066ca0c85970af2120c3cb81928b5f48f4271cc5b04ad138600d88be899722fc12b4261847a098446e424984924c9a25dc9f9096e130c5bb44978d761ac417d44778c5218dc4bf440d86aa0aea0dec1bd08aa2af21fccbbb03a606340d582f280ab015490f431ba09a3c941498fe083db0c742cb83e700ae07b400493870036019c18d83f9079a33dc20684e30946059a206d1dd09d10c6e18e859707ce00249c39335076a0c6c24b830e86370fcc4e3423f90b20b1c1748b95121907b62cb8009266a0c741f381ed0b2e141c4d5934f076a08fa0f6c255063a165c1f380090a5a07b4270816712e20d741b0831512220aac30141ed863a165c99a80090bce137c0f68c9d087e0ed411f89aa861f2e8c64042c58b5e1032003c01b14f2132c996801b0e664d1c2968597014207bc2cc864d24b61c5c31986bd04aa18cc325864722ea188c23b864d0c92496c515830f0636001c25d830d2602122c5b382c50a2a2afa003d4010ee210e40038ae489974cb4325801b0e6614b42cb864924b6158424284cb2602193ea00914e89974cb432586490c8e006c265830c8c47141c8db462182ea0d72096c22f02590246048891889af08b415184d6899f015402984ce8a7b1c8c29e40ed81da184a2d7c89f19624242206c40d211916a62d48a97163616bc591461f9b7e1084794452b909e059a18cd3d10a55064632f92f50631052607381910d3101963f4814900c903be0e9801b0362014c05b80ee85e7006c031805d05e5047608e81d31a060bca30dcd1b1b7115562aa861886d737ec70a8e0f1c160dac6eb461790d21af2170c2e112b5185657b822b046239622eec67510450b2676d8daf0462399214ac5dd04ad0a4614a82c9039e0a4406d42c985260b222eec5dd0499184633182568c1b46f403545fd8672038c0d945f581ce1a6446087571792171a001c0030c41129e00184a689f3000c27c45f380061b220bdc00302f517c600186108bdf000c45345c1800617022f0c00310ed176e0018c1c8103000c04045cd80062fe22dcc0031959164e0018a9c8323000c0c840078006001a2c8c0030e8515f60018c468a97000c614454580062d7229fc003158d05d600181748a6f000c461452f80062032294c0031025144e00188828a13000c43944cd80061e0a263c0030f451316001861488eb000c23a44c1800617f20b3c00302cd128600185f488fb000c2c9446d800615f222fc0030a95114e0018544884f000c29f4413800614da200c0030a5d0fb600185128797000c28443c7800613321d9c00308010e2e001838a85f7000c17d41bb800606ea1c2c003003614ac2008c9686fb0a1414e8e9886e70a7c0e74371800617840118cb286df1bf48ef436d822e0d621b4c3e10e810c8e4648919146e0c8a194c0b705e90c8631486370a910c2e4e782d713c50b7616e875085e7000c0e98728853713049c2426f86160d72125d24503ea092a0d9cebd03663afc2f282991d6200fc75c83e30536015c1f2850304de0e9409584990aca073c32e851f0fca131a14dc1b31d7e3acc63c856d070e06cc75f85e51cbe156414c8eb1100220148a0829b1cfe098c3c9841d1d76121423c93b3039d0a6e14c8eb1007e397c0d98ebf07d229146d542678832099a14cc3c71cbe39cc0d98ebf08323af4133c5e5120d098e1129344837b2af42298936836706f4133896b1d62098ca0781b284c7099c4b582991d6106f613382630536306430981bd06390a6e1318eb904ce0f9475e8013281e4d1c0f7932f1d3e12bc52f86670a5a263a131c3cf04ce397c75880391d3e098c75882670533106c6d54283955a2c22133ce9f05063af472f8e9f04ce36ac01883cf1ce615bc14c82231cfe0bcc758931b0fb60a6c2f1856119c10bce2cc856314f60b6e08485c885330f3c60486671d710a0e75e8e5f04ce36ac018855312d63ac41e5839b263610b43dc828119821c8c1948e7284cf397c75e803b281e3ad48a78a4500da39fc2c88e9f04ce1f5475883cb061a10ac1f64267879e0df41f28eb11d7200e44cc856f1ce5098e75e841708063aec75a85970f0e) (q (ReplayFast.packedGroup 6 0x40ca059c34d2042065c01f8a4520863e142b78f23208a0d348108589206616341c481dd0bca15340138faf071a1f7449b8b1d0bda4f4481488a307ca02cc04541979e46410c82285e50a9a3844466893703c606d40cb858b00da4b047d7434da0860d342e1d0451e46099c7c2434d888a0d347914445872a2e3c20d940f1c210d3601c911d0b861edc879864b1c2200eca049033069a3ebc9688445223a410c31bc9071f090d363258e11041b4fd41d5803b004e502488e80390b861edc87986370f721c8c8218f85120e2c342f1865b016225d41a6820c8c97447401c85c30f821ce482180271a323ebc7c289070bc6338231bd033085610f496886368c8f110465087808c6f48fc7d7461581da40821fdc61515ee39ac1118e84836b06d464143ad875a0fea31ac1930022288a2b9c613275610e211ac3350ae6113c11a417f82fe164229cc1090b89139604284e518610f264c08455170507be95a85311901010e88185390a62010c0f793470b120f2426a941e878b320c8f183c48c470ce446f41c5853e0712308c2a7057633f44a746058b8e31ec2e9c6c700890a5603c80750529152e3fe90fd0171149638b85d2875f221443842419c860672039c073075e36a43088ea11d5a090420e8ea9090a073c2a58ea68483397475683af1b520904112940d1cf9090675586111d4209042b283af1b52073c75685e50c0a2b24754831919e109061d78da90c223a841209102875f39740398ead08423aac2a685e51906078c3b08525075e4b9a308ceab00e63ab472e82671ce10ebe3088eaa84cf0f7c13342cb8d6e0bea039ce711cba01cc75082cb0c4630543dc8723263600e4755835b161a178c1d7462387be3aaa039ceab00e618461f18ea680e739742b1803f0c4625ac1f28ea30c6a36a452285891cfa3a941108e9f0c2201cc7384635844639f4314cce1021233a2311ce5d1d56154c31187d51b5233bc3b087231ce233340df46239cba3aac2a9803f07ca006c3118cef1b5216249a385850881188e1f28ea31cba3aac2a9875f0ec21f0c391931f0bc6184c75281131ce10ebe753865b050219740e78bf30a2a3aa2165c40308363a94a078da884833ab41e78eab007e0f947518ea71cba09046d4823105950906522940f1cfa3a94112824085973a9c7518eab1d5a17942a682411d4a2f8473e82cb101e0ebc21584408c2f0bfc14846058c1e3a9c296865d1596152e2a5860f054e0aec302454b880e1f5c752414585fe2cf403c854309c609f42a580190289184620284091d5232fc6d446058c1e3aac29692988c074cd491345fb8b2a059a139c323065e054c1398549042a477a092c543035206c40928003042a0c4a2d7d125079a15e416845a585ce2dd20d6c447035915161748b608a030b5c4d9420f954a48f4107835519cd083e2a2923d0a16083c12b8af30a02066e8f7819b15b914060918500841f04244ca91ef041e0b42280c2d50cc606840d890dd0a0227622a3c6af0d720bea2a2d23d139218e49c6420d839a01120a0c141040a0832293cac517564a6c5d3451782122bec259c1091a15125e12a8966833b12cc52d819d092e29b43a789a91246115450a44978a2e125c4914517924611642238a7114d6145c2938a4a8a2f0ed488881b10a2d149e2598a5b033a01a44d493eb0f5a1d3409b44b384aa12ca28bc657108906760ce84b3951e29c20cec2550966067453585d514b629cc44894130b4e246453c8a75266a4e1c19a87f1265a462c53786e709de2d4c90544b394e61c5c33b864b14da12cc25b8a6100d226a224bc45514c1118601e87c9227232ac03a83ec88bf075c8fc44538cba00d4154846525021d9429387ff25d5103e00d85d087ef123420989c687a31f44996439988aa240a1c2ccc90a062d6200ec017003a17cc035437387da07642624371856e0d2422f43018df246f448142f988aa113c207427596de2cda130cc9f0076441465587b5078d079e14e837282eb0924229802309c6151208fc5bb0756238206ec8f311dd035633e8be4804b1b1415686c301aa009419e936504ea0d1c17f863502ea047c35d86b10c0203741308067017103760f3825700ce2e8c08682f9117e439c30b83f708c1035636286c30d62254c15680d50d8a1b0c012833c81ab1b0c01280dd092e1b0c36282ad26ca0bfc1a382cd01aa05d443f830107a2293c335842514610c0618091c30cf6233c06488d30ada199c4bd844f05850c0654f866b1655037631a86c3004a0ab4362860103ce22fc46e8ae126c90356887860101ba44bc35d86b1179611d432b849703ce1b0c3628901070a095a012c3710c020ab4012827901aa125c2b286bb0d62145c0f38841221e0c0413e801f004600642a38bcf0346212c5778025055a03543008279092e0c042b281e706e2151c6118655231205d41cc454787ca20b21b8c2ad004a1aec180811f06e2093c1ab437186e20dfc1ab40d58c020ab4012827d04f21bbc06a82d4885326b44d382e513450e668e1878086030ab4012811f17ed00962b2860103ce0e6421484970c020ab469086c5004a03748808275004600642b281e70c5a0e942a3812116160ed418045478c0a196429d83ff099710e419544298c020d1c2b281e71785009630082ad04f60094156834705fe15943008d210d8a1aec35881e70852) (ReplayFast.packedGroup 6 0xb6035801b087200b40308a650a5a45d455284890906122c27483e7076e2df409f8ba305ea1c9c06781150e32095412780b306be087c36781f5002209043c0869d012607a46e540b3862217d4008828f01650456245848906e61c14197843727060044059cb15170d01ae21c802d003602cc05d811500d502ce00d843b00ae01ac2968593016618c40a3443b8036082a21cc42d087213ac18d852d090a10ec0178c1a887713ac18d852d090a23e421cc035006213ac18d852d090a14546d8442da6be00d45d84385865e0d84029431b8e22370c0178e6082831dfc3cd81408517174461b404f809e0c6a113c34317ad088614d8026821701ec89c801b245600ec381826081e7165c29c85c88107020c0dd40df8c9a1a22052c32513860c32047d3bf044e08841168df480a7014c047808718ce0caa047c053011e122c16d408f80a600fc04783e500ae0fa423f865300d5023e01f808f074a15941f4408f8366014c043806907d2042c23f832b15d624842544053870a01a4079838507420f9401f8013011e082c0d881ab00a60fa423f8485085a1894319917515e213a406f8c310149082e21d859b087d023e1c280f30366042c009803f07ca0e840bc9245010e20f418f92d501520a2c42391110df61c6c0d581a309760fa4105808f23750a2e1c280f30366042c009803f07ca0e845778179a84226942378b5882170f94043803f20de41c47979061006a4e5c2228c2681e70e141d083e5010e00fc009848b090203cc21c828b09aa2d645e785d70e5605e408592711862204430c8b69272d05e61c283e5002600fc1458b5909161cac1d0848109aa2f3c21c80f3010e041c9e3939702f22da2145c013007e0e141f283a10916120421c80f3010e121c368942101ee03d406887fd0aaa4e5c48c8ad7169e13f48a69077051616a221cc4390b0a03445e840f380be03cc0598584870b0e1422880d907d111461c2856522050e1695a8565070a121c1f44385a56a14d42b28385010e1b44228906d20ee388483a842107c64e6a228c45b08a21454838445b8a2a41ca228c57f0a2a17e21c2c087007e004c42381a912421c5c02e860d195222dc52041a9807e17541c24147841a28843b88b09255a25fa07dc6530a05021e4b5803f00260f940f181b508a21214043847f0916158c0098441058e18b4003831d270e33a422d4087807e158c1f2801303c606d42288485091611fc04380fb0cb6051a043c01315b612ac36b85e1269e06a40d889d90b320284043445b8dc618d2228c013007e0f940f181b50a5a0b6e3d982c6836b175422840fb87ca06d41f28563007e004c2f384510882116c16d853b0b7a166453185870142001c03b8c2b058e009c3d984ed10b21214174806901f641b222dc597166a2f845314451a3ee270c5ac831d0b2e21e452b8473112505e65f0861882e3004c8c3807902e205e4393802b0f42091c1c54445948a1f3a216cc23087617fc3008ca487d30aec3d9852d1a1d0f6636a8464871b08f40ff438983664dd414e82871e150d3633f834d151a3d8a1a6c22f12090b2e33581030c79083608a8866837b04cc3c841018d5a0b2a059c5f30201024604a80b30d8202440de852d085a22f20dec487243e015c1eb4091885a06f2047c08f012106f605986c10a5a025436386c105762722059c6c700261acc05985bf0b7a14aa059c6c70d8202cc022832481671b045484097804618bc13e40958212025c360852d0a1602cc04a80a110aa065e4bd8b9b08a22e22059c6c10a5a04242e94097879e25ac037c02710ae0f8c812404f838a27a2013d043009e40842e190431f0a01bc0279021088a447404b80271e46305448387c108921da40598e112232116a059c04f2042111488e8c150f6e43cc01d9409041a40cc9688fae80df178c0279021088a410c88e86371e45013e7918197007e027c03790431c22013c82288cd01160f941f49028809f009c95a80b30062410c2a9819707ca40a42b68387079e178c5d182510b06030c91d8f851002013c7d741978166178c8218197193e140c1e790290ada3c8c2a9858310021f0c1a681bd1f0a044c0769032869b3c8c7c281970a0640a464f83cf0166178c8218553037e200440587c30ed2044c6778e110b1240ca0dec8cd00f20e320cbc069004e4ad2037c0b3007e006c01385d500de06f4011941716b101be0cb8e1120863c8c2a980b30bc6140c814824b07b215b40378fae837b02cc2ea803f003606f421f81a30176212a0dec027282d065e05985d50b125004a0f89c3245603bc28140b3832e02cc00d834d0b121f54390843d220a095c0de81d7071a01e446a434d9e4602cc708834d1f5e088c0de434d804e065c059801b0496015c2818593037a219c46680ed0b320a0a0cbc97501670cac1f2824b0f0215cc1c64097a0860d3481080b31e46154c0cb861320660e247088b73012e065c01380b31e460d3481083891c22088c22dcce11f5d0e263ea81e387ca06d62b9832a832f02cc791834d204200fc2f18197036a40cc0f187d5148a0f3c1f28faf2052088422d9013080a32fc82041e3832e02cc79180271c22088c3148fae836b02cc1a68614832f02cc2f3834d2042065c4b58589063a0f94708893310f2107c2829040832f0d34810893316e6191c2c340b3816641142038b3b281e))))) (q (q (q (ReplayFast.packedGroup 6 0x13b670b841d1c2513ae1728a1689cf16ec333834c89c716944e844dd8de2496226dc7e31e51133e14e82851d3510a615d82b706864ada058c5990e6602c209fc96308520b9c09f44cd8a8a27c2260c02711c22cb225ccbaf00f64f2a218c7cf0f92470a157c2af086112c633487a71651127e3e7849f0cf912be3e792930cf912ae48b84c3133d125e6528bce80ff308c5e791d700fd0d2e1a588c480cb03f403243ef89b613741f791c88653288c58040bb81760ca439744919c9237244e98ddc85230ed414844738b8e073405042b98ade0ae2080c1010a2511c6204841f1f92088c7a64319864a142c084831888df0b9c0134195832a21048738b5688cb0a1c15f82010eea0bba04ec09d25111176106843e88b714cc2a1859718451146342823115610e6e664921f02f60b4a13ecb27096e27720d2d0c321820f8c7b3845b1cae00c41cd90c308a241441e18f9d1a224e2c0d282230502079c0e28fd701a20bfc13e85350cf1116e86184511f3a15bc7b390c101b2073c1f18035218641441e191e487373d9c228909b0736116c06c81cf0e82414222dd0c107c2430a1cdd0c30eba430484d83e11ece00e42ad839b0f721c8c7ce8c7f20a111467b380692186114484d803920a23e7405390c088a341441e7850321820f0c85390c3088a0f6c400880b0f861da412f81cf1f3a0b045ad44458ab24ea21f5c3eb1ca510ee1a4881a8873113c4a542918ae60f9a087c10f052110de0508698821f043c0a1c29f02850e8651288e3137d0bb617683a081af15b42a980d6863318b418c43ff8a761dda1fcc1b5058d04563398115044a08c46f943c9a43246f2120c24105a9026604c8e1e878728742fb8026877f0f7c20c835a8247048c47b439180260e42131c55904c50e9622584708173005c05c431b89d60c6a059c541016507be1f281ee86eb01f42714081804a23f2014c19f09e900860d58080803f00a40104015803e0052025c04100950bee16c835e825304a417d43038dce12e217cc1a30bdd0a2614088b68103067c04041e583ca164a0d6c1ad12b509d613682ce838f185c153414d86c20d7418182b682870a241508e5a821f073c06d82870521035e96c825e80b3345479440498802506200cc4ef064a0c440a1851509de035c22a844f171613fc0ce830d00360c94024814d0baa071c00c8059190210fc0d1879d0216063200cc30d00360c9402481c7029a1754087843f014a068c05d818d00322de2087c5310036012402181c7078628f40a687f504ea005c01d8bbb0982064c41b887f03aa0c5c1af8b39021e2d8a13ac93919a9071e2ea80f5020a13545ac941f19020f0c1f982f481af035c27d844b12f9035e0a18275064a006c186851b0a2a13bc4c482f912ce01241e480d701c2041c07e8949038e0d7a06bc0d7029a175400d843f06ea00660d181b10f3a00640bf921681af006c02489730baa006c1e880d707f2074ca0088d486eb175421f81a3017612bc0c64049829a1754024846b1752139c37386dd07e612c417a83bf0d1e508c24842f986ea125a0a1c14305f2096a0a1c4ef06220c92049c143038a024c6e843a1956a2b2a1c8c6e90c4e2aca1afca0f066f0954103c2070722191419b90e725a90cde1038391066e04243898847047d0cde4dd8a13040e0d7c1c88645048a010c4fa890d10fa111c19a8a0923162a9c9e084ef249e05349388a3d07ce041c44b83b70c760cda1c8ca650722087a103c02706be081c96a8b9108860ed41b2c08707cd081e43e85d106ca49b4103864918010d9643e89f50ee6174450985150e2e1eac40c89f50bd6169c4dd852d066a183c355435f921a115450141a9908e0c320bcc085283d010e00d8135010e00fc0218325065648bc1f28069141e05e401382e70d3a06a43c0824b0f9e470c1a780a08353283c91782e912d905e696a83a102f1010e09a825500860c34034823f07fd010e12a80871242006c09a804307ca01a422191111386092c96a81b1281e0b541af4043810e211c38985d504aa0944490803f026a0e940d4820d0a6646f402e843f283e295c02181ef03ea45c490384cd08ba0d7c21b88cf06c910de16f81e107c6234a1afc02723860782105d02d0cba40c20dccce7004d04d65328135010e14b492d848b28220f9401f801b06561a741058b590346219c507835f03720b642e7895508b22cfa1afc485091601cc0718ccf033906e634e82e312d904d629680f38aca4ad2043c1e304aa25ac09a83e512d60e8c07981e3003606d42208859010e0cd40dc41178bce059c2bd859481e7078c4b5856301e609541af8ce9086e0e44532835906c2045c10f83cf0a5a009c24283e50a2a2aea21bc96b0746078c1af9387266a158c12a801b115e059c07984370cb201a496a8027047e09140ae8cd4886f25ac0f1835f266a158c12a801b115e059c0798a510cae01a432283ff9722009a1afc10903c7078c19240b9804601e405c43118036145a185cc05144e0b944ed42dd80e60a8c80c4299853a0a5c14c417180760eac53b84cf02e1029e2a880a6851f2dec60289d705ca2892120d1930ca21f4a10fc75105ba0c2a09fc9ad05c6297208ace5104463f42067c21f0d2e0ffa059c5310a763092049c2891b79020e0418e2f00623cfa041c0390e1d015609c805480d7135401580830ee1) (ReplayFast.packedGroup 6 0x2e8c9ae83c1002205247c8808320b20d6c83a4003805a006c1dd80030bce14da015c8670239000e01683b50c82002401580031856041c07e8603058e110467388590f66009c196843911bd000e015802d266a0ed41de8641079e002400d80a100c602ec2b18561007a09540ec80f90b6e000c16980710941000e44d82b50be201f460881270006219424640f981d60a0416384410f66262c00540eb865e339c3c740bb805a0ed401580090776018c05083bd0c8233a405d8603058e11043d9800b14c6023c1168ad3103d02ee00d889b04aa006c13982c708821ecc53e8a63055e056a031c64118d6040c301832f05b500ae0168069005a018c1dd801b0a0600ac2868c4b091e158425185fa805700b41da8009185600ac2b083e905760a9c22088590872146a015c02d266a138400d83bb0b2a33a428183b5077a00240338ad904a202ec01585e902ce129c2518181091d00ae01683bd00362b640048c2b02b2140c1da8063269e19041e785e3145a2abc47a802b0cae030c2d181df13c20a0401384f100e61c3407593af272902ee5ee818a80c700b41dd8641001248142358069266a006c2818493091e158430194190a0e33a42ca83c101f20aca016c02d190204249c3402d84a2002412a801b0c82439c02b802d0a6214d42df85630ac2326407d8289228a018c64f83d509b9018e12a85e31536018c30881031a11018e278806f00c500b6004805721ce190412882550bc625ac05d80fb005a009c278806f00c62cb414d810913064f6c12e836280c7018c54d81f90a9e294a07dc01b0142441417c811c805b00b420580ed85be113c38040bb8bce006c2cc9145118e33a45858510805b28bc22581e080130424004806707ca006c0f69335005a190487380bb173a3044076896904a20c1c0b340ed814232fc0c1848e8177002403380bb02fe028205dc00904aa00b4873864100d227840048069005a19040f683e50e1a009c1da8b9080e309448c0402d80124e1c0f6806700d20f941e780570036178c2d383cd087a507c12a9145034606c426a81cb0b22003406791750a5a00b4038870d004e081c5b587050176084c27784b70a4d01c6296865b00e2299410f40718f161a6451d84890aa6147c4008809101643b43df876903e20e9c140835905e20e7403840cf93c21c34043d2d5004d00360ae88ad2439002602b87a5028e006c12880870012033c2b187d501da140c01f800d01f5051e00d83030a5d033e043800921ce190412885e90f4a095402b801b270e142406780ef220a487c64f8493091e1d6c289850706922784037870d05f903be077811c819f09442f480870012095402b8509228a033c24681af091d033e1ae83610a1a1fbc25682ad07dd021e2f480570bb6209c640400982124e1c87384a3094a4cb400d80570f4a32642f4825104aa059c8a2841308fa15244b580090612021c6648c9f220a487c0a6837106b227243048221019e1c32043c85d05e60fb40a6407f8aa628d2027c18f009e042403f404f828e059415b804f010e10e41f28193803600fc0da418f82ca0adc02785c7031e0c741f289c30872021a0c7c165056e013c1d2808682cb02c40a3c04f0b8e3d4434e40b184aa006c2b18485021233a49c385950162001c532838517de064a058c1090bce17a4200922705660c5c2b1896b0b9211f431f801b270e165423f80ed090a1b8c67483a3028e021c0348255039609442f183cf0c1e013c2d3806111f60c5413781590162072c163885908820eb4383837b05d211c43d5877b0472081426684f713dd02c605884710881056e0d6912515d502c62d38073058e21642208707047612c401a89d30aa6473c7c1407f809e171c7a88330809f013c087807f01620e2436185c6809f122c0274101871202c60c7807305460a34784407f80360a042b1804f00fe001c53c847f090a122c39980b122ea165ca0d80870202064c1c48011031e2b42080c25517dd013e0878487009e432c043815b083e024a03fc5e90bce006c140856308021214080851308fe122c0b2887b22ce15e40cd85bd00fe31d40c780a1010e2b442028d0c82cb1004140916709160e220a1cf1502860fe478485c7076236f4206819d02ca036c32f8aa5245d059636086c31e260594785440d9e1213f40e6840d0a821a721d8c3f90b8e1a6c0a180871e1a3c2423980a101b613f432f83b11cb5050e1fc81431b7a106c2048f0d0c263c3a0a1cf090b8e11cc05080db09fa10340a1869c87f30fe47898545082e3c322a2c0870a8a10146de85891e1d0fe678883e30bc63c24333851f10121efc1fc84851e1a15442da8dbd17d60e742019433250e3c3a1fccf091e22199c00d80db0a5a1554786896b007e0f941fc45559e220f8c2f18f090cce147c40487bf0b6a18746de93531cb5105e1ef85e3082e134477445458a8a006c7848f1514f2107c789848719e61b0472d8c0d01b5151618e84091e1d1506087818f0d863c2a1ecc55d07b111162ae844483a313bc5db915f03a114e600c918a8a572814013451b866a2c7a28bc5ab167d05be15b816f114a1a4a285cbc5143d14160f98f38875f21c41d788808443091411044fd81fa083a27dc68f09d113d6245852c850700949b6421598722f920a3cca519a100360a3820d23f6003410a828289db13b4210841f2095)) (q (ReplayFast.packedGroup 6 0x247ff40af800608c40958c871ef101fe07080cf012202c4001807f1bbe0ebc05780311bb902be07082811bc6080c32f83d91bb501fe00180910e1602c41d387610e4600d406c83170136178c03f856f0b02064433380af055a3932057c12b05020e9c3af878d0f121d9c3a487650f321d8439185e30ade160433280090cce380203fc00301221c2c05883a70ece1d2401a80cf0502036404d812b11a601fc97e8e0280ff038414082ad040639141358e48801300d406280e5057e1db4662826505d602bc0a087a9001100c606c82ad05020244058809b025602b400185e300621c2c6d18da71b6615bc15f866705de16043cc88068063000c2f18231006239dc03f8ee0815b000c01a80ad0462032c64380c51f3206f407482bf0a462c92065c0030bc63de403f9004815b00d400185e30e164a7c0628dd51c0601fe2b7866700fd00be06c82ad05020244058809b0256000c01780fb059210b46e48f11015a031407487450e8e1e243de80cb0e4a3d4c23f8f3c805f3c547348ef11b9a031415f802f01d21d143a387890f7a032c3928f5508fe3d0207dc0b114ca0f8c00340f980ca342207bcf491c7208c485140ed85fe44ec075c2ff02e9036604d8c6b012202c4001834d014a001c1f1867c819f026c0018c68816302c4048c091061902ee00194108163026c05d886701620c341288cb88177036404d805d03ca02c600188ce8137000c64f80a5013600f490f8057019e029412a80b1004e0e6400340b18136036400191c30136036402a80a504a2095464f8003042e009c33e839b04ea326a04dc0a504aa327c00185e30136098405880bb000e326c87380eb140a1cd418d839923864b0429d8c81111e232c0f882310ec2427c85f853d212103ae12a80a50176326c64f8003007e314a05dc0270162026c13080a504a2327c00186f1165a233c10b81f50052089c1e38d3121aa0a6a058c09b04c2029412882551992327c0018281016203ac59680bb119d03ae05280031992095404d82610162009a05dcc3b2582085c0e38d0b0b6502c614089c9136a439c50291c305921b6c14e828703923c4204dc0a504a209546648c9f000602c405d8281054e4d648738a050a5626d433e849f0076026c10785b28177029412a80eb1152095405280eb000e327c66480b101760aec128801b0006248464d899710360b5401d803f042e28b41eb83dd042a1e942a3819881d702940758b2d004d03ae0528cc9193e000c47085bb08ce00ec01380cf92420e4a05dc255000602ec295892b21ce238413d8543258102c605282550566040405880bb800e115491640b184a2327c001892b023e168447040a58036000c2924095862e0c8c197833326d21e7c93540918baa193a041c71700e3000c0d4406b8006211a032c16f0575018e06488d32386029c1d7404f803621348db8c40805b159404040198006171a004c1c311d5001e07680090032001c4b2401981da006408d802d032e0b941988275005a490c4ba402d803203b4004c00918d100664858007889e3642001c00900060d94084801900c60024245800304aa02c42b0847f00c200fc242801b270e1724674845b088213ec0038081009e028431a4007803215846748063005a000c12a831d090a006c2e4845b088211c442c93870b2a001c1458a650872019470984051c190196171844f034d013e00d8003003215842e4845b10b211049c3859519d217a42f38401244e02045de823500a500b6034800880330024034852d00ca00b400c85e90bce0024001801b00c600fc0c98027058e2bac5e58adb10f231f4202840919c6215465f8095098e121c28685cd0b921b9c027818102490196004800306c900b6004800306ca0954004852d19ce278400c85e70006006c599811721ce17242cb845b058e2bac0308063005a2c6432f90ad08123922016c2510036000c00c85c908b61b9c67480a117ba0d9c5de804f005a0aea031c00900060f9a016c2cd0c41006600480030ac60f9a004c01b005a1ccc2f38003061a0024031801912d60f5a031c43f0362117448740198006179c186843f0362092c052801b005a1ccc0138063041a09544dc801913aa042c050850f0f2d018e18680030bce10fc00d820d004e006c0168733012209544dc8d91089e25944be83350a7100b6001801b08b60c32004c0030baa21e44e140038212018c004802d0bce01ac3278065270e30ac001801b0bd201c40c5941f0b2e012439982bb054e22d40dc40718bd2018c004802d0bce01ac32791f700060f3c00d807104a214cc2b091450e66006c01e8ad901fa07bc615807d01060bd41f983f6810703f40f7817d249a339c013878f0a1626f419d88b480fb507c06781b1016e1c9c167407180c600b403591f70036000c2e483ff05e901ae9c380031065018e0018109270e20cc01681090bce000c00481ef00c645d400d93870b2a158499a85e90dce01ac3d98a8107d200f405083cf0bc62b3412a825100d213c48a289e106520b5426f892e80d72b3438f82550645018e016800303de17a408493350bce002400d816700c614cc2b087330afa0954308803d23ee02841e7801b04aa0944034914503b203ac07b82b5059a01aa031c02d000607bc2f48109270e02842f383cf0012178c67485c90b2e0ffca0f81ab034606c424d83830646) (ReplayFast.packedGroup 6 0x6c41ba82cf119e0454064842305f6020a070c1d501de0d1407085a706a606ec1c58381049e04a42d98153187d04a692d91750251054e2d385b305da086446986672385054618d834503aa0e040318217043211b41248307004604a42d9401b8036125a0a7c01b1075053600d83208293006c23b41478036053a09dc01b1691049e00d8594824b006c17a411d8036213208cc01b09d1045e00d8b588217006c26a41098036226a07dc01b192d03e600d815081ef006c47d40ef80362e32076c01b0e05034e00d80d281d3006c5be40e580362de2070c01b15b1036600d8a848197006c08c40bf8bca132202ac9d105c6138a024ca7d1919011e81b85e5207100ce41a84cf09b5004e019848300a6008400983cf07a60f843f68055050a21fc05f4013850200f402980cb00061584023901120163df493287b70f7214fc3e187d90e460b04586900d0cb6015c5f98887202a1adc23a80131fb218041cf882f0a9d004e00992970752126480783cd086a0122023c561007a014c3338285008e00e406c80a71ee5036601e801321be18041cf80d121ce49943dc872322f215a43c2830f0a92015c0a9836e808f1584001855300263e347f481fb21be0e7c2448801057a1e346628047029e1a441b78af3036d032e029905d1f2600e40539018806700cc010805307c609dc2a98667093a3e340fd938b100200043c68cc5057a0afc05fd0df1fd100ce01080531e6a3cb477680031e36029c01984731b8102c60d9802100a6154c05880bf2016097c3b087231f1a0f8c0fd40bf80420f842b0800304ba0a040808ce1032902c682e83692031026e052809a815f0a4c7f240ad8d0a11440ab40ab996a0c42052c0091262113c55b40718e2601c204dcb9712f10246117822d1c65022e2f2851f0a9a16c2041c517168501fe2f283be8043014c82d8f330042405c14c805320b601fc711841b03ee3cca010c05320b601fc7118f33010600841bb907a8107014c1ee402180fe0084029905b1c46106c93f8f3280ff0284029905b00fe41eca0790690806405c04885c709fa020a03fc08b00a6416c799841911fe05c403f81b28123022c01d800320f623fc00390fc8117014c1ee8f3300a6416c93f8403281e41a2044c4c90b1207ca041d0170366014c82d82431e650086010808e809b000c0f140219e6605c400181e320b6388c20d804d00420f7498d4021807a000c2cc901700260a04142829f1fde41f401090df0ac20fb42e38bbf09fa134a03fc243202d017e0048bc10896313a018c455060100ae00385e306c20e1419784f0800f017c0188069001209540158083000e112c518405f806201a400480031242022c2ea941100be1bac013405f806201a4004808b00ba006c5e0807f01de07ba027c009011500c6052802b0062009c04d815900062484575804f058e017c2818043095202ac240847f00e6043c0058a1d0ab2107423c866f085d017e03f8b90806300ac052825519cd00ae5548a65005600c404d844100be019602789bd004d017e481844f196e0cda027c003088500c603481d300562994165802700562994554800708961052015c02b155200c48738a65001201a44f0402b804e00c400180090886006c01590e714ca2aa40d68aa904a2002403380310006110c532805f148a503c47083550312218c044800327a20eb41638859009e1c2412d80a9046d017e08382510006233c0fa8c7700120f3c14085e300be0f9446d90d526361344775405f84a2000c46785bb0692086401890e700ca085c011854304fe07d463b8009079e178c445805f08f612141b588db21aa1f6a02fc00300120f3c2f18bbb0dfe23b43b788da805703f402f802a806300240348a6515d600c203fc0030972453c9e54031820e00245328aa90006009c04888470dbe278421d815d05aa0b4401881b104e215ac03f8043112d02460138a65155208fc013800914ca2aa40018921035a0b1c21d815d05a209445d180310ad60e5c03d83c3197e325203fc0030baa193c88883e508d100c60018251095d00be01388cf1379002604d80d9005e024400188d301961c5c0578031001203b4058807f053a04ac05688d6815f00bc048800311a6032c38b806b01b2026c07e803d00aa04ec2969429017e02bc108825306ad00c6001809101960f4401780f71de215d402888d30e2e196c06c80b1013604ac7348465019e00c429640cf9e2a380c11890048197026c02e802f0122000c46981e50006024401788d70162095400384bf0136219c0018091005e234c12881f5283e48da017c0e1019600bc058809b04aa017412880cf03ca03e2070c0cb0162024412a8007000624b2065c02f0a5902fe2f880af23460c1410e40af8be202fc2944031855a03b2017c02f01b2026c12a8a650e0a0c641b6402f84aa033c0588d0901b209541588009000603ec0178f5a801303640488003001202bc1588031059102be00480cf0122000c06580af07f5032e081809a80ff36cc1188ee08013033c048800301c201fc118800911a602bc01890be815f09440324009800601fc1188223006a038406782810162178c2a98009034a197c0c883d90ade3e5c1018f6e801302c412f87610e461d943cc87670e921d7c3c4878d0aa6000c03f823101c20a0406c8317013604ac2f182ad006202bc2b785810cca))) (q (q (ReplayFast.packedGroup 6 0x954004801500d602c4047800700d24cb4001801d070a06b404a82d1113a014a001c08f265a00240348061000e00541e7806b0162000c12883e700da00ac01881ad00aa02542d7826d122a0d745d280988057000c035800900da0f3c02885e30056011c9e5804e80db001c050404f804e1344140849d1dd5002602785d5017601442f1809b07be023c004804680d701c4389806b088212cc20780690622001c25980d109de01b4389806b011e0ecc05580030d8a0d5c033806119ce051c46780470b6e468c9698b6506e6043c46f87cc80db1c4c0358441096603640698249011e2be4389806b0156014400188cf015a197c1634055a45a111c02a89d109d627da018c0150c82439c0d640098bc6026c004803080bf318c17f82ab09fa0d62028c0510006001c050805f00da00542db800311a61102036c50503e610cc1f54051800e01b40528069002a010c00180a1011e0954028932d047d01b61e7800917810146812804d9e4e413c1bb8e148093233c18d8062808f0074023902500de026c2f28019204d011e8128019204e17941e78f1d0a323dfc0df83c5101620147048769228200ec5228fab11e2098c6ce8baf130a4a1c039401d807e007401380470cb6014402493c700f6001c0708503064a2e8c0908aee809300fc02688d900921084021404d80d20f941e78027009a01b41a080490416108464183c506be1d7c25e87c30ace3e22036c48509da010a028c043083a101c81a848518f9011e00e806d004e00fc026808500a2011c81b83e318be0f1404d88051c1a0f948a080af011e001c4e1932d21fa263c1318fac815f0f94917925b0995014600e80270b1202bc02883e30992010a028c09b00a20134021922f107213b2028c08f265a0142057c0850bca02fc70a8c831f121d7c3e18135130e112422b882517120f94816408580da009c0268f21010a503c30f40859e4e0f8c62f88010f1a013402c8f2707c6026c1f28f1f015e163c77b858b010a086c11e81ff1dd502be793804d163a16244678eeb071a07d2036c407008501769178051802a0b1a00ec04d209e009c1f180f120723ca4028805d00ae140c00e807308a6069424285152095007601f804d003901760268f8b007e40bc036805d01de01cc00ec48b09ea007409d8727034a0f0c057894e81df0134827802707c600fc22988d9034901b6026904f004e0f8c2a98cc901de1594245847f090a440c039903f2096385c2bb82f7018e058415e8fe5085e0a049ac405180c201341f2902f209e009c1f180f120723ca401f8f8b01de15942458073006a014421588250f961f0c3b488010cea2c3416e80330cb60202028cf2900e600d48178f8b00a20e1c827802707c60774242847f01f240fc1fe82c1018e01b438e40ef809a413c01383e30aa606941e1845307b601cc40087c3058203ba078c04d1e5203c4026904f004e0f8c05280f30a5a0f0c0cb40f1809a413c7c5856f004e0f8c2a9806907ca40bc08987c31002160c58685e30cb60f0c23f8aef28420caa077c481207d02f62ef80bd049a10f49218085175a2e8a045c58d080e022a076c11b079102763fe809c81c303f407640d380060d2a068c003072102de0a18f168163000c9e8408f80062482043c0d10c85020e193814080fb0fc473440459056095a00cc0450031012642a8b0f10dd0116001930900fa14cc0a78209009a0124192832b008a18141f383b507721ad4033848d1156271c06983f3023901f60019309009a01242e29277024e165c192832b0a5a0114302829124161afc1fb404980060c9400185c70c5a000c2e386c3039a11cc63d83cf0ac2338431c807d004e013403488ed00920674311939480fb01f400185c70c721b0c0e6856108e631ec4608ce10106122c21b40838b4e01a4683804d027a28fc247891913620a640af80b080fb000c2e386390d8607342398c7b1182158467080690d36091454991831446023c531819f0cce0742032d24705d20962017c85f034e0b8c16c8950802f014c7964005800a01ca00ac069000631cc49085d51a160054a0983cf002e001c017802700ca33ec18d8269004e001c00185e3238619f437a8361055a0a0416882e1092101963278468805f000c221941315d5005e001844318e624842ea8d0b282600fc00383e5070a045c3fe824b004600bc091895b0262113c96a91c2802b005c032808300d201f4035871b0e26000ca0985d5002a042467393ef065e014c5a28086802f01ac38d806900ca020c03e87130dba000ca0985d5002e008c05b8117283e0ed457383f3064600442868e2120ee108496a906c80cb020c034806b0e36000ca0980e1016e507c042810719ce01a403e80032826234403240e18baa005409240838baa0054a008125238d01f6035871b0e261b742ea801500fa03f41b0835d01e204ec07f82ab028e042c0bc831480fb01ac38d87130dba000ca0985d5002a020c07b800704a20d841ae8c6505560c540fa824b076a0f9403e408380d6175400a80170e361c4c084810506c100a612a85a7068a07541a985a90106093c07780e1031a333c014856b119e0fec143829d1dea08ac6de40ef80d20c92070c083090a169c0ea8177078e093c1c0834506a60544467821708da086401181290b65020e07e803d0916061c1a2839f02f60d4c2d485a701c2) (ReplayFast.packedGroup 6 0x3b22004c24f00a9000e01d8045089e000c2e780690046299401a400388b200ec0018045011a0704127805501da008c05480c10e7e1cec39e85cb0e9a020c3a987f3009e0cfc27f80090a39013e018804f098604dc080816b00a100ee022806900460194026810505c603a2001c045000600ec03480230a5a0192003c03b00060114046801902b21ba436880d1047a0f3c033802300b2152c06b870b069a121c30d867d21c2029c003403b80060114046801902b21c542b880750d960164020803a80eb00642b8800b06a203e41bf8715008200f404980eb242a02b40b4403b8c32093c47240038c5a0114011800300d20192001c0450046023400180190e16044401286c509e60d441bf803b06ea01a407c8159098a01340718821050a369a01dc0f900460f3c46983af238607ec2b788010f1a03b407182d907f608042458001014e0322001c111004a1a6c02283cf003205643fe8c410136048407283ab0046000c1a880ed01f2038c173803300f201f40458e6280071ac401d8c41004a0eac055922b00ea0d5c0858003029904460228069022201340ac80f7023603e40b185fc8237052467d4115849603da088c62d01ae034a022c455008903b6034804c815b03e48c9811b01da090401287fd0159041e1738022820311bc07c40fd869e03e2038c06901fd015602a807081eb01bc33e407180e2113449e405588b2113c02a409b88b201a422a809a81d3299407c40e7820603e203bc07700b102be02484b7015d01de9ec8076817b4bc44db40ad803202b41fd82a1119d019606880ff00ca02f44f040c381863c4206dc0ad119e19848e140d78032139c33e40cd80323a6c72d82311b4d031e1a880f8818b00648488c571e79030e00c8fff0462380205fc0191b5a3b2c1188e60813f00647fa8dff04623c3204ec34301f1024600c8091000e08cc7a14089820e03e200bc019002e386c118905c80ff01bc2cf407b853a06ca003c0071c3501e61128285053a39ea03bc2b3020203e2039c09f014201dc474404b80960a1c14e8f1280973a5c1428e6680830d9c039816301ea0d9c039804b02c60754020842709f10106039836702c61f24401801900de093c9498041003206144e687cf247a200c0ea804b078e039403c93cf0f2a142c96a935b0246014c3694079803204544704041a5261f2407c80411492008c260404182c606143e480f900824f3c06589bd00f6009c1528a9309160b12039c0fd03ae04e424a406f80de0d14050406f8142052c57186dd281a0c4a02cc2a7057603e202bc45900d501361af844f009302fc226835e805f00bc22c80f28087008c2268035806a03e201bc03d0a5a008c00c848909160f9c07b8057076e0ed4074806907fe2e7c0928727019a07ac04e80f901ce00d617d806f12a9002e002800b006d00160118019006e0f0c00283cf009200d41f2804d0112010a026c65f0bca035c8504035804600dc33383cf003201241f28661214a001401a844503ce06f42ee80c3018e03143af90b901b61e343058f9b03fe0e3c11e82bd04f610a4068404983ce0124330866704ba4262024c1e70092197c12e90928093079c12e908e806f14b402e4023879e011c01b92650f721c8c3db878d0abe01640398395004e00640268023209e012414082dd00660aa40d28f8b0ade06fc586865b00f20af487381fd047a034422f8155063d01e630081450c120cf413c852103b5012601b8379008d008e02683cf006e016400c8e17008e49943e0876900e6413c26b901900920aa401181a4809309740234023850200cc0128047072a1cc402481c905fe4db40118110809b0f3c00c807900fe0134023407f80f2011c01b83cf24ca1f043b4805900e604b403f825d00420a040a28c0e80ff01e401b83cf008e4eec3984079808e00dc1e792650f7645042f28079120e098c03f803b148a3daa03fc3cf008e00dc2f28079120e375c118810880f310640234037808e0164039803700323ca4775807f1e4d0166023811f00d200641e7806100b21764398825d00f20a043e48dd704ce31da02cc047023e155c00c83cf083222ec3dc87231dd63c9c02c81be823f01a4013804700320f3c79492650f6e1ee487987d90e4604a4030873104ba0a048278f8b161a120c81f8047072a1224825898500f21f2470b88cf09ca0d7c81c84bd08c501e608f88e10b7601e40924129879e00647948027008e49943dc87231f1633d482740ab828e0c52047c0bf01560b64047400580e6073c00286611db1049e467829d07f501be22c806e801f0f6c4008411001d048e35286a30349048615887c8814b02942d5892880cb019442c411d847a0342022c4590135000e001804480cb000c03240bd800602f208bc00319fd0456001812e8227000c1d0410f80060a3a085c003052904260018780820b000c4b640ff80060c9207cc0030d3903de001832a81e7000c26c40f180062632077c003143503860018b4a81b3000c6a740d3800648ba068c00304ad02fe00189128177000c4b040b180062d1a057c003132102ae001894c814b000c49240958006266a047c00312b10216001899c80e3000c4a0406f80062cfa036c003149901ae0018a7e80ab000c576405180062d32027c00316bd00c60018bc68057032c1674015848e2fba004c13302d9001e0488dc28007)) (q (ReplayFast.packedGroup 6 0x16003800b0002012416c84b7000a00e45988956800b001c00090e70b9e264a001c0070002246c2e7892680030114005801700020114005801301d9000600384590212000c0008005247a00c42e78050802f041c0764001808a0004008c00d0016041c0264001808a00340004005800e01ac2e7806c80030044022844f009a002c01182d90002001407790e701c100160038b310b9e12dc0584001879e0014015851f0ade20043c68201071e000400e82b907ca0092009c2d900450046022800d000e042402285ab001e002c02185cf21ce2baa007c0190035003609580ec8017001c00480190212007c0058aa5006e01240068117098648ca006c013000d002e0038109003e003400584c3096a12fc02480ed12ee075c073863c801703fc076812b0022005c2d5844d000e03fc1e78019004604cc010802d005e003c2b780410586186400583e50229005e07484aa802303a404a400f805e005c0198010801b001c00c8109003e002401d80270036001c015800f0cbe03f404e80a5001a021430380ba807703a44cf80950b56006a00fc0070212002407480ff000e000c076803b007e00f436f80fd02561164077808921ce007c03f8076807f130c02b403b800e000c00c800f01fa113c0ce4013818e003e00380f500bd001e038804f003200ec07f800f0212008c4b78055002600fc107800700a500fe02c8a068077013c00c852d154a496c07f800f0096008c01f803b00c6004e2d5833b0025012e08e8a8715e218040258067019500ee05e803b0a01013e074804f01fd018e03182e31641018e50082d713d90186140808e80870a04021405f847a12ba02ec28108610166140830a80ab0a040874053850204fa025c281012e0152023c28109a500fe14080f2807b4f1407c403b850243e201cc2811ab900de61780f8806b08f410b4033855603e2002c0051ddd00be0028e6a805b00147b1402b800a3d62014c0051cc900960028f3c80430014779401d800a3d1a00dc0051eb5005e15880f8802b00147974013800a3cd2007c02301a201a40338013001e2a9492d83590c5e00ba009ca65001d00460028f63034a02dc0518ef2801f01a4027400d800a3122005c091002d001607f8069000a03e407f80230016007414b80530032008400681710082003c4da81e904521f3c05380dc801f001407c80ff0046002c00e800d0082034492d8058801b03fc011800501f2002c00e82970042014c142829f00320f3c04c8667001a0044009800f0046043427e839f21be1224089859d21ce301425d401180a600641e78e27034a0ddc82f400d81fe0f3c00c800501f2008c14b800b00a6026400e82850a5a004c006800f806a0ddc6fe400d8a5a496c030803d021a1c9c3008803012e0342005c0ff0046001407c800b006e03b4173805c8017003407f801100160f9400280f900460a741428019008e11fc242802d0b12012c019801b1d2a3a3c7498e910ab2199c0074011801a03fc1f28019000a03e492d810901ee092c3278126801b03fc0348005001a118401e801101f203fc01182850032005407682e7004a0714244803903d2030c04f80cf0052010c06c4029807a00ac26980a700523de201cc00501f2008c1428019079e292401f90e724fe26f42124025821a061c1a2839f138100560b980f901a226d44ef81e9002a0714167802b05a202cc24481a1016a1bbc07d862f0d51005602f8062801b03fc03480ff0046001407c81e7053a0a1400c83cf00ce003412780ed05ce0054037888d004a00cc00d8e8d1cde01e401c8c08804b4d1c2b5401581fe008c00280f9001a03b4173838106fe0a741428019079e00ec09380eb0199003607f80610046001407c81e700220a741428019079e043c4da89df03d20054006803300363a3474a8e6f0b5a199c15c400da1ce03440a28081004a3154298800d1ad60f3407283f5091d005607c812705060332008c0ff00d2001407f852d00ca120c230803d24b62a948ba80f900460a1400c848900c2046400a871916620dfc2e7824f010e170402a80ed03620b6408481e90186027c0678011068a00a4236827d040a3e92008c0a700223dda00ac061007a03441b083590c5e2e8c39380150795019607f806901fe496c002802300ce01940398b310b9e16e2039c0d1017200be06f802e80cb03fc552865b000a03e4011829d050a00641e7803b024e03349b682ff0e320dfc0ba4047800a03e4011829d050a00641e7800b005a00cc00d83c51b4d00fe7f98dff1a223dd201dc31b0e6a43343b08723007e49fc01d9212807f36b47648d111ce900d600280f9008e0a5c1428fe8803b0a5c03d401b86fa303a002c0050206001400c801b0916140c00e852d0212019407b80d30082092c06d401b800a03fc00d8a650082093c1e7828104ba00641f3810901ee034c5d980c5076a282a00dc0ff00462994032400581fe01a407f803507ca0014532847f003603dca108aea803700fc315847f090a15941f28019009e01cc06a802d003603da027c065004500d607f8069006900ee6218c7f185900d607f804d0032008c1e78281009e0974140803500760424333813301a602fc9f980a0809f013400c8023079e034411e825d009d016605c914e809f1cd401a803b0cce04cc60f8e7480773b148488f950bca274a01ad08f0266) (q (ReplayFast.packedGroup 2 0x3b409580f0800f001c00180ff0002002c38c805b001a005c0578061004d000e07f80110005001607f800b05ce03b2001c0ff004603fc006800702120004005804905b20024002800f0b56004c91e80030672038c00381090032002c00a8029068e011c01a805c802f173c0034013800e00044cf85cf12b9) (ReplayFast.packedGroup 0 0x80ff0006001c04a8005004e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32070 : (runProg 6 (evenMask 217) (s32070,get4 s32070 0) p32070).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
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
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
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
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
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
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h40 h48 h68 h72 h84 h86 h88 h102 h104 h106 h108 h112
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u68 Z1002 68) 84) 88)
  have u82 := (R u88 (R u84 (R u68 Z1008 68) 84) 88)
  have u92 := (R u88 (R u84 (R u68 Z1013 68) 84) 88)
  have u116 := (R u88 (R u84 (R u68 Z1015 68) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s32070 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3793,(R Z7626 u108 108),(R u1 Z3 1)⟩,⟨(R Z941 u20 20),Z5011,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1923,(R Z6092 u116 116),Z1923,Z1923⟩,⟨(R u113 Z2947 113),(R Z6966 u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4110,(R Z7736 u108 108),(R u65 Z237 65)⟩,⟨Z1288,Z5192,Z1288,Z1288⟩,⟨(R u106 Z2171 106),(R (R Z6246 u83 83) u92 92),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u63 Z3136 63),Z7072,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u106 Z500 106),Z4730,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1479,(R Z5523 u102 102),Z1479,Z1479⟩,⟨Z2368,(R Z6458 u92 92),Z2368,Z2368⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z7198 u82 82),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨Z712,(R (R Z4870 u72 72) u102 102),Z712,Z712⟩,⟨(R u88 Z1647 88),(R Z5753 u102 102),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R Z2669 u20 20),(R Z6674 u108 108),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3538,(R (R Z7334 u83 83) u92 92),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3845,(R (R Z7647 u92 92) u108 108),(R u65 Z26 65)⟩,⟨Z1081,Z5049,Z1081,Z1081⟩,⟨(R u40 Z1940 40),Z6130,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R Z2991 u42 42),Z6988,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),(R Z4266 u86 86),(R Z7790 u108 108),(R (R (R Z297 u72 72) u86 86) u102 102)⟩,⟨Z1304,(R (R Z5343 u86 86) u102 102),Z1304,Z1304⟩,⟨(R Z2214 u47 47),(R (R Z6284 u83 83) u116 116),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3195,(R Z7108 u92 92),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z551 79),(R Z4758 u72 72),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1505,Z5580,Z1505,Z1505⟩,⟨(R u49 Z2510 49),Z6496,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3319,(R (R Z7230 u82 82) u92 92),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z743 79),(R Z4905 u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u106 Z1752 106),(R Z5793 u102 102),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2744 113),(R Z6884 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3595,Z7412,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3881,(R (R Z7678 u92 92) u108 108),(R u65 Z66 65)⟩,⟨Z1142,Z5104,Z1142,Z1142⟩,⟨(R u48 (R u40 Z2032 40) 48),(R (R Z6170 u82 82) u83 83),(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨(R u63 Z3024 63),(R Z7013 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z374 u4 4) u24 24),Z4419,(R Z7848 u108 108),(R (R Z374 u4 4) u24 24)⟩,⟨Z1344,(R Z5381 u86 86),Z1344,Z1344⟩,⟨(R u48 Z2260 48),Z6328,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3220,Z7127,Z3220,Z3220⟩⟩,⟨⟨(R u15 Z621 15),(R Z4810 u72 72),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1525,(R Z5623 u102 102),Z1525,Z1525⟩,⟨(R u113 Z2533 113),(R Z6550 u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3395,(R (R Z7254 u82 82) u116 116),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z760 15),(R Z4951 u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1809,Z5855,Z1809,Z1809⟩,⟨(R Z2800 u102 102),(R Z6906 u82 82),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3641,(R Z7441 u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z177 68) 84),(R Z4018 u72 72),(R Z7700 u108 108),(R u84 (R u68 Z177 68) 84)⟩,⟨Z1247,(R Z5148 u102 102),Z1247,Z1247⟩,⟨Z2096,(R Z6210 u82 82),Z2096,Z2096⟩,⟨Z3087,(R Z7043 u82 82),Z3087,Z3087⟩⟩,⟨⟨Z459,Z4546,Z459,Z459⟩,⟨Z1404,Z5432,Z1404,Z1404⟩,⟨Z2330,Z6426,Z2330,Z2330⟩,⟨(R u127 Z3250 127),(R Z7170 u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z689,(R Z4846 u72 72),Z689,Z689⟩,⟨(R Z1552 u86 86),Z5707,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R u113 Z2572 113),Z6608,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3489,(R Z7289 u82 82),Z3489,Z3489⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4981,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1832,Z6052,Z1832,Z1832⟩,⟨Z2855,(R Z6930 u83 83),Z2855,Z2855⟩,⟨Z3706,(R Z7574 u92 92),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3799,Z7632,(R u1 Z7 1)⟩,⟨Z1038,(R Z5021 u102 102),Z1038,Z1038⟩,⟨(R u40 Z1928 40),Z6100,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u113 Z2956 113),(R Z6972 u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z247,Z4134,(R Z7745 u116 116),Z247⟩,⟨Z1292,(R Z5316 u86 86),Z1292,Z1292⟩,⟨(R u106 Z2181 106),(R Z6254 u83 83),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u127 Z3152 127),(R Z7095 u92 92),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u106 Z505 106),(R Z4740 u72 72),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1483,(R Z5533 u102 102),Z1483,Z1483⟩,⟨Z2384,(R Z6470 u92 92),Z2384,Z2384⟩,⟨(R u63 Z3271 63),(R (R Z7215 u82 82) u92 92),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z717,(R (R Z4875 u72 72) u102 102),Z717,Z717⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5759 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2673 u20 20),(R Z6682 u108 108),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3553,(R (R (R Z7340 u83 83) u92 92) u116 116),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3854,(R (R Z7655 u92 92) u108 108),(R u65 Z31 65)⟩,⟨Z1085,(R Z5074 u86 86),Z1085,Z1085⟩,⟨Z1944,Z6140,Z1944,Z1944⟩,⟨Z2998,Z6992,Z2998,Z2998⟩⟩,⟨⟨(R u15 Z308 15),(R Z4290 u86 86),(R Z7805 u116 116),(R u15 Z308 15)⟩,⟨Z1308,(R Z5353 u86 86),Z1308,Z1308⟩,⟨(R Z2236 u108 108),(R Z6292 u83 83),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3201,(R Z7114 u92 92),Z3201,Z3201⟩⟩,⟨⟨Z562,(R Z4767 u72 72),Z562,Z562⟩,⟨Z1509,Z5596,Z1509,Z1509⟩,⟨(R u49 Z2518 49),(R Z6514 u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3325,(R (R Z7236 u82 82) u92 92),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z747 79),(R Z4912 u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1774,(R Z5805 u102 102),Z1774,Z1774⟩,⟨Z2767,(R Z6889 u92 92),Z2767,Z2767⟩,⟨Z3614,(R Z7423 u92 92),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3895 u72 72),(R (R Z7682 u92 92) u116 116),(R u1 Z100 1)⟩,⟨(R u88 Z1159 88),Z5116,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u40 Z2040 40),(R Z6182 u82 82),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u127 Z3049 127),(R (R Z7028 u108 108) u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z420 1),Z4458,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1361,(R (R Z5387 u86 86) u102 102),Z1361,Z1361⟩,⟨Z2295,Z6336,Z2295,Z2295⟩,⟨Z3224,(R Z7134 u116 116),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4817 u72 72) u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1532,Z5645,Z1532,Z1532⟩,⟨(R u113 Z2540 113),(R Z6558 u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3418,(R (R Z7262 u82 82) u116 116),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z764 15),Z4966,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1814,(R Z5886 u82 82),Z1814,Z1814⟩,⟨(R (R Z2804 u86 86) u102 102),(R (R Z6912 u82 82) u108 108),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3649,Z7464,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z187 68) 84),(R Z4038 u72 72),(R Z7709 u116 116),(R u84 (R u68 Z187 68) 84)⟩,⟨Z1259,Z5156,Z1259,Z1259⟩,⟨(R Z2108 u42 42),(R Z6218 u82 82),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3093,(R (R Z7050 u82 82) u116 116),Z3093,Z3093⟩⟩,⟨⟨(R Z483 u42 42),Z4565,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1413,(R Z5464 u102 102),Z1413,Z1413⟩,⟨Z2344,Z6434,Z2344,Z2344⟩,⟨(R u127 Z3254 127),(R (R Z7175 u82 82) u83 83),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z694,(R Z4851 u72 72),Z694,Z694⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5717 u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2594,(R Z6618 u116 116),Z2594,Z2594⟩,⟨Z3496,(R Z7294 u83 83),Z3496,Z3496⟩⟩,⟨⟨Z881,Z4988,Z881,Z881⟩,⟨Z1873,Z6062,Z1873,Z1873⟩,⟨(R u88 Z2900 88),Z6935,(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3745,Z7578,Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3813,(R Z7637 u92 92),(R u1 Z13 1)⟩,⟨Z1064,(R Z5027 u102 102),Z1064,Z1064⟩,⟨Z1932,(R Z6108 u83 83),Z1932,Z1932⟩,⟨Z2972,(R (R Z6977 u92 92) u108 108),Z2972,Z2972⟩⟩,⟨⟨Z263,(R Z4154 u102 102),(R Z7761 u108 108),Z263⟩,⟨Z1296,(R Z5330 u86 86),Z1296,Z1296⟩,⟨(R (R u106 Z2185 106) u108 108),(R Z6264 u83 83),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u127 Z3163 127),Z7099,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4745 u72 72),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1496,Z5541,Z1496,Z1496⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6480 u92 92),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3291 127),(R (R Z7222 u82 82) u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z721,(R Z4891 u72 72),Z721,Z721⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5765,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2719 49),(R Z6692 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3560,(R Z7349 u83 83),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3864,(R Z7659 u92 92),(R u1 Z41 1)⟩,⟨Z1095,(R Z5078 u86 86),Z1095,Z1095⟩,⟨Z1989,Z6154,Z1989,Z1989⟩,⟨(R u106 Z3005 106),(R Z6998 u116 116),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4308 u86 86),(R Z7811 u108 108),(R u15 Z318 15)⟩,⟨Z1333,(R (R Z5364 u86 86) u102 102),Z1333,Z1333⟩,⟨Z2241,(R Z6304 u92 92),Z2241,Z2241⟩,⟨Z3210,Z7118,Z3210,Z3210⟩⟩,⟨⟨Z578,(R (R Z4789 u72 72) u86 86),Z578,Z578⟩,⟨Z1513,Z5603,Z1513,Z1513⟩,⟨(R u113 Z2525 113),(R Z6524 u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3372,(R Z7244 u82 82),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z751 79),(R Z4938 u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1788,(R Z5810 u102 102),Z1788,Z1788⟩,⟨Z2774,Z6897,Z2774,Z2774⟩,⟨Z3618,(R Z7430 u92 92),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z3986 u72 72) u86 86),(R Z7687 u92 92),(R u1 Z104 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z5127,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u40 Z2046 40),(R Z6190 u82 82),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u127 Z3057 127),Z7032,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4474,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1389 u83 83) u92 92),(R Z5406 u86 86),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨Z2312,Z6348,Z2312,Z2312⟩,⟨Z3228,(R Z7149 u116 116),Z3228,Z3228⟩⟩,⟨⟨(R u79 Z657 79),(R Z4827 u72 72),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1539,(R Z5654 u102 102),Z1539,Z1539⟩,⟨(R u49 Z2544 49),Z6566,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3451,(R Z7270 u82 82),Z3451,Z3451⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z4971,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R u40 Z1819 40),Z6030,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u127 Z2834 127),(R Z6916 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3665,Z7484,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4050,(R Z7725 u108 108),(R u1 Z201 1)⟩,⟨Z1265,(R Z5162 u102 102),Z1265,Z1265⟩,⟨(R u106 Z2115 106),(R Z6226 u82 82),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R (R Z3119 u92 92) u116 116),(R (R Z7056 u83 83) u92 92),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨Z488,(R Z4610 u102 102),Z488,Z488⟩,⟨Z1447,Z5509,Z1447,Z1447⟩,⟨(R u48 Z2350 48),Z6442,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u127 Z3258 127),(R (R (R Z7185 u82 82) u83 83) u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z702,(R Z4858 u72 72),Z702,Z702⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5723 u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2607 49),(R Z6654 u108 108),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3506,(R (R Z7320 u83 83) u92 92),Z3506,Z3506⟩⟩,⟨⟨(R Z888 u20 20),Z5001,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1911,Z6070,Z1911,Z1911⟩,⟨(R u49 Z2920 49),(R Z6941 u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3759,Z7587,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R Z7641 u92 92),(R u65 Z21 65)⟩,⟨(R Z1071 u86 86),Z5035,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u40 Z1936 40),Z6120,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2987,(R Z6981 u92 92),Z2987,Z2987⟩⟩,⟨⟨Z272,(R Z4258 u86 86),(R Z7767 u116 116),Z272⟩,⟨Z1300,(R Z5339 u86 86),Z1300,Z1300⟩,⟨Z2189,(R (R Z6276 u83 83) u108 108),Z2189,Z2189⟩,⟨Z3175,(R Z7104 u116 116),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4752 u72 72) u86 86),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1501,(R Z5554 u102 102),Z1501,Z1501⟩,⟨(R u48 Z2467 48),(R Z6488 u92 92),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨(R u127 Z3297 127),(R Z7226 u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4897 u72 72),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1734 u42 42),Z5781,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2733 113),(R Z6704 u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3585,(R (R Z7395 u83 83) u116 116),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3874,(R Z7665 u92 92),(R u1 Z45 1)⟩,⟨(R Z1100 u24 24),Z5089,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R Z2024 u104 104),Z6162,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u106 Z3010 106),(R Z7006 u116 116),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4386 u102 102),(R Z7841 u116 116),(R u79 Z343 79)⟩,⟨(R Z1339 u82 82),(R Z5374 u86 86),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2250,Z6312,Z2250,Z2250⟩,⟨Z3215,(R Z7123 u108 108),Z3215,Z3215⟩⟩,⟨⟨(R u68 Z593 68),(R (R Z4797 u72 72) u86 86),(R u68 Z593 68),(R u68 Z593 68)⟩,⟨Z1517,(R Z5608 u102 102),Z1517,Z1517⟩,⟨(R u113 Z2529 113),Z6538,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3380,(R Z7248 u82 82),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z755 79),(R Z4942 u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1798,Z5825,Z1798,Z1798⟩,⟨Z2778,(R (R Z6901 u82 82) u83 83),Z2778,Z2778⟩,⟨Z3633,Z7434,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4002 u72 72),Z7693,(R u65 Z127 65)⟩,⟨Z1235,Z5138,Z1235,Z1235⟩,⟨(R u48 (R u40 Z2050 40) 48),(R Z6198 u82 82),(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨Z3068,(R Z7038 u82 82),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z449 65),Z4506,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1397,(R Z5417 u86 86),Z1397,Z1397⟩,⟨Z2326,Z6408,Z2326,Z2326⟩,⟨(R u63 Z3238 63),(R (R Z7164 u108 108) u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z671,(R Z4835 u72 72),Z671,Z671⟩,⟨(R Z1548 u86 86),(R Z5679 u102 102),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u49 Z2548 49),(R Z6584 u108 108),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3462,(R (R (R Z7284 u82 82) u108 108) u116 116),Z3462,Z3462⟩⟩,⟨⟨(R (R Z810 u72 72) u112 112),Z4977,(R (R Z810 u72 72) u112 112),(R (R Z810 u72 72) u112 112)⟩,⟨(R u40 Z1824 40),(R Z6038 u83 83),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u127 Z2847 127),(R Z6921 u83 83),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3697,(R Z7567 u92 92),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4078,Z7729,(R u65 Z226 65)⟩,⟨Z1283,Z5178,Z1283,Z1283⟩,⟨(R u106 Z2167 106),(R Z6234 u83 83),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R (R (R Z3123 u92 92) u108 108) u116 116),(R Z7067 u83 83),(R (R (R Z3123 u92 92) u108 108) u116 116),(R (R (R Z3123 u92 92) u108 108) u116 116)⟩⟩,⟨⟨Z496,Z4704,Z496,Z496⟩,⟨Z1468,Z5518,Z1468,Z1468⟩,⟨Z2358,(R Z6450 u92 92),Z2358,Z2358⟩,⟨(R u127 Z3263 127),(R Z7191 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z708,(R Z4865 u72 72),Z708,Z708⟩,⟨Z1629,Z5742,Z1629,Z1629⟩,⟨(R u113 Z2634 113),(R Z6664 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3527,(R Z7330 u83 83),Z3527,Z3527⟩⟩,⟨⟨Z936,Z5006,Z936,Z936⟩,⟨(R Z1918 u102 102),(R Z6084 u108 108),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2932 49),Z6945,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3765,Z7604,Z3765,Z3765⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3794,Z7629,(R u1 Z4 1)⟩,⟨Z1023,(R Z5012 u102 102),Z1023,Z1023⟩,⟨(R u40 Z1925 40),Z6094,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u113 Z2952 113),(R Z6968 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z238 65),Z4114,(R Z7738 u116 116),(R u65 Z238 65)⟩,⟨Z1289,(R Z5313 u86 86),Z1289,Z1289⟩,⟨(R u106 Z2172 106),(R (R Z6248 u83 83) u92 92),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3137 63),(R Z7079 u116 116),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u106 Z501 106),(R (R Z4735 u72 72) u86 86),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1480,Z5526,Z1480,Z1480⟩,⟨(R Z2373 u42 42),(R Z6460 u92 92),(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R u63 Z3268 63),(R (R Z7199 u82 82) u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z714,(R (R Z4871 u72 72) u102 102),Z714,Z714⟩,⟨(R Z1655 u92 92),(R Z5755 u102 102),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R Z2670 u20 20),(R Z6676 u108 108),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3539,(R (R Z7337 u83 83) u92 92),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3847,(R Z7648 u92 92),(R u65 Z28 65)⟩,⟨Z1082,Z5050,Z1082,Z1082⟩,⟨Z1941,Z6132,Z1941,Z1941⟩,⟨Z2992,(R Z6989 u116 116),Z2992,Z2992⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4267 u86 86),(R Z7794 u116 116),(R (R Z298 u86 86) u102 102)⟩,⟨Z1305,(R Z5350 u86 86),Z1305,Z1305⟩,⟨Z2229,(R Z6286 u83 83),Z2229,Z2229⟩,⟨Z3196,(R Z7109 u92 92),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4759 u72 72) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1506,Z5585,Z1506,Z1506⟩,⟨(R u49 Z2511 49),Z6500,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3320,(R (R (R Z7233 u82 82) u92 92) u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z744 79),Z4907,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u106 Z1753 106),(R Z5794 u102 102),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2745 113),(R Z6885 u83 83),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3596,Z7419,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3882,(R (R (R Z7679 u92 92) u108 108) u116 116),(R u65 Z68 65)⟩,⟨(R Z1153 u24 24),(R Z5106 u102 102),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u48 (R u40 Z2035 40) 48),(R (R Z6172 u82 82) u83 83),(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨(R u63 Z3025 63),Z7014,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z406,Z4422,(R Z7852 u116 116),Z406⟩,⟨Z1349,(R (R Z5382 u86 86) u102 102),Z1349,Z1349⟩,⟨(R u48 Z2261 48),(R Z6330 u108 108),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3221,Z7129,Z3221,Z3221⟩⟩,⟨⟨(R u15 Z622 15),(R Z4813 u72 72),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1527,(R Z5624 u102 102),Z1527,Z1527⟩,⟨(R u113 Z2534 113),(R Z6552 u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3397,(R Z7255 u82 82),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z761 15),Z4955,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1810,Z5860,Z1810,Z1810⟩,⟨(R Z2801 u86 86),(R Z6907 u82 82),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3642,Z7442,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z181 68) 84),(R Z4020 u72 72),Z7701,(R u84 (R u68 Z181 68) 84)⟩,⟨Z1248,Z5151,Z1248,Z1248⟩,⟨(R Z2104 u42 42),(R Z6212 u82 82),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3088,(R Z7045 u82 82),Z3088,Z3088⟩⟩,⟨⟨Z471,Z4550,Z471,Z471⟩,⟨Z1406,Z5438,Z1406,Z1406⟩,⟨Z2338,Z6428,Z2338,Z2338⟩,⟨(R u127 Z3251 127),(R Z7171 u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z690,(R Z4848 u72 72),Z690,Z690⟩,⟨Z1553,(R Z5708 u102 102),Z1553,Z1553⟩,⟨(R u113 Z2573 113),(R Z6610 u108 108),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3491,(R (R Z7290 u82 82) u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4982 u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u40 Z1835 40),(R Z6054 u92 92),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2859,(R Z6931 u83 83),Z2859,Z2859⟩,⟨Z3722,(R (R Z7575 u92 92) u116 116),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3800,(R Z7633 u92 92),(R u1 Z9 1)⟩,⟨Z1046,(R Z5023 u102 102),Z1046,Z1046⟩,⟨Z1929,(R Z6102 u82 82),Z1929,Z1929⟩,⟨(R u113 Z2958 113),(R Z6973 u92 92),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z259,Z4138,Z7746,Z259⟩,⟨Z1293,(R Z5327 u86 86),Z1293,Z1293⟩,⟨(R u106 Z2182 106),(R Z6256 u83 83),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3153 127),Z7096,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z506,(R Z4741 u72 72),Z506,Z506⟩,⟨Z1490,Z5534,Z1490,Z1490⟩,⟨(R u106 Z2393 106),(R Z6472 u92 92),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z7216 u82 82),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨Z718,(R Z4877 u72 72),Z718,Z718⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5760 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2700,(R Z6684 u108 108),Z2700,Z2700⟩,⟨Z3555,(R (R Z7341 u83 83) u92 92),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3860,(R Z7656 u92 92),(R u65 Z34 65)⟩,⟨Z1086,(R Z5075 u86 86),Z1086,Z1086⟩,⟨Z1977,Z6148,Z1977,Z1977⟩,⟨(R u106 Z3001 106),Z6993,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4294 u86 86),(R Z7808 u108 108),(R u15 Z314 15)⟩,⟨Z1320,(R (R Z5354 u86 86) u102 102),Z1320,Z1320⟩,⟨(R Z2237 u108 108),Z6298,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3203,(R (R Z7115 u92 92) u116 116),Z3203,Z3203⟩⟩,⟨⟨Z565,(R (R Z4785 u72 72) u86 86),Z565,Z565⟩,⟨Z1510,Z5598,Z1510,Z1510⟩,⟨(R u49 Z2521 49),(R Z6516 u108 108),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3326,(R (R Z7237 u82 82) u92 92),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z748 79),Z4916,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1782,(R Z5806 u102 102),Z1782,Z1782⟩,⟨Z2768,Z6890,Z2768,Z2768⟩,⟨Z3615,(R Z7424 u92 92),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3911 u86 86),(R Z7683 u92 92),(R u1 Z101 1)⟩,⟨Z1171,(R Z5118 u102 102),Z1171,Z1171⟩,⟨(R u48 (R u40 Z2041 40) 48),(R Z6184 u82 82),(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,⟨(R u127 Z3050 127),(R Z7029 u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4462,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1364,(R (R Z5388 u86 86) u102 102),Z1364,Z1364⟩,⟨Z2300,(R Z6338 u116 116),Z2300,Z2300⟩,⟨Z3225,Z7135,Z3225,Z3225⟩⟩,⟨⟨(R u79 Z647 79),(R Z4818 u72 72),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1533,Z5650,Z1533,Z1533⟩,⟨Z2541,(R Z6560 u116 116),Z2541,Z2541⟩,⟨Z3420,(R Z7263 u82 82),Z3420,Z3420⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),Z4968,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1815,(R Z5890 u83 83),Z1815,Z1815⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z6913 u82 82),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3651,Z7466,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u72 72),(R Z4040 u72 72),Z7719,(R (R u68 Z189 68) u72 72)⟩,⟨Z1260,(R Z5157 u102 102),Z1260,Z1260⟩,⟨(R u106 Z2110 106),(R Z6220 u82 82),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3094,(R Z7051 u82 82),Z3094,Z3094⟩⟩,⟨⟨(R Z484 u42 42),Z4580,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R Z1415 u20 20),(R Z5473 u102 102),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨Z2345,Z6436,Z2345,Z2345⟩,⟨(R u127 Z3255 127),(R (R (R Z7176 u82 82) u83 83) u92 92),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z695,(R Z4854 u72 72),Z695,Z695⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5719 u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2595 49),(R Z6620 u116 116),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3498,(R (R Z7295 u83 83) u92 92),Z3498,Z3498⟩⟩,⟨⟨(R Z885 u20 20),Z4989,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1885,Z6064,Z1885,Z1885⟩,⟨(R (R Z2906 u104 104) u116 116),Z6936,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,⟨Z3746,(R Z7583 u108 108),Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3814,(R (R Z7638 u92 92) u108 108),(R u1 Z18 1)⟩,⟨Z1065,(R Z5028 u102 102),Z1065,Z1065⟩,⟨Z1933,Z6110,Z1933,Z1933⟩,⟨Z2978,(R Z6978 u92 92),Z2978,Z2978⟩⟩,⟨⟨Z264,Z4178,(R Z7762 u108 108),Z264⟩,⟨Z1297,(R (R Z5331 u86 86) u102 102),Z1297,Z1297⟩,⟨(R (R u106 Z2186 106) u108 108),(R Z6270 u83 83),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u127 Z3164 127),Z7101,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4748 u72 72),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1497,(R Z5542 u102 102),Z1497,Z1497⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6482 u92 92) u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3292 127),(R Z7223 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z722,(R Z4892 u72 72),Z722,Z722⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5766,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2727 113),Z6696,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3561,(R Z7351 u83 83),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3866,(R (R Z7662 u92 92) u108 108),(R u1 Z42 1)⟩,⟨Z1096,(R (R Z5079 u86 86) u102 102),Z1096,Z1096⟩,⟨Z1990,Z6156,Z1990,Z1990⟩,⟨(R u106 Z3007 106),Z6999,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4310 u86 86),(R Z7812 u116 116),(R u15 Z320 15)⟩,⟨(R (R Z1335 u82 82) u92 92),(R Z5371 u86 86),(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨(R u48 Z2247 48),Z6306,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3211,Z7119,Z3211,Z3211⟩⟩,⟨⟨Z581,(R (R (R Z4790 u72 72) u86 86) u102 102),Z581,Z581⟩,⟨Z1514,Z5605,Z1514,Z1514⟩,⟨(R u113 Z2526 113),Z6526,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3375,(R (R Z7245 u82 82) u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z752 79),(R Z4939 u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1789,(R Z5814 u102 102),Z1789,Z1789⟩,⟨Z2775,(R Z6898 u116 116),Z2775,Z2775⟩,⟨Z3619,(R (R Z7431 u92 92) u116 116),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z3990 u72 72),Z7688,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u88 Z1217 88),Z5128,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u48 (R u40 Z2047 40) 48),(R Z6192 u82 82),(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨(R u127 Z3061 127),(R Z7034 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4478 u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1390 u92 92),(R Z5407 u86 86),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2313,(R Z6402 u92 92),Z2313,Z2313⟩,⟨Z3229,Z7151,Z3229,Z3229⟩⟩,⟨⟨(R u79 Z658 79),(R Z4828 u72 72),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1542,Z5662,Z1542,Z1542⟩,⟨(R u49 Z2545 49),Z6568,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3452,(R (R Z7278 u82 82) u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z785 79),Z4973,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1820,Z6032,Z1820,Z1820⟩,⟨(R u127 Z2837 127),(R Z6917 u83 83),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3666,Z7485,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4058 u86 86),(R Z7726 u108 108),(R u1 Z213 1)⟩,⟨Z1268,(R Z5163 u102 102),Z1268,Z1268⟩,⟨(R u106 Z2116 106),(R Z6228 u82 82),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R (R Z3120 u92 92) u108 108),(R Z7057 u83 83),(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨(R u106 Z489 106),(R Z4614 u102 102),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1452,Z5510,Z1452,Z1452⟩,⟨(R u48 Z2351 48),Z6444,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u127 Z3259 127),(R (R Z7186 u82 82) u83 83),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z703,(R (R Z4859 u72 72) u102 102),Z703,Z703⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5724 u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2609 49),(R Z6656 u108 108),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3517,(R Z7321 u83 83),Z3517,Z3517⟩⟩,⟨⟨Z889,Z5002,Z889,Z889⟩,⟨Z1912,Z6072,Z1912,Z1912⟩,⟨(R u49 Z2921 49),Z6942,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3761,(R Z7594 u116 116),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3830,(R Z7642 u92 92),(R u65 Z22 65)⟩,⟨(R Z1072 u86 86),Z5044,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u40 Z1937 40),(R Z6124 u92 92),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R Z2988 u42 42),Z6982,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R Z4259 u86 86),Z7768,(R (R Z294 u72 72) u86 86)⟩,⟨Z1301,(R Z5340 u86 86),Z1301,Z1301⟩,⟨Z2191,(R Z6278 u83 83),Z2191,Z2191⟩,⟨Z3177,Z7105,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z544 79),(R Z4755 u72 72),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1502,(R Z5556 u102 102),Z1502,Z1502⟩,⟨(R u48 (R u40 Z2468 40) 48),(R Z6490 u92 92),(R u48 (R u40 Z2468 40) 48),(R u48 (R u40 Z2468 40) 48)⟩,⟨(R u127 Z3299 127),(R (R Z7227 u82 82) u92 92),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z738 15),(R Z4901 u72 72),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1735,Z5786,Z1735,Z1735⟩,⟨(R u113 Z2738 113),(R Z6706 u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3589,(R (R Z7396 u83 83) u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3875,(R Z7666 u92 92),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1102 u24 24),(R Z5093 u102 102),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R Z2025 u104 104),Z6164,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u106 Z3011 106),Z7007,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4387 u102 102),Z7842,(R u79 Z344 79)⟩,⟨(R (R Z1340 u82 82) u92 92),(R Z5376 u86 86),(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨Z2251,Z6314,Z2251,Z2251⟩,⟨Z3216,Z7124,Z3216,Z3216⟩⟩,⟨⟨(R u68 Z602 68),(R (R Z4798 u72 72) u86 86),(R u68 Z602 68),(R u68 Z602 68)⟩,⟨Z1518,Z5615,Z1518,Z1518⟩,⟨(R u113 Z2530 113),Z6540,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3392,(R Z7249 u82 82),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4943 u86 86) u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1799,Z5826,Z1799,Z1799⟩,⟨Z2779,(R Z6902 u82 82),Z2779,Z2779⟩,⟨Z3635,Z7436,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4006 u72 72),(R Z7694 u116 116),(R u65 Z129 65)⟩,⟨Z1236,(R Z5139 u102 102),Z1236,Z1236⟩,⟨(R u40 Z2053 40),(R Z6200 u82 82),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨Z3071,(R Z7040 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z450 65),Z4510,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1398,Z5426,Z1398,Z1398⟩,⟨Z2327,Z6410,Z2327,Z2327⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z7165 u108 108),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨Z676,(R Z4836 u72 72),Z676,Z676⟩,⟨Z1549,Z5696,Z1549,Z1549⟩,⟨(R u49 Z2549 49),Z6588,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3465,(R (R Z7285 u82 82) u108 108),Z3465,Z3465⟩⟩,⟨⟨Z811,Z4978,Z811,Z811⟩,⟨Z1826,(R Z6040 u83 83),Z1826,Z1826⟩,⟨(R u127 Z2849 127),(R Z6926 u83 83),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3701,(R Z7570 u92 92),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4082,(R Z7730 u116 116),(R u65 Z227 65)⟩,⟨Z1285,Z5185,Z1285,Z1285⟩,⟨(R u106 Z2168 106),(R Z6236 u83 83),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3124,Z7069,Z3124,Z3124⟩⟩,⟨⟨Z497,Z4706,Z497,Z497⟩,⟨Z1470,Z5519,Z1470,Z1470⟩,⟨(R u48 Z2362 48),(R Z6452 u92 92),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3264,(R Z7192 u82 82),Z3264,Z3264⟩⟩,⟨⟨Z709,(R Z4866 u72 72),Z709,Z709⟩,⟨(R Z1630 u24 24),Z5750,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R (R Z2645 u83 83) u116 116),Z6668,(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3528,(R Z7331 u83 83),Z3528,Z3528⟩⟩,⟨⟨Z937,Z5007,Z937,Z937⟩,⟨(R Z1919 u102 102),Z6086,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2940 113),(R Z6959 u92 92),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3767,Z7611,Z3767,Z3767⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3795,(R Z7630 u116 116),(R u1 Z5 1)⟩,⟨Z1025,Z5015,Z1025,Z1025⟩,⟨(R u40 Z1926 40),Z6096,(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u113 Z2953 113),Z6970,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4118,(R Z7743 u108 108),(R u65 Z239 65)⟩,⟨Z1290,(R Z5314 u86 86),Z1290,Z1290⟩,⟨(R u106 Z2179 106),(R Z6250 u83 83),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u63 Z3140 63),Z7080,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4737 u72 72),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1481,Z5531,Z1481,Z1481⟩,⟨(R u106 Z2380 106),(R Z6462 u92 92),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u63 Z3269 63),(R Z7200 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z715,(R (R Z4873 u72 72) u102 102),Z715,Z715⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5756 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2671 u20 20),(R (R Z6678 u108 108) u116 116),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3540,(R (R (R Z7338 u83 83) u92 92) u108 108),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3848,(R (R Z7649 u92 92) u116 116),(R u65 Z29 65)⟩,⟨Z1083,Z5054,Z1083,Z1083⟩,⟨Z1942,Z6136,Z1942,Z1942⟩,⟨(R u106 Z2994 106),Z6990,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u86 86) u102 102),(R Z4270 u86 86),(R Z7795 u116 116),(R (R (R Z299 u72 72) u86 86) u102 102)⟩,⟨Z1306,(R Z5351 u86 86),Z1306,Z1306⟩,⟨Z2230,(R Z6288 u83 83),Z2230,Z2230⟩,⟨Z3197,(R Z7110 u92 92),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z556 79),(R Z4765 u72 72),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1507,Z5587,Z1507,Z1507⟩,⟨(R u49 Z2514 49),Z6504,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3322,(R (R Z7234 u82 82) u92 92),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z745 79),Z4908,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1761 u102 102),(R Z5795 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2750,Z6886,Z2750,Z2750⟩,⟨Z3602,Z7421,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3885,(R (R Z7680 u92 92) u108 108),(R u65 Z70 65)⟩,⟨(R Z1154 u24 24),Z5110,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u48 (R u40 Z2038 40) 48),(R Z6174 u82 82),(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨(R u63 Z3037 63),(R Z7024 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4426,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1355,(R (R Z5384 u86 86) u102 102),Z1355,Z1355⟩,⟨Z2262,(R Z6332 u108 108),Z2262,Z2262⟩,⟨Z3222,(R Z7132 u108 108),Z3222,Z3222⟩⟩,⟨⟨(R u15 Z634 15),(R Z4815 u72 72),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1529,Z5630,Z1529,Z1529⟩,⟨(R u113 Z2536 113),Z6554,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3412,(R Z7256 u82 82),Z3412,Z3412⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z4960,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1812,Z5862,Z1812,Z1812⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6908 u82 82),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3644,Z7451,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 Z182 68),(R Z4026 u72 72),(R Z7702 u116 116),(R u68 Z182 68)⟩,⟨Z1256,Z5152,Z1256,Z1256⟩,⟨(R Z2105 u42 42),(R (R Z6214 u82 82) u108 108),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3089,(R (R Z7048 u82 82) u108 108),Z3089,Z3089⟩⟩,⟨⟨Z480,(R Z4554 u102 102),Z480,Z480⟩,⟨Z1407,Z5442,Z1407,Z1407⟩,⟨Z2342,(R Z6430 u108 108),Z2342,Z2342⟩,⟨(R u127 Z3252 127),Z7172,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z691,(R Z4849 u72 72),Z691,Z691⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5715,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2575 113),(R Z6612 u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3493,(R (R Z7291 u82 82) u116 116),Z3493,Z3493⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4983,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u68 Z1848 68),(R Z6056 u92 92),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u40 Z2871 40),Z6933,(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3729,(R Z7576 u92 92),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3810,(R Z7634 u92 92),(R u1 Z11 1)⟩,⟨Z1048,(R Z5024 u102 102),Z1048,Z1048⟩,⟨Z1930,(R Z6104 u82 82),Z1930,Z1930⟩,⟨Z2961,(R Z6974 u92 92),Z2961,Z2961⟩⟩,⟨⟨Z261,Z4142,(R Z7759 u108 108),Z261⟩,⟨Z1294,(R Z5328 u86 86),Z1294,Z1294⟩,⟨(R (R u106 Z2183 106) u108 108),(R Z6260 u83 83),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u127 Z3154 127),Z7097,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z512,(R (R Z4742 u72 72) u102 102),Z512,Z512⟩,⟨Z1494,Z5539,Z1494,Z1494⟩,⟨(R (R Z2398 u102 102) u112 112),(R (R Z6474 u92 92) u108 108),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u63 Z3273 63),(R Z7217 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z719,(R Z4880 u72 72),Z719,Z719⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5762,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2706 49),(R Z6686 u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3557,(R Z7343 u83 83),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z35,Z3861,(R (R Z7657 u92 92) u116 116),Z35⟩,⟨Z1093,(R Z5076 u86 86),Z1093,Z1093⟩,⟨(R u40 Z1978 40),(R Z6150 u108 108),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u106 Z3003 106),(R Z6996 u108 108),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4302 u86 86),(R (R Z7809 u108 108) u116 116),(R u15 Z315 15)⟩,⟨Z1321,(R Z5362 u86 86),Z1321,Z1321⟩,⟨(R Z2238 u108 108),Z6300,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3208,(R Z7116 u92 92),Z3208,Z3208⟩⟩,⟨⟨Z569,(R (R Z4786 u72 72) u86 86),Z569,Z569⟩,⟨Z1511,(R Z5599 u102 102),Z1511,Z1511⟩,⟨(R u49 Z2522 49),Z6520,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3327,(R Z7238 u82 82),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z749 79),Z4919,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1783,(R Z5808 u102 102),Z1783,Z1783⟩,⟨Z2769,Z6891,Z2769,Z2769⟩,⟨Z3616,(R Z7426 u92 92),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3974 u72 72),(R Z7684 u92 92),(R u1 Z102 1)⟩,⟨(R Z1181 u83 83),Z5124,(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨(R u48 (R u40 Z2044 40) 48),(R (R Z6186 u82 82) u92 92),(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨(R u127 Z3051 127),(R Z7030 u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4466,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1383,(R (R Z5389 u86 86) u102 102),Z1383,Z1383⟩,⟨Z2303,(R Z6340 u116 116),Z2303,Z2303⟩,⟨Z3226,Z7136,Z3226,Z3226⟩⟩,⟨⟨(R u79 Z648 79),(R Z4823 u72 72),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1536,Z5651,Z1536,Z1536⟩,⟨(R u49 Z2542 49),Z6562,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3434,(R Z7268 u82 82),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z766 15),Z4969,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1817,Z5938,Z1817,Z1817⟩,⟨(R u63 Z2815 63),(R (R Z6914 u82 82) u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3661,(R Z7479 u108 108),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z194,(R Z4042 u72 72),(R Z7723 u108 108),Z194⟩,⟨Z1262,(R Z5159 u102 102),Z1262,Z1262⟩,⟨(R u106 Z2112 106),(R (R Z6222 u82 82) u116 116),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3096,(R Z7052 u82 82),Z3096,Z3096⟩⟩,⟨⟨(R Z485 u42 42),Z4582,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R Z1416 u20 20),(R Z5478 u102 102),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨Z2347,(R Z6438 u116 116),Z2347,Z2347⟩,⟨(R u127 Z3256 127),(R (R Z7177 u82 82) u83 83),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z696,(R Z4856 u72 72),Z696,Z696⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5720 u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2597 49),Z6624,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3500,(R Z7296 u83 83),Z3500,Z3500⟩⟩,⟨⟨(R Z886 u20 20),Z4990,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1894,Z6066,Z1894,Z1894⟩,⟨Z2912,Z6937,Z2912,Z2912⟩,⟨Z3756,Z7584,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3816,(R Z7639 u92 92),(R u65 Z19 65)⟩,⟨Z1069,Z5033,Z1069,Z1069⟩,⟨Z1934,Z6112,Z1934,Z1934⟩,⟨Z2983,(R (R Z6979 u92 92) u116 116),Z2983,Z2983⟩⟩,⟨⟨Z267,Z4182,Z7764,Z267⟩,⟨Z1298,(R Z5335 u86 86),Z1298,Z1298⟩,⟨(R u106 Z2187 106),(R Z6272 u83 83),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u127 Z3165 127),(R Z7102 u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4749 u72 72),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1499,Z5548,Z1499,Z1499⟩,⟨(R u48 (R u40 Z2465 40) 48),(R (R Z6484 u92 92) u116 116),(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,⟨(R u127 Z3294 127),(R (R Z7224 u82 82) u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z723,(R Z4895 u72 72),Z723,Z723⟩,⟨Z1712,Z5774,Z1712,Z1712⟩,⟨(R u113 Z2731 113),Z6700,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3575,(R (R Z7357 u83 83) u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3868,(R Z7663 u92 92),(R u1 Z43 1)⟩,⟨(R Z1097 u24 24),(R Z5083 u86 86),(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨Z2015,(R Z6158 u116 116),Z2015,Z2015⟩,⟨(R u106 Z3008 106),Z7000,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4334 u102 102),(R Z7815 u116 116),(R u79 Z340 79)⟩,⟨(R (R Z1336 u82 82) u92 92),(R Z5372 u86 86),(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨(R u48 Z2248 48),Z6308,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3212,Z7120,Z3212,Z3212⟩⟩,⟨⟨Z588,(R (R Z4791 u72 72) u86 86),Z588,Z588⟩,⟨Z1515,Z5606,Z1515,Z1515⟩,⟨(R u113 Z2527 113),Z6532,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3376,(R Z7246 u82 82),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z753 79),(R Z4940 u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1796,(R Z5815 u102 102),Z1796,Z1796⟩,⟨Z2776,Z6899,Z2776,Z2776⟩,⟨Z3620,(R Z7432 u92 92),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z3994 u72 72),Z7689,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5129 u102 102),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R u48 (R u40 Z2048 40) 48),(R Z6194 u82 82),(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,⟨(R u127 Z3062 127),(R Z7035 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4490,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1392 u83 83) u92 92),(R Z5411 u86 86),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨(R Z2318 u47 47),(R Z6404 u92 92),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u63 Z3232 63),Z7162,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4829 u72 72) u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1545,(R Z5663 u102 102),Z1545,Z1545⟩,⟨(R u49 Z2546 49),Z6572,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3456,(R (R Z7280 u82 82) u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z787 79),Z4974,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1821,(R Z6034 u82 82),Z1821,Z1821⟩,⟨(R u127 Z2840 127),(R Z6919 u83 83),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3670,(R Z7486 u116 116),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4070,(R Z7727 u116 116),(R u65 Z221 65)⟩,⟨Z1273,(R Z5164 u102 102),Z1273,Z1273⟩,⟨(R u106 Z2119 106),(R Z6230 u82 82),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R (R (R Z3121 u92 92) u108 108) u116 116),(R Z7058 u83 83),(R (R (R Z3121 u92 92) u108 108) u116 116),(R (R (R Z3121 u92 92) u108 108) u116 116)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4618 u102 102),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1464,Z5511,Z1464,Z1464⟩,⟨(R u48 Z2352 48),Z6446,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u127 Z3260 127),(R Z7189 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z705,(R Z4860 u72 72),Z705,Z705⟩,⟨Z1606,Z5730,Z1606,Z1606⟩,⟨(R u49 Z2610 49),Z6660,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3521,(R Z7322 u83 83),Z3521,Z3521⟩⟩,⟨⟨Z934,(R Z5003 u102 102),Z934,Z934⟩,⟨Z1913,Z6078,Z1913,Z1913⟩,⟨(R u49 Z2926 49),(R Z6943 u116 116),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3762,Z7595,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3842,(R Z7643 u92 92),(R u65 Z24 65)⟩,⟨(R Z1074 u86 86),Z5045,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u40 Z1938 40),Z6126,(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R Z2989 u42 42),Z6984,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z4262 u86 86),(R (R Z7788 u108 108) u116 116),(R (R Z295 u72 72) u102 102)⟩,⟨Z1302,(R Z5341 u86 86),Z1302,Z1302⟩,⟨Z2197,(R Z6280 u83 83),Z2197,Z2197⟩,⟨Z3188,Z7106,Z3188,Z3188⟩⟩,⟨⟨(R u79 Z545 79),(R Z4756 u72 72),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1503,(R Z5557 u102 102),Z1503,Z1503⟩,⟨(R u48 (R Z2477 u47 47) 48),(R Z6492 u92 92),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3317,(R (R Z7228 u82 82) u92 92),Z3317,Z3317⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z4902 u72 72),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R Z1736 u42 42),(R Z5790 u102 102),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2739 113),(R Z6708 u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3591,(R Z7397 u83 83),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3878,(R (R Z7673 u92 92) u108 108),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1129,Z5102,Z1129,Z1129⟩,⟨(R Z2027 u104 104),Z6166,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3013,(R Z7011 u108 108),Z3013,Z3013⟩⟩,⟨⟨(R u79 Z346 79),Z4410,(R Z7844 u108 108),(R u79 Z346 79)⟩,⟨Z1341,(R Z5379 u86 86),Z1341,Z1341⟩,⟨Z2252,Z6318,Z2252,Z2252⟩,⟨Z3217,(R Z7125 u116 116),Z3217,Z3217⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),(R (R Z4804 u72 72) u102 102),(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨Z1519,(R Z5620 u102 102),Z1519,Z1519⟩,⟨(R u113 Z2531 113),Z6546,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3393,(R (R Z7252 u82 82) u108 108),Z3393,Z3393⟩⟩,⟨⟨Z758,(R Z4946 u86 86),Z758,Z758⟩,⟨Z1800,Z5830,Z1800,Z1800⟩,⟨Z2781,(R Z6904 u82 82),Z2781,Z2781⟩,⟨Z3637,(R Z7439 u108 108),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z175 68) 84),(R Z4012 u72 72),Z7695,(R u84 (R u68 Z175 68) 84)⟩,⟨Z1241,Z5146,Z1241,Z1241⟩,⟨Z2083,(R Z6202 u82 82),Z2083,Z2083⟩,⟨Z3085,(R (R Z7041 u82 82) u92 92),Z3085,Z3085⟩⟩,⟨⟨(R u65 Z452 65),(R Z4518 u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1400,Z5430,Z1400,Z1400⟩,⟨Z2328,Z6412,Z2328,Z2328⟩,⟨(R u127 Z3248 127),(R Z7166 u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z682,(R Z4837 u72 72),Z682,Z682⟩,⟨(R Z1550 u86 86),Z5697,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2550 49),(R Z6592 u116 116),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3467,(R (R Z7286 u82 82) u108 108),Z3467,Z3467⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4979,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u40 Z1829 40),Z6042,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u127 Z2850 127),(R (R Z6927 u83 83) u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3703,(R Z7572 u92 92),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4086 u102 102),(R Z7731 u116 116),(R u65 Z232 65)⟩,⟨Z1286,Z5186,Z1286,Z1286⟩,⟨(R u106 Z2169 106),(R Z6242 u83 83),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u63 Z3127 63),(R Z7070 u92 92),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u106 Z498 106),Z4722,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1471,Z5520,Z1471,Z1471⟩,⟨(R u48 Z2363 48),(R Z6454 u92 92),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u63 Z3265 63),(R Z7193 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z710,(R Z4867 u72 72),Z710,Z710⟩,⟨(R Z1631 u24 24),Z5751,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2664,Z6670,Z2664,Z2664⟩,⟨Z3531,(R (R Z7332 u83 83) u92 92),Z3531,Z3531⟩⟩,⟨⟨(R Z939 u20 20),Z5009,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R Z1920 u102 102),Z6088,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2943 113),Z6960,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3771,Z7622,Z3771,Z3771⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3797,(R Z7631 u116 116),(R u1 Z6 1)⟩,⟨Z1027,Z5019,Z1027,Z1027⟩,⟨(R u40 Z1927 40),Z6098,(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u113 Z2955 113),(R Z6971 u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z244,(R Z4126 u86 86),Z7744,Z244⟩,⟨Z1291,(R Z5315 u86 86),Z1291,Z1291⟩,⟨(R u106 Z2180 106),(R Z6252 u83 83),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u127 Z3151 127),Z7081,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u106 Z504 106),(R Z4738 u72 72),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1482,Z5532,Z1482,Z1482⟩,⟨(R u106 Z2381 106),(R Z6464 u92 92),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z7201 u82 82),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨Z716,(R (R Z4874 u72 72) u102 102),Z716,Z716⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5758 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2672 u20 20),(R (R Z6680 u108 108) u116 116),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3542,(R (R Z7339 u83 83) u92 92),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3849,(R Z7650 u92 92),(R u65 Z30 65)⟩,⟨Z1084,Z5056,Z1084,Z1084⟩,⟨Z1943,Z6138,Z1943,Z1943⟩,⟨(R u106 Z2997 106),Z6991,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4278 u86 86) u102 102),Z7796,(R u15 Z305 15)⟩,⟨Z1307,(R Z5352 u86 86),Z1307,Z1307⟩,⟨Z2235,(R Z6290 u83 83),Z2235,Z2235⟩,⟨Z3200,(R (R Z7113 u92 92) u108 108),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z557 79),(R Z4766 u72 72),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1508,Z5592,Z1508,Z1508⟩,⟨(R u49 Z2515 49),Z6512,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3324,(R (R (R Z7235 u82 82) u92 92) u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z746 79),Z4910,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1765,(R Z5802 u102 102),Z1765,Z1765⟩,⟨Z2753,Z6888,Z2753,Z2753⟩,⟨Z3613,Z7422,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z88,Z3886,(R (R Z7681 u92 92) u108 108),Z88⟩,⟨(R u88 Z1158 88),Z5114,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u48 (R u40 Z2039 40) 48),(R Z6176 u82 82),(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨(R u127 Z3045 127),(R Z7027 u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4430,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1356,(R (R Z5385 u86 86) u102 102),Z1356,Z1356⟩,⟨(R Z2266 u42 42),Z6334,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3223,Z7133,Z3223,Z3223⟩⟩,⟨⟨(R u79 Z645 79),(R Z4816 u72 72),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1530,Z5640,Z1530,Z1530⟩,⟨(R u113 Z2538 113),Z6556,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3417,(R (R Z7260 u82 82) u108 108),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z763 15),Z4964,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1813,Z5872,Z1813,Z1813⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z6909 u82 82),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3647,Z7459,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z183 68) 84),(R Z4030 u72 72),Z7708,(R u84 (R u68 Z183 68) 84)⟩,⟨Z1257,Z5155,Z1257,Z1257⟩,⟨(R Z2107 u42 42),(R (R Z6216 u82 82) u108 108),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3091,(R Z7049 u82 82),Z3091,Z3091⟩⟩,⟨⟨(R Z481 u42 42),Z4560,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1410,Z5463,Z1410,Z1410⟩,⟨Z2343,(R Z6432 u108 108),Z2343,Z2343⟩,⟨(R u127 Z3253 127),(R (R Z7173 u82 82) u83 83),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z692,(R (R Z4850 u72 72) u102 102),Z692,Z692⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5716,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2593 u82 82) u116 116),Z6616,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3495,(R Z7292 u82 82),Z3495,Z3495⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4986,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),Z6058,(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨(R u88 Z2889 88),(R Z6934 u92 92),(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3735,(R Z7577 u92 92),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3811,(R Z7635 u92 92),(R u1 Z12 1)⟩,⟨Z1063,(R Z5026 u102 102),Z1063,Z1063⟩,⟨Z1931,(R Z6106 u83 83),Z1931,Z1931⟩,⟨Z2965,(R Z6976 u92 92),Z2965,Z2965⟩⟩,⟨⟨Z262,Z4146,(R (R Z7760 u108 108) u116 116),Z262⟩,⟨Z1295,(R Z5329 u86 86),Z1295,Z1295⟩,⟨(R (R u106 Z2184 106) u108 108),(R Z6262 u83 83),(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R u127 Z3162 127),Z7098,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4743 u72 72),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1495,Z5540,Z1495,Z1495⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6476 u92 92) u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R Z7219 u82 82),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨Z720,(R Z4881 u72 72),Z720,Z720⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5763,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2707 49),(R Z6688 u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3559,(R Z7344 u83 83),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3863,(R Z7658 u92 92),(R u1 Z40 1)⟩,⟨Z1094,(R Z5077 u86 86),Z1094,Z1094⟩,⟨(R u40 Z1983 40),(R Z6152 u108 108),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z3004,Z6997,Z3004,Z3004⟩⟩,⟨⟨(R u15 Z317 15),(R Z4306 u86 86),(R Z7810 u108 108),(R u15 Z317 15)⟩,⟨Z1324,(R Z5363 u86 86),Z1324,Z1324⟩,⟨(R Z2240 u108 108),(R Z6302 u92 92),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3209,(R Z7117 u92 92),Z3209,Z3209⟩⟩,⟨⟨Z577,(R (R Z4788 u72 72) u86 86),Z577,Z577⟩,⟨Z1512,Z5600,Z1512,Z1512⟩,⟨(R u49 Z2524 49),(R Z6522 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3328,(R (R Z7243 u82 82) u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z750 79),Z4920,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1786,(R Z5809 u102 102),Z1786,Z1786⟩,⟨Z2773,(R Z6896 u108 108),Z2773,Z2773⟩,⟨Z3617,(R (R Z7429 u92 92) u108 108),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3978 u72 72),(R (R Z7685 u92 92) u116 116),(R u1 Z103 1)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z5125,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u48 (R u40 Z2045 40) 48),(R (R Z6188 u82 82) u92 92),(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,⟨(R u127 Z3056 127),(R Z7031 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4470,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1388 u83 83) u92 92),(R Z5395 u86 86),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨Z2304,Z6344,Z2304,Z2304⟩,⟨Z3227,Z7144,Z3227,Z3227⟩⟩,⟨⟨(R u79 Z656 79),(R Z4824 u72 72),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1538,Z5653,Z1538,Z1538⟩,⟨(R u49 Z2543 49),Z6564,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3437,(R (R Z7269 u82 82) u116 116),Z3437,Z3437⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z4970 u102 102),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1818,(R Z5942 u116 116),Z1818,Z1818⟩,⟨(R u63 Z2826 63),(R Z6915 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3663,(R Z7481 u108 108),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4046 u72 72),(R (R Z7724 u108 108) u116 116),(R u1 Z200 1)⟩,⟨Z1264,(R Z5160 u102 102),Z1264,Z1264⟩,⟨(R u106 Z2113 106),(R (R Z6224 u82 82) u116 116),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z7055 u83 83),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z486,(R Z4590 u102 102),Z486,Z486⟩,⟨(R Z1418 u20 20),Z5497,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨Z2348,(R Z6440 u116 116),Z2348,Z2348⟩,⟨(R u127 Z3257 127),(R (R (R Z7183 u82 82) u83 83) u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z697,(R Z4857 u72 72),Z697,Z697⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5722 u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2598 49),Z6628,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3505,(R Z7305 u83 83),Z3505,Z3505⟩⟩,⟨⟨(R Z887 u20 20),Z4997,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1896,Z6068,Z1896,Z1896⟩,⟨(R u49 Z2917 49),Z6938,(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3758,(R Z7585 u116 116),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3817,(R (R Z7640 u92 92) u116 116),(R u65 Z20 65)⟩,⟨(R Z1070 u86 86),Z5034,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u40 Z1935 40),Z6118,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R Z2986 u42 42),(R Z6980 u92 92),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z270,Z4186,(R Z7766 u116 116),Z270⟩,⟨Z1299,(R Z5337 u86 86),Z1299,Z1299⟩,⟨(R (R u106 Z2188 106) u108 108),(R (R Z6274 u83 83) u108 108),(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R u127 Z3166 127),Z7103,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4750 u72 72),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1500,(R Z5551 u102 102),Z1500,Z1500⟩,⟨(R u48 Z2466 48),(R Z6486 u92 92),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨(R u127 Z3295 127),(R Z7225 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4896 u72 72),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1733 u42 42),Z5777,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2732 113),(R Z6702 u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3581,(R Z7386 u83 83),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3873,(R (R Z7664 u92 92) u116 116),(R u1 Z44 1)⟩,⟨(R Z1098 u24 24),(R Z5087 u86 86),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨Z2016,(R Z6160 u116 116),Z2016,Z2016⟩,⟨Z3009,(R Z7004 u108 108),Z3009,Z3009⟩⟩,⟨⟨(R u79 Z341 79),Z4374,(R Z7816 u116 116),(R u79 Z341 79)⟩,⟨(R (R Z1338 u82 82) u92 92),(R (R Z5373 u86 86) u102 102),(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨(R u48 Z2249 48),Z6310,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3214,Z7122,Z3214,Z3214⟩⟩,⟨⟨(R Z590 u4 4),(R (R Z4796 u72 72) u86 86),(R Z590 u4 4),(R Z590 u4 4)⟩,⟨Z1516,Z5607,Z1516,Z1516⟩,⟨(R u113 Z2528 113),Z6536,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3378,(R Z7247 u82 82),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z754 79),(R Z4941 u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1797,(R Z5816 u102 102),Z1797,Z1797⟩,⟨Z2777,Z6900,Z2777,Z2777⟩,⟨Z3632,(R Z7433 u92 92),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z3998 u72 72),(R Z7692 u108 108),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u88 (R (R Z1232 u72 72) u86 86) 88),Z5137,(R u88 (R (R Z1232 u72 72) u86 86) 88),(R u88 (R (R Z1232 u72 72) u86 86) 88)⟩,⟨(R u40 Z2049 40),(R Z6196 u82 82),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u127 Z3063 127),Z7036,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4502,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1395,(R Z5415 u86 86),Z1395,Z1395⟩,⟨(R Z2319 u47 47),Z6406,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u63 Z3234 63),(R Z7163 u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4832 u72 72),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1547 u86 86),Z5671,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u49 Z2547 49),Z6580,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3460,(R (R Z7283 u82 82) u108 108),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z790 79),Z4976,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u40 Z1823 40),(R Z6036 u82 82),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u127 Z2846 127),(R (R Z6920 u83 83) u92 92),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3690,Z7488,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4074,Z7728,(R u65 Z225 65)⟩,⟨Z1282,Z5170,Z1282,Z1282⟩,⟨Z2135,(R Z6232 u82 82),Z2135,Z2135⟩,⟨(R (R (R Z3122 u92 92) u108 108) u116 116),(R Z7066 u83 83),(R (R (R Z3122 u92 92) u108 108) u116 116),(R (R (R Z3122 u92 92) u108 108) u116 116)⟩⟩,⟨⟨(R u106 Z495 106),Z4638,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1465,(R Z5512 u102 102),Z1465,Z1465⟩,⟨Z2356,Z6448,Z2356,Z2356⟩,⟨(R u127 Z3261 127),(R (R Z7190 u82 82) u92 92),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z707,(R Z4862 u72 72),Z707,Z707⟩,⟨(R Z1627 u24 24),Z5741,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2632 113),(R Z6662 u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3525,(R Z7328 u83 83),Z3525,Z3525⟩⟩,⟨⟨Z935,Z5004,Z935,Z935⟩,⟨Z1917,(R Z6082 u108 108),Z1917,Z1917⟩,⟨(R u49 Z2927 49),Z6944,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3763,Z7596,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3843,(R Z7644 u92 92),(R u65 Z25 65)⟩,⟨Z1075,Z5046,Z1075,Z1075⟩,⟨(R u40 Z1939 40),Z6128,(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R Z2990 u42 42),(R Z6987 u108 108),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),(R Z4263 u86 86),(R Z7789 u108 108),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨Z1303,(R Z5342 u86 86),Z1303,Z1303⟩,⟨Z2198,(R (R Z6282 u83 83) u116 116),Z2198,Z2198⟩,⟨Z3194,(R Z7107 u92 92),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z550 79),(R Z4757 u72 72),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1504,(R Z5558 u102 102),Z1504,Z1504⟩,⟨(R u49 Z2509 49),Z6494,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3318,(R (R Z7229 u82 82) u92 92),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z742 79),(R Z4903 u72 72),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1737 u42 42),(R Z5791 u102 102),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2743 113),Z6712,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3594,(R Z7411 u92 92),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3880,(R Z7676 u92 92),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1141,Z5103,Z1141,Z1141⟩,⟨(R Z2028 u104 104),Z6168,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3018,Z7012,Z3018,Z3018⟩⟩,⟨⟨(R Z349 u72 72),Z4418,(R (R Z7846 u108 108) u116 116),(R Z349 u72 72)⟩,⟨Z1343,(R Z5380 u86 86),Z1343,Z1343⟩,⟨(R u48 Z2259 48),Z6320,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3218,Z7126,Z3218,Z3218⟩⟩,⟨⟨Z618,(R Z4805 u72 72),Z618,Z618⟩,⟨Z1520,(R Z5622 u102 102),Z1520,Z1520⟩,⟨(R u113 Z2532 113),Z6548,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3394,(R Z7253 u82 82),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z759 15),(R Z4950 u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1808,Z5835,Z1808,Z1808⟩,⟨Z2790,(R (R Z6905 u82 82) u92 92),Z2790,Z2790⟩,⟨Z3639,Z7440,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 Z176 68),(R (R Z4014 u72 72) u102 102),Z7696,(R u68 Z176 68)⟩,⟨Z1242,Z5147,Z1242,Z1242⟩,⟨Z2095,(R Z6204 u82 82),Z2095,Z2095⟩,⟨Z3086,(R Z7042 u82 82),Z3086,Z3086⟩⟩,⟨⟨Z455,Z4534,Z455,Z455⟩,⟨Z1401,Z5431,Z1401,Z1401⟩,⟨Z2329,Z6420,Z2329,Z2329⟩,⟨(R u127 Z3249 127),Z7169,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z688,(R Z4838 u72 72),Z688,Z688⟩,⟨(R Z1551 u86 86),Z5706,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u49 Z2551 49),Z6600,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3488,(R Z7288 u82 82),Z3488,Z3488⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4980,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u40 Z1830 40),Z6050,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u127 Z2852 127),(R (R Z6929 u83 83) u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3704,(R (R Z7573 u92 92) u108 108),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4088 u102 102),Z7732,(R u65 Z233 65)⟩,⟨Z1287,Z5190,Z1287,Z1287⟩,⟨(R u106 Z2170 106),(R Z6244 u83 83),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u63 Z3128 63),Z7071,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z499,Z4726,Z499,Z499⟩,⟨Z1478,Z5521,Z1478,Z1478⟩,⟨(R u48 Z2364 48),(R Z6456 u92 92),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u63 Z3266 63),(R (R Z7197 u82 82) u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z711,(R (R Z4868 u72 72) u102 102),Z711,Z711⟩,⟨(R u88 Z1646 88),Z5752,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2668,Z6672,Z2668,Z2668⟩,⟨Z3536,(R (R Z7333 u83 83) u92 92),Z3536,Z3536⟩⟩,⟨⟨(R Z940 u20 20),Z5010,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1922 u102 102),(R Z6090 u116 116),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2946 113),Z6961,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3774,(R Z7625 u108 108),Z3774,Z3774⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32070 ok32070)
