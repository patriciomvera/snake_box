import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1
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
private def s30804 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359055) (lf 1099008059235991588) (lf 57349)) (node (lf 2751766533) (lf 11677319184) (lf 2751766533) (lf 2751766533)) (node (lf 1581121) (lf 1135043453861691504) (lf 1581121) (lf 1581121)) (node (lf 13429788193594314407980) (lf 630578717038575624) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 1188972292932182020) (lf 3506559) (lf 9003074055346641010738) (lf 1188972292932182020)) (node (lf 8633859947400709554314) (lf 864776897878818844) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1053962173196812426) (lf 122605478903828) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 66528440295513) (lf 8560136001704948105224) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 12013723795) (lf 878301994438541356) (lf 8117540281008563880010) (lf 12013723795)) (node (lf 3959873587) (lf 1116985074618597416) (lf 3959873587) (lf 3959873587)) (node (lf 51133398278171) (lf 1004411579695415334) (lf 51133398278171) (lf 51133398278171)) (node (lf 139104664395965) (lf 828743699055018004) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 51129237020685) (lf 14630469667) (lf 51129237020685) (lf 51129237020685)) (node (lf 12416639145) (lf 100063075106870) (lf 12416639145) (lf 12416639145)) (node (lf 7852564517) (lf 1004418178241675324) (lf 7852564517) (lf 7852564517)) (node (lf 3178773) (lf 909818389160312868) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1204359) (lf 3408225) (lf 8560262118987189125158) (lf 1204359)) (node (lf 8486322021408760414342) (lf 102261024309264) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1614019) (lf 860278797419986952) (lf 1614019) (lf 1614019)) (node (lf 16040911023) (lf 7969660047360073564168) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624254603) (lf 1597456) (lf 7969885253729721565240) (lf 13624254603)) (node (lf 7315365933) (lf 7895981175048344272936) (lf 7315365933) (lf 7315365933)) (node (lf 14832672909) (lf 1004421474092253204) (lf 14832672909) (lf 14832672909)) (node (lf 141303956283609) (lf 6789068428839538032652) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1499287) (lf 107214061289518) (lf 1499287) (lf 1499287)) (node (lf 4094058533) (lf 9150449846254446313516) (lf 4094058533) (lf 4094058533)) (node (lf 1567320846287716380) (lf 1004410480452206634) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 2105535) (lf 6936777493816350752788) (lf 2105535) (lf 2105535))) (node (node (lf 103914386137229) (lf 119857707090010) (lf 103914386137229) (lf 103914386137229)) (node (lf 102816351084699) (lf 1135009369001164858) (lf 102816351084699) (lf 102816351084699)) (node (lf 16577798375) (lf 1004423676336767044) (lf 16577798375) (lf 16577798375)) (node (lf 3227941) (lf 882803388063301668) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483200005) (lf 3506539) (lf 8117540263416377835562) (lf 2483200005)) (node (lf 31338833158153) (lf 981902372551442448) (lf 31338833158153) (lf 31338833158153)) (node (lf 12027736546106338197510) (lf 1004423672310235144) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16577880243) (lf 6567788562548890320904) (lf 16577880243) (lf 16577880243))) (node (node (lf 95118293049483) (lf 837759151358033948) (lf 7969876248729490063420) (lf 95118293049483)) (node (lf 91277957943849737030778894) (lf 100066832859176) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12470512453668770955282) (lf 105015708942372) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8255135803) (lf 8560036924712169029644) (lf 8255135803) (lf 8255135803))) (node (node (lf 12416360585) (lf 1116992774085738550) (lf 12416360585) (lf 12416360585)) (node (lf 11363464596172407341076) (lf 102266258800686) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 12987084341976450695200) (lf 1004411580500721714) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067521) (lf 7969840197942238478356) (lf 8658067521) (lf 8658067521))) (node (node (lf 1319067) (lf 774704900767711248) (lf 1319067) (lf 1319067)) (node (lf 68723570860061) (lf 14362001486) (lf 68723570860061) (lf 68723570860061)) (node (lf 13282196226605860044840) (lf 1099000917913403462) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3359031) (lf 1062950674377408548) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9597689991) (lf 3449251) (lf 8707709977384637136946) (lf 9597689991)) (node (lf 1400875) (lf 92369446043676) (lf 1400875) (lf 1400875)) (node (lf 1908933) (lf 860288693293219852) (lf 1908933) (lf 1908933)) (node (lf 2023543) (lf 8560090965708674318344) (lf 2023543) (lf 2023543))) (node (node (lf 95667109314694) (lf 819747502097350696) (lf 9003074060844199149628) (lf 95667109314694)) (node (lf 7583686697) (lf 864783494948585512) (lf 7583686697) (lf 7583686697)) (node (lf 103367511432038939215052822) (lf 127556167467044) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727329366077) (lf 8560136003903971360780) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3959644179) (lf 963875884313002048) (lf 3959644179) (lf 3959644179)) (node (lf 9076653869361651925158) (lf 1135002771931267118) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1990887) (lf 1004410481391730744) (lf 1990887) (lf 1990887)) (node (lf 3285391) (lf 9002920916466635718676) (lf 3285391) (lf 3285391))) (node (node (lf 4362346525) (lf 92365419511824) (lf 4362346525) (lf 4362346525)) (node (lf 139101174472877) (lf 917600) (lf 139101174472877) (lf 139101174472877)) (node (lf 8255266891) (lf 1099000918718709842) (lf 8255266891) (lf 8255266891)) (node (lf 3547567) (lf 1044943972181000228) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548869) (lf 3162451) (lf 6936804525309719674918) (lf 548869)) (node (lf 30239724216359) (lf 1116988373152940048) (lf 30239724216359) (lf 30239724216359)) (node (lf 141300197728441) (lf 122608163479612) (lf 141300197728441) (lf 141300197728441)) (node (lf 139104127639725) (lf 7231754255613330292744) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11342520453) (lf 92369915805712) (lf 8117414170323392626744) (lf 11342520453)) (node (lf 3020251173) (lf 10469769244) (lf 3020251173) (lf 3020251173)) (node (lf 1663117) (lf 1004396185324437524) (lf 1663117) (lf 1663117)) (node (lf 66528305946681) (lf 8117450172732132589576) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 7748434236364146507923) (lf 107213927071788) (lf 9003002018643323879512) (lf 7748434236364146507923)) (node (lf 102816619585683) (lf 6862972516317008347180) (lf 102816619585683) (lf 102816619585683)) (node (lf 50033349713947) (lf 1004423674323501094) (lf 50033349713947) (lf 50033349713947)) (node (lf 9445872513900345000124) (lf 909808493555646484) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 85837127537679366701088780) (lf 917539) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 16711688377) (lf 7896071256936496496698) (lf 16711688377) (lf 16711688377)) (node (lf 15638241477) (lf 1044957721713770556) (lf 15638241477) (lf 15638241477)) (node (lf 3326229) (lf 1044926379994693668) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1597579) (lf 3514795) (lf 9003056034351061729318) (lf 1597579)) (node (lf 31338833174565) (lf 963875879145439248) (lf 31338833174565) (lf 31338833174565)) (node (lf 1613893) (lf 1004400582565707784) (lf 1613893) (lf 1613893)) (node (lf 13577380161132323242088) (lf 9002677715489687502856) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13624369291) (lf 13087014928) (lf 8560199078488010473528) (lf 13624369291)) (node (lf 59926403915789) (lf 9150359772062875484200) (lf 59926403915789) (lf 59926403915789)) (node (lf 61028197556295) (lf 1062954525352886292) (lf 61028197556295) (lf 61028197556295)) (node (lf 136905641107641) (lf 9002677717688710758412) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12282159239) (lf 107214061436974) (lf 12282159239) (lf 12282159239)) (node (lf 7852154917) (lf 11543511084) (lf 7852154917) (lf 7852154917)) (node (lf 16980353181) (lf 1004423674591936554) (lf 16980353181) (lf 16980353181)) (node (lf 2056383) (lf 8560090972305744085012) (lf 2056383) (lf 2056383))) (node (node (lf 6936696433977169445004) (lf 13087146080) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 9224227824150620029082) (lf 12885688384) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16040911015) (lf 1062972120760156228) (lf 16040911015) (lf 16040911015)) (node (lf 3162407) (lf 990889780730806308) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10000343173) (lf 3309933) (lf 7231952437086679138354) (lf 10000343173)) (node (lf 7046897705) (lf 119853210615824) (lf 7046897705) (lf 7046897705)) (node (lf 1035945575395639430) (lf 1062972116733624328) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9224480056519836713138) (lf 7969741112153366380552) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10537246853) (lf 963877533110681628) (lf 9002893916859104002108) (lf 10537246853)) (node (lf 131403384938639) (lf 9150404808059149271080) (lf 131403384938639) (lf 131403384938639)) (node (lf 133605361344659) (lf 107764957872164) (lf 133605361344659) (lf 133605361344659)) (node (lf 16980598971) (lf 6789203536828359393292) (lf 16980598971) (lf 16980598971))) (node (node (lf 14563942537) (lf 107214866595898) (lf 14563942537) (lf 14563942537)) (node (lf 31339772796967) (lf 7896071250339426730030) (lf 31339772796967) (lf 31339772796967)) (node (lf 876647) (lf 1004421476105519154) (lf 876647) (lf 876647)) (node (lf 8657969249) (lf 9002857866071852417044) (lf 8657969249) (lf 8657969249))) (node (node (lf 1826977) (lf 864776894657298448) (lf 1826977) (lf 1826977)) (node (lf 68723839311901) (lf 16912449614) (lf 68723839311901) (lf 68723839311901)) (node (lf 15638257833) (lf 1004423676739420234) (lf 15638257833) (lf 15638257833)) (node (lf 3522871) (lf 972880879511109668) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11208351879) (lf 3219847) (lf 8117450195821876772914) (lf 11208351879)) (node (lf 90068884478223274941366282) (lf 9297915703657241051164) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15637979273) (lf 1004410478438940684) (lf 15637979273) (lf 15637979273)) (node (lf 16712130803) (lf 7231952413996934955016) (lf 16712130803) (lf 16712130803))) (node (node (lf 2214731789) (lf 864783498371137576) (lf 9002920942854914785348) (lf 2214731789)) (node (lf 4362444841) (lf 119858042454056) (lf 4362444841) (lf 4362444841)) (node (lf 9076798002144061472918) (lf 134153237332004) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 114852675792889672658288700) (lf 8560172032700990390284) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12550643867) (lf 1116998271643877440) (lf 12550643867) (lf 12550643867)) (node (lf 1515577) (lf 105565330604086) (lf 1515577) (lf 1515577)) (node (lf 1925315) (lf 1004421476508172344) (lf 1925315) (lf 1925315)) (node (lf 3178761) (lf 8707836061681529323540) (lf 3178761) (lf 3178761))) (node (node (lf 6510092321) (lf 783720896249823248) (lf 6510092321) (lf 6510092321)) (node (lf 1135012671898730668) (lf 16912449648) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 16846266603) (lf 1099000919121363032) (lf 16846266603) (lf 16846266603)) (node (lf 3260741) (lf 1098989367538040868) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 286739) (lf 3424599) (lf 7231970444888118886438) (lf 286739)) (node (lf 100617059377319) (lf 12214255632) (lf 100617059377319) (lf 100617059377319)) (node (lf 9445602264933595545760) (lf 122609640030271) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16980484269) (lf 6124985639985762959368) (lf 16980484269) (lf 16980484269))) (node (node (lf 1138699) (lf 107214061027344) (lf 7305793459875714990136) (lf 1138699)) (node (lf 33538124898341) (lf 963856089681149980) (lf 33538124898341) (lf 33538124898341)) (node (lf 15906463885) (lf 1004403881905946644) (lf 15906463885) (lf 15906463885)) (node (lf 113643749955258445950943288) (lf 9002956938666584981512) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10537312389) (lf 94568939520044) (lf 10537312389) (lf 10537312389)) (node (lf 1089973376620322978) (lf 7084369473998944649260) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9224371956933029675162) (lf 1062972118746890278) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056891) (lf 1098959680723779604) (lf 1056891) (lf 1056891))) (node (node (lf 86322065875085) (lf 16912449571) (lf 86322065875085) (lf 86322065875085)) (node (lf 94902964506261946789871642) (lf 12483035194) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1099008067021611204) (lf 1099000917242314812) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3522845) (lf 828755793682972708) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1089541) (lf 3309923) (lf 7231952432688632627242) (lf 1089541)) (node (lf 2751782921) (lf 1135012667535654928) (lf 2751782921) (lf 2751782921)) (node (lf 1459221259480481796) (lf 1004406080123928584) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7986896979) (lf 846751500763168776) (lf 7986896979) (lf 7986896979))) (node (node (lf 24740152582155) (lf 136352529055760) (lf 8117540271112959230008) (lf 24740152582155)) (node (lf 130303739125901) (lf 7084333443002902364200) (lf 130303739125901) (lf 130303739125901)) (node (lf 12322920488879339913230) (lf 91263693275172) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 9445854497302812229816) (lf 828739301008506892) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12416376981) (lf 878304194132918326) (lf 12416376981) (lf 12416376981)) (node (lf 7852236857) (lf 981879283209945132) (lf 7852236857) (lf 7852236857)) (node (lf 778331) (lf 1099000916034355242) (lf 778331) (lf 778331)) (node (lf 1958111) (lf 7231952420594004721684) (lf 1958111) (lf 1958111))) (node (node (lf 8117414155484147122316) (lf 138551552344160) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362575931) (lf 8043744292016778559552) (lf 4362575931) (lf 4362575931)) (node (lf 9076870068535266164902) (lf 1004413780866187334) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3309867) (lf 846777889042399268) (lf 3309867) (lf 3309867)))) (node (node (node (lf 882786900221427845) (lf 3457393) (lf 8117396152626348228658) (lf 882786900221427845)) (node (lf 128105521160359) (lf 136347495825424) (lf 128105521160359) (lf 128105521160359)) (node (lf 13356277897) (lf 1004384090159480844) (lf 13356277897) (lf 13356277897)) (node (lf 13724936103172250681444) (lf 6789167505832317108232) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 3154255887) (lf 107212853608476) (lf 8560262131081817030716) (lf 3154255887)) (node (lf 1071961176664227982) (lf 7896044225443127574568) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1089990970752647314) (lf 111063492804644) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16846250171) (lf 8560090967907697573900) (lf 16846250171) (lf 16846250171))) (node (node (lf 972865490509791368) (lf 102265520914490) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 101717107957927) (lf 9298023799943902789678) (lf 101717107957927) (lf 101717107957927)) (node (lf 876579) (lf 1044957721042681906) (lf 876579) (lf 876579)) (node (lf 17249050817) (lf 8117450179329202356244) (lf 17249050817) (lf 17249050817))) (node (node (lf 1826971) (lf 1134992876326060048) (lf 1826971) (lf 1826971)) (node (lf 68723570745373) (lf 14362083414) (lf 68723570745373) (lf 68723570745373)) (node (lf 16712016041) (lf 1062972121162809418) (lf 16712016041) (lf 16712016041)) (node (lf 3506491) (lf 1098981670956531748) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13356032135) (lf 3441021) (lf 9002902918560800620594) (lf 13356032135)) (node (lf 129204361732267) (lf 95667980976156) (lf 129204361732267) (lf 129204361732267)) (node (lf 15638143113) (lf 1004421473555382284) (lf 15638143113) (lf 15638143113)) (node (lf 16577880279) (lf 8560117987306438590472) (lf 16577880279) (lf 16577880279))) (node (node (lf 5570207763) (lf 92369916264488) (lf 8560280149878373056580) (lf 5570207763)) (node (lf 7583834157) (lf 138549740404776) (lf 7583834157) (lf 7583834157)) (node (lf 189122443157590) (lf 1004400584578973734) (lf 189122443157590) (lf 189122443157590)) (node (lf 139105067180221) (lf 8707836057283482812428) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 12550627467) (lf 13087014990) (lf 12550627467) (lf 12550627467)) (node (lf 66524816023607) (lf 117659958689846) (lf 66524816023607) (lf 66524816023607)) (node (lf 7315726437) (lf 1062972119954849848) (lf 7315726437) (lf 7315726437)) (node (lf 3293449) (lf 8707908119275567382548) (lf 3293449) (lf 3293449))) (node (node (lf 303139) (lf 11543085072) (lf 303139) (lf 303139)) (node (lf 532543) (lf 117655261151318) (lf 532543) (lf 532543)) (node (lf 16846250187) (lf 1098999268176199772) (lf 16846250187) (lf 16846250187)) (node (lf 3260743) (lf 1044953867785797668) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1204357) (lf 3293529) (lf 8560172046994641551398) (lf 1204357)) (node (lf 100617059360903) (lf 1116992771199516688) (lf 100617059360903) (lf 100617059360903)) (node (lf 565315) (lf 1004379691844468744) (lf 565315) (lf 565315)) (node (lf 7584210991) (lf 7231790284410349322248) (lf 7584210991) (lf 7584210991))) (node (node (lf 5033517067) (lf 105564055535632) (lf 8117450199120411656248) (lf 5033517067)) (node (lf 4094009381) (lf 6715389554328785485864) (lf 4094009381) (lf 4094009381)) (node (lf 1941725) (lf 1004410478975811604) (lf 1941725) (lf 1941725)) (node (lf 136905775554777) (lf 9003056017858387312648) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 5838659603) (lf 1116999921515298860) (lf 5838659603) (lf 5838659603)) (node (lf 4094107699) (lf 102266124582956) (lf 4094107699) (lf 4094107699)) (node (lf 68725987057755) (lf 1004400584847409194) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105595) (lf 6567806583544469602324) (lf 2105595) (lf 2105595))) (node (node (lf 121508719730843) (lf 117660831318102) (lf 121508719730843) (lf 121508719730843)) (node (lf 103916399648939) (lf 963872582355566650) (lf 103916399648939) (lf 103916399648939)) (node (lf 7047274567) (lf 1004413780731969604) (lf 7047274567) (lf 7047274567)) (node (lf 3490079) (lf 1062942977795899428) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630585349) (lf 3228009) (lf 8560136020396645777450) (lf 4630585349)) (node (lf 57727112241161) (lf 786448) (lf 57727112241161) (lf 57727112241161)) (node (lf 1630279) (lf 1004411577682149384) (lf 1630279) (lf 1630279)) (node (lf 16846332147) (lf 990866690986508296) (lf 16846332147) (lf 16846332147))) (node (node (lf 9887652990688889487364) (lf 878294296783290396) (lf 9003002001051137835064) (lf 9887652990688889487364)) (node (lf 129753983303820) (lf 9150368779262130241576) (lf 129753983303820) (lf 129753983303820)) (node (lf 63228026183699) (lf 105014769303588) (lf 63228026183699) (lf 63228026183699)) (node (lf 2056315) (lf 990868890009763852) (lf 2056315) (lf 2056315))) (node (node (lf 14564139159) (lf 100066497658934) (lf 14564139159) (lf 14564139159)) (node (lf 4093943829) (lf 7084369475098456277038) (lf 4093943829) (lf 4093943829)) (node (lf 1827031) (lf 1004406082942500914) (lf 1827031) (lf 1827031)) (node (lf 2105473) (lf 8707691946493453205524) (lf 2105473) (lf 2105473))) (node (node (lf 221207) (lf 138551552344176) (lf 221207) (lf 221207)) (node (lf 4094124077) (lf 981890278326222912) (lf 4094124077) (lf 4094124077)) (node (lf 13282196226605860044900) (lf 1044943978019749958) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3162419) (lf 945857082320945188) (lf 3162419) (lf 3162419)))) (node (node (node (lf 2617319431) (lf 3309941) (lf 7231970451485188653106) (lf 2617319431)) (node (lf 127555698237606) (lf 6420223628153316507676) (lf 127555698237606) (lf 127555698237606)) (node (lf 15638143175) (lf 1004393985764278284) (lf 15638143175) (lf 15638143175)) (node (lf 138555110105330) (lf 7231925392399170682888) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 5301723143) (lf 1135014318951071772) (lf 8707854098070271393852) (lf 5301723143)) (node (lf 3154485265) (lf 9150422822457658785832) (lf 3154485265) (lf 3154485265)) (node (lf 65426915254355) (lf 118760074313764) (lf 65426915254355) (lf 65426915254355)) (node (lf 68727732084845) (lf 7969822179145682452492) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 972878685320413320) (lf 1116999922454822970) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 100617327796375) (lf 138550143057966) (lf 100617327796375) (lf 100617327796375)) (node (lf 1990885) (lf 1099000916571226162) (lf 1990885) (lf 1990885)) (node (lf 3187075) (lf 8707754996888236507156) (lf 3187075) (lf 3187075))) (node (node (lf 1826959) (lf 837761893560287248) (lf 1826959) (lf 1826959)) (node (lf 103916399599773) (lf 14630518874) (lf 103916399599773) (lf 103916399599773)) (node (lf 8255283307) (lf 1044950575089516626) (lf 8255283307) (lf 8255283307)) (node (lf 3408193) (lf 1062957271447273508) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1188959098322862084) (lf 3383707) (lf 8560280139982768406578) (lf 1188959098322862084)) (node (lf 129205167055019) (lf 102265050841116) (lf 129205167055019) (lf 129205167055019)) (node (lf 12175256455500754599946) (lf 1062954524816015372) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16577650871) (lf 7453331357280361742344) (lf 16577650871) (lf 16577650871))) (node (node (lf 10134659219) (lf 1116985077504344104) (lf 9003056050843736145988) (lf 10134659219)) (node (lf 7583637521) (lf 9298140890235679752232) (lf 7583637521) (lf 7583637521)) (node (lf 2040025) (lf 1004406082137194534) (lf 2040025) (lf 2040025)) (node (lf 141304224653501) (lf 9003074034455920082956) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1286173) (lf 14362001443) (lf 1286173) (lf 1286173)) (node (lf 66524816023593) (lf 136351656640566) (lf 66524816023593) (lf 66524816023593)) (node (lf 7852630117) (lf 1004410481660166204) (lf 7852630117) (lf 7852630117)) (node (lf 3244301) (lf 828753594659684388) (lf 3244301) (lf 3244301))) (node (node (lf 1368227) (lf 1116987273641295888) (lf 1368227) (lf 1368227)) (node (lf 1581247) (lf 119854284406874) (lf 1581247) (lf 1581247)) (node (lf 1941613) (lf 1099005865245966440) (lf 1941613) (lf 1941613)) (node (lf 3244363) (lf 1062970465587003428) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 90117) (lf 3457359) (lf 6789203551122010554406) (lf 90117)) (node (lf 6778331173) (lf 963865983540641808) (lf 6778331173) (lf 6778331173)) (node (lf 4362575929) (lf 14965792804) (lf 4362575929) (lf 4362575929)) (node (lf 13429788191944845590572) (lf 6567671468958578475016) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 11342520455) (lf 3539327) (lf 7231970454783723536440) (lf 11342520455)) (node (lf 8633913990596238000266) (lf 9298023790048298139676) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1663173) (lf 860278798225293332) (lf 1663173) (lf 1663173)) (node (lf 70926621122665) (lf 8707709954294892953608) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12013756563) (lf 837764099630121004) (lf 9002983996548232970314) (lf 12013756563)) (node (lf 3691405331) (lf 1134999473396514856) (lf 3691405331) (lf 3691405331)) (node (lf 67626206978123) (lf 1004413778718703654) (lf 67626206978123) (lf 67626206978123)) (node (lf 139104127525053) (lf 846758097832935444) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 51131384569877) (lf 14631329882) (lf 51131384569877) (lf 51131384569877)) (node (lf 16711622839) (lf 1116992771199991862) (lf 16711622839) (lf 16711622839)) (node (lf 6778560549) (lf 1004421476776607804) (lf 6778560549) (lf 6778560549)) (node (lf 3227925) (lf 945847186716147748) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597575) (lf 3440993) (lf 8560280133385698639910) (lf 1597575)) (node (lf 8486322024707295297670) (lf 102262098051088) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630403) (lf 1004393985495842824) (lf 1630403) (lf 1630403)) (node (lf 131407344877742) (lf 8117233999950018412552) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 11476787339) (lf 117660831105040) (lf 8707755016679445807160) (lf 11476787339)) (node (lf 7315234829) (lf 8043555127638289121320) (lf 7315234829) (lf 7315234829)) (node (lf 15906414733) (lf 1004423673115541524) (lf 15906414733) (lf 15906414733)) (node (lf 141303956283577) (lf 6936642381429482881036) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1761431) (lf 11678277678) (lf 1761431) (lf 1761431)) (node (lf 4094058517) (lf 94565516820524) (lf 4094058517) (lf 4094058517)) (node (lf 16980353243) (lf 891817740988891178) (lf 16980353243) (lf 16980353243)) (node (lf 2056439) (lf 7231925398996240449556) (lf 2056439) (lf 2056439))) (node (node (lf 121506572181645) (lf 119859854573658) (lf 121506572181645) (lf 121506572181645)) (node (lf 138001260109995) (lf 963875879145553984) (lf 138001260109995) (lf 138001260109995)) (node (lf 15638257863) (lf 1044942878508122180) (lf 15638257863) (lf 15638257863)) (node (lf 3260709) (lf 891810587452260388) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4630683653) (lf 3178861) (lf 9002983978956046925866) (lf 4630683653)) (node (lf 57728185999397) (lf 117654187327504) (lf 57728185999397) (lf 57728185999397)) (node (lf 12027736550504384708614) (lf 1044940126038065160) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16846315731) (lf 6789149491433807593480) (lf 16846315731) (lf 16846315731))) (node (node (lf 10537246859) (lf 878304192388087836) (lf 8117450201319434911804) (lf 10537246859)) (node (lf 96218744414351) (lf 7896026211044618059816) (lf 96218744414351) (lf 96218744414351)) (node (lf 133605361377491) (lf 122607894986788) (lf 133605361377491) (lf 133605361377491)) (node (lf 16980599027) (lf 6936741460621285212172) (lf 16980599027) (lf 16980599027))) (node (node (lf 14563844233) (lf 1116999922186387510) (lf 14563844233) (lf 14563844233)) (node (lf 11363716799950966112292) (lf 837765194645454894) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 12987084341976450662432) (lf 909832140035276850) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 8658034801) (lf 8117414150532183326740) (lf 8658034801) (lf 8658034801))) (node (node (lf 1319063) (lf 783712100156669968) (lf 1319063) (lf 1319063)) (node (lf 4362575917) (lf 14630469710) (lf 4362575917) (lf 4362575917)) (node (lf 13282196226605860028456) (lf 1004418179181199434) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3408183) (lf 1098979471933243428) (lf 3408183) (lf 3408183)))) (node (node (node (lf 10134560903) (lf 3506553) (lf 9002857882564526833714) (lf 10134560903)) (node (lf 32438747504683) (lf 7895963154052764991516) (lf 32438747504683) (lf 32438747504683)) (node (lf 1613961) (lf 1004403881369075724) (lf 1613961) (lf 1613961)) (node (lf 8121147479) (lf 8707664918298619166728) (lf 8121147479) (lf 8121147479))) (node (node (lf 9346855575561) (lf 878301994170105896) (lf 7969885260326791331908) (lf 9346855575561)) (node (lf 4362461201) (lf 9150449844055423057960) (lf 4362461201) (lf 4362461201)) (node (lf 9076798002144061571270) (lf 127558314950692) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727329235005) (lf 8707709956493916209164) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 6107389979) (lf 105564055797824) (lf 6107389979) (lf 6107389979)) (node (lf 9076653869361651925142) (lf 1116988373153480750) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1892547) (lf 1004411580903374904) (lf 1892547) (lf 1892547)) (node (lf 3293443) (lf 7969939277134040809492) (lf 3293443) (lf 3293443))) (node (node (lf 6509830173) (lf 92366493253648) (lf 6509830173) (lf 6509830173)) (node (lf 139101174472861) (lf 16643981408) (lf 139101174472861) (lf 139101174472861)) (node (lf 7181262891) (lf 1004423677678944344) (lf 7181262891) (lf 7181262891)) (node (lf 3178821) (lf 1098987168514752548) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 90119) (lf 3227987) (lf 8560118003799113007142) (lf 90119)) (node (lf 88858040197222780681601030) (lf 1135002771930857488) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 141300197695649) (lf 122608700391487) (lf 141300197695649) (lf 141300197695649)) (node (lf 15906726061) (lf 8117197971152999383048) (lf 15906726061) (lf 15906726061))) (node (node (lf 1122437) (lf 107213658325008) (lf 8560136028093227171896) (lf 1122437)) (node (lf 4094009387) (lf 10469900316) (lf 4094009387) (lf 4094009387)) (node (lf 15906463941) (lf 860285395295158292) (lf 15906463941) (lf 15906463941)) (node (lf 70926621024345) (lf 9002893888271801679880) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 1220629) (lf 13087637548) (lf 9003074076237361938520) (lf 1220629)) (node (lf 133603213631667) (lf 7084333445201925619756) (lf 133603213631667) (lf 133603213631667)) (node (lf 120410684874907) (lf 1044940128051331110) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445872513899808129212) (lf 972858889278357524) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 85837127663781805736280084) (lf 1597552) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16711622825) (lf 864793390553235514) (lf 16711622825) (lf 16711622825)) (node (lf 16443613413) (lf 1062954528037240892) (lf 16443613413) (lf 16443613413)) (node (lf 3375389) (lf 1062940778772611108) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1335443) (lf 3539297) (lf 6936777505910978658346) (lf 1335443)) (node (lf 22542605918217) (lf 105559559241744) (lf 22542605918217) (lf 22542605918217)) (node (lf 178127595151426) (lf 860288693024784392) (lf 178127595151426) (lf 178127595151426)) (node (lf 1990771) (lf 747672307484622856) (lf 1990771) (lf 1990771))) (node (node (lf 13624500363) (lf 10939662352) (lf 7969939296925250109496) (lf 13624500363)) (node (lf 59927477723149) (lf 9297933724652820332584) (lf 59927477723149) (lf 59927477723149)) (node (lf 43435743043599) (lf 1062972117538930708) (lf 43435743043599) (lf 43435743043599)) (node (lf 141303956185273) (lf 747674506507878412) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14429642887) (lf 107214061568046) (lf 14429642887) (lf 14429642887)) (node (lf 7852154901) (lf 11543642156) (lf 7852154901) (lf 7852154901)) (node (lf 138553297944732) (lf 1044940128319766570) (lf 138553297944732) (lf 138553297944732)) (node (lf 2023663) (lf 8707664924895688933396) (lf 2023663) (lf 2023663))) (node (node (lf 8117288054694580748428) (lf 136350381572192) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 9224227824150619963546) (lf 12885819456) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16577781959) (lf 1098986074036666436) (lf 16577781959) (lf 16577781959)) (node (lf 3211559) (lf 1044932977064558628) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221568645) (lf 3342701) (lf 7305739413381651562546) (lf 13221568645)) (node (lf 7046766601) (lf 7516979216) (lf 7046766601) (lf 7046766601)) (node (lf 1630405) (lf 1098983321566609416) (lf 1630405) (lf 1630405)) (node (lf 2007157) (lf 8117315064743311228936) (lf 2007157) (lf 2007157))) (node (node (lf 11610988677) (lf 981891931620196380) (lf 9002902924058358759484) (lf 11610988677)) (node (lf 855780147877691534) (lf 9297978760649094119464) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1089990970954113218) (lf 122608700391460) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16846315739) (lf 7231925394598193938444) (lf 16846315739) (lf 16846315739))) (node (node (lf 14564139169) (lf 13087752250) (lf 14564139169) (lf 14564139169)) (node (lf 93694038668630720082395158) (lf 864786792409727022) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 942183) (lf 990896933328093234) (lf 942183) (lf 942183)) (node (lf 8657969217) (lf 7305793440084505690132) (lf 8657969217) (lf 8657969217))) (node (node (lf 1269911) (lf 10469212176) (lf 1269911) (lf 1269911)) (node (lf 4094009373) (lf 117654187327566) (lf 4094009373) (lf 4094009373)) (node (lf 16712016101) (lf 1044946177043005514) (lf 16712016101) (lf 16712016101)) (node (lf 3359035) (lf 990895278289027108) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13355835527) (lf 3375485) (lf 8560172053591711318066) (lf 13355835527)) (node (lf 90068884532266470469812234) (lf 94568469331996) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1908953) (lf 1004411577950584844) (lf 1908953) (lf 1908953)) (node (lf 16712130791) (lf 7453313342881852227592) (lf 16712130791) (lf 16712130791))) (node (node (lf 10035172900632860393480) (lf 878307491728326696) (lf 8117540277710028996676) (lf 10035172900632860393480)) (node (lf 3020234769) (lf 11275075624) (lf 3020234769) (lf 3020234769)) (node (lf 9076798001593970114710) (lf 134155384815652) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792889672121417788) (lf 8707745985290935238668) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14698127515) (lf 1135012670153392192) (lf 14698127515) (lf 14698127515)) (node (lf 4362543159) (lf 7896071254737473241142) (lf 4362543159) (lf 4362543159)) (node (lf 1990851) (lf 1004423675531460664) (lf 1990851) (lf 1990851)) (node (lf 3211529) (lf 9002983966861419020308) (lf 3211529) (lf 3211529))) (node (node (lf 1319069) (lf 819749693805658128) (lf 1319069) (lf 1319069)) (node (lf 1135012671898730652) (lf 138555109113976) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 15906726059) (lf 1044956072647655516) (lf 15906726059) (lf 15906726059)) (node (lf 3293509) (lf 972892974139195428) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490135) (lf 8117414160427787976742) (lf 77978150488493595035746308)) (node (lf 96218610196615) (lf 963870381587218448) (lf 96218610196615) (lf 96218610196615)) (node (lf 1153027620231151776) (lf 122610042732607) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1135037413930598572) (lf 6567707497755597504520) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1812045835) (lf 100066497314832) (lf 7453367412465659838520) (lf 1812045835)) (node (lf 24741897609229) (lf 1116978477548830748) (lf 24741897609229) (lf 24741897609229)) (node (lf 1810629) (lf 860290892853379092) (lf 1810629) (lf 1810629)) (node (lf 113643749955258445950812216) (lf 8560262102494514708488) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 85771907383428) (lf 107213927219244) (lf 85771907383428) (lf 85771907383428)) (node (lf 1089971177395601554) (lf 819749697698054188) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9224371956933029609626) (lf 1098983323579875366) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1007735) (lf 6936723450620822208532) (lf 1007735) (lf 1007735))) (node (node (lf 103914386186389) (lf 16913031292) (lf 103914386186389) (lf 103914386186389)) (node (lf 94905178124558541550665770) (lf 12483166266) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1892455) (lf 891820491177246788) (lf 1892455) (lf 1892455)) (node (lf 3359007) (lf 846770192460890148) (lf 3359007) (lf 3359007)))) (node (node (node (lf 872488965) (lf 3342691) (lf 7453313361573549899818) (lf 872488965)) (node (lf 7046766631) (lf 117653516173328) (lf 7046766631) (lf 7046766631)) (node (lf 1459221259480481796) (lf 882810539452432392) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 8255332435) (lf 882780298319003656) (lf 8255332435) (lf 8255332435))) (node (node (lf 24740957921293) (lf 138549404860432) (lf 8560262128882793775160) (lf 24740957921293)) (node (lf 130304812884109) (lf 95668786282536) (lf 130304812884109) (lf 130304812884109)) (node (lf 1728595) (lf 105014500835364) (lf 1728595) (lf 1728595)) (node (lf 9187586568371679461560) (lf 846753699786424332) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14563860629) (lf 864791194952532022) (lf 14563860629) (lf 14563860629)) (node (lf 3825508373) (lf 94565516967980) (lf 3825508373) (lf 3825508373)) (node (lf 778327) (lf 860288695843356722) (lf 778327) (lf 778327)) (node (lf 1958079) (lf 7305739396888977145876) (lf 1958079) (lf 1958079))) (node (node (lf 8117414157133615890572) (lf 136350381572208) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 35738222026797) (lf 963875879816708160) (lf 35738222026797) (lf 35738222026797)) (node (lf 1908841) (lf 1004418178912763974) (lf 1908841) (lf 1908841)) (node (lf 3326251) (lf 882806686598234148) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1105927) (lf 3482023) (lf 8560118010396182773810) (lf 1105927)) (node (lf 128104447402121) (lf 138546787516432) (lf 128104447402121) (lf 128104447402121)) (node (lf 1777863) (lf 105012755988492) (lf 1777863) (lf 1777863)) (node (lf 139104933028083) (lf 7453250292487068925960) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5301739535) (lf 1116982328255512604) (lf 8707836083671761879100) (lf 5301739535)) (node (lf 8781505959233624260750) (lf 8043618178033072422952) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8929206034056095482002) (lf 122609103093796) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846119099) (lf 9002812825677532119052) (lf 16846119099) (lf 16846119099))) (node (node (lf 972878685320429716) (lf 107214866743354) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 135802102669491) (lf 119858445107246) (lf 135802102669491) (lf 135802102669491)) (node (lf 106994141370981130044981282) (lf 1062954527366152242) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249018049) (lf 8560172037099036901396) (lf 17249018049) (lf 17249018049))) (node (node (lf 1237135) (lf 774711497837576208) (lf 1237135) (lf 1237135)) (node (lf 106115557187757) (lf 14362214486) (lf 106115557187757) (lf 106115557187757)) (node (lf 1117020816129425576) (lf 1099000918181838922) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3522875) (lf 972885277557686308) (lf 3522875) (lf 3522875)))) (node (node (node (lf 7305658333200028598407) (lf 3506557) (lf 8560199075189475590194) (lf 7305658333200028598407)) (node (lf 102815948431499) (lf 783712104586002460) (lf 102815948431499) (lf 102815948431499)) (node (lf 1044953874094915720) (lf 1004423672578670604) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 16577880247) (lf 8707691939896383438856) (lf 16577880247) (lf 16577880247))) (node (node (lf 5570224147) (lf 107213658783784) (lf 8707854102468317904964) (lf 5570224147)) (node (lf 7583670289) (lf 963862686750916648) (lf 7583670289) (lf 7583670289)) (node (lf 189124053770326) (lf 860288695038050342) (lf 189124053770326) (lf 189124053770326)) (node (lf 141304224719085) (lf 9002983962463372509196) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14698111115) (lf 10939662414) (lf 14698111115) (lf 14698111115)) (node (lf 4362543145) (lf 119858981978166) (lf 4362543145) (lf 4362543145)) (node (lf 7852597349) (lf 1098983324787834936) (lf 7852597349) (lf 7852597349)) (node (lf 3326217) (lf 9003056024455457079316) (lf 3326217) (lf 3326217))) (node (node (lf 319523) (lf 963864884028997648) (lf 319523) (lf 319523)) (node (lf 516155) (lf 1117010363385905238) (lf 516155) (lf 516155)) (node (lf 16846250155) (lf 1099000919389798492) (lf 16846250155) (lf 16846250155)) (node (lf 3293511) (lf 1062968266563715108) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1335429) (lf 3277149) (lf 9002893904764476096550) (lf 1335429)) (node (lf 6715398561535624495238) (lf 864793387331960848) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 581699) (lf 1004384089891045384) (lf 581699) (lf 581699)) (node (lf 7449960527) (lf 7305577260705321746440) (lf 7449960527) (lf 7449960527))) (node (node (lf 9597722763) (lf 107215269134352) (lf 8560172056890246201400) (lf 9597722763)) (node (lf 3020201997) (lf 6862963506918730334248) (lf 3020201997) (lf 3020201997)) (node (lf 1810573) (lf 1004411578487455764) (lf 1810573) (lf 1810573)) (node (lf 136905775554745) (lf 9003074032256896827400) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5838921751) (lf 1135001675037114412) (lf 5838921751) (lf 5838921751)) (node (lf 3825623077) (lf 105564659515436) (lf 3825623077) (lf 3825623077)) (node (lf 53332555816989) (lf 860288695306485802) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105591) (lf 7231889370199221420052) (lf 2105591) (lf 2105591))) (node (node (lf 88521223348365) (lf 1117010368419266646) (lf 88521223348365) (lf 88521223348365)) (node (lf 103916399648923) (lf 9150566947541339553850) (lf 103916399648923) (lf 103916399648923)) (node (lf 7047274535) (lf 1004418178778546244) (lf 7047274535) (lf 7047274535)) (node (lf 3522847) (lf 1098971775351734308) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1409392645) (lf 3260777) (lf 9002857878166480322602) (lf 1409392645)) (node (lf 3825541157) (lf 917520) (lf 3825541157) (lf 3825541157)) (node (lf 47834057990151) (lf 1004413776705437704) (lf 47834057990151) (lf 47834057990151)) (node (lf 16443662547) (lf 1044909887320260616) (lf 16443662547) (lf 16443662547))) (node (node (lf 9887652997286160605194) (lf 774708756574732316) (lf 8707908139066776682552) (lf 9887652997286160605194)) (node (lf 129754989961356) (lf 9297942731852075089960) (lf 129754989961356) (lf 129754989961356)) (node (lf 12470512453668972421186) (lf 122606955348004) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8389615707) (lf 1044912086343516172) (lf 8389615707) (lf 8389615707))) (node (node (lf 10805747849) (lf 107214598307894) (lf 10805747849) (lf 10805747849)) (node (lf 7852236837) (lf 100067235512366) (lf 7852236837) (lf 7852236837)) (node (lf 53332555800609) (lf 882810542271004722) (lf 53332555800609) (lf 53332555800609)) (node (lf 8658067577) (lf 9002839851673342902292) (lf 8658067577) (lf 8658067577))) (node (node (lf 778267) (lf 1135043456478969976) (lf 778267) (lf 778267)) (node (lf 4094124061) (lf 105560633245760) (lf 4094124061) (lf 4094124061)) (node (lf 108807751488355205487820840) (lf 1044957722384859206) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3375413) (lf 972878680487821348) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4764803079) (lf 3252619) (lf 7969840214434912895026) (lf 4764803079)) (node (lf 127554691580040) (lf 6715371533333206204444) (lf 127554691580040) (lf 127554691580040)) (node (lf 14564253833) (lf 860280996711710732) (lf 14564253833) (lf 14564253833)) (node (lf 136355885498596) (lf 7305712368694143107080) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 5301985295) (lf 774711505823563816) (lf 9003002003250161090620) (lf 5301985295)) (node (lf 7583686701) (lf 9297996775047603634216) (lf 7583686701) (lf 7583686701)) (node (lf 48934106587159) (lf 122610042732580) (lf 48934106587159) (lf 48934106587159)) (node (lf 68727732084829) (lf 8707691942095406694412) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1269787) (lf 1135009371618508858) (lf 1269787) (lf 1269787)) (node (lf 135801968418983) (lf 963865985285799982) (lf 135801968418983) (lf 135801968418983)) (node (lf 1876163) (lf 860290895269298232) (lf 1876163) (lf 1876163)) (node (lf 3195139) (lf 9002902902068126203924) (lf 3195139) (lf 3195139))) (node (node (lf 8191210140627507527822) (lf 864783491727163408) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 139100906021037) (lf 14630649946) (lf 139100906021037) (lf 139100906021037)) (node (lf 7315742795) (lf 1044957723190165586) (lf 7315742795) (lf 7315742795)) (node (lf 3440961) (lf 1098986069003108388) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9740061023700435124228) (lf 3408255) (lf 8707854092572713254962) (lf 9740061023700435124228)) (node (lf 129204361715851) (lf 837755300114546716) (lf 129204361715851) (lf 129204361715851)) (node (lf 12175328519691862294538) (lf 1098983321835044876) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 9150697582724241866934) (lf 7748479262460251439112) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10403094675) (lf 1134999476013858856) (lf 9003074065242245660740) (lf 10403094675)) (node (lf 7583834129) (lf 92366493712424) (lf 7583834129) (lf 7583834129)) (node (lf 1794139) (lf 882810541465698342) (lf 1794139) (lf 1794139)) (node (lf 141304224522429) (lf 747678904554389524) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 51129237069837) (lf 14362632278) (lf 51129237069837) (lf 51129237069837)) (node (lf 106115288719529) (lf 138550679928886) (lf 106115288719529) (lf 106115288719529)) (node (lf 7315693637) (lf 891817742196850748) (lf 7315693637) (lf 7315693637)) (node (lf 3293453) (lf 846767993437601828) (lf 3293453) (lf 3293453))) (node (node (lf 1400995) (lf 819750793317302288) (lf 1400995) (lf 1400995)) (node (lf 1564859) (lf 1135026961187078234) (lf 1564859) (lf 1564859)) (node (lf 68727060930605) (lf 1099005867393450088) (lf 68727060930605) (lf 68727060930605)) (node (lf 3260747) (lf 1098999263142838308) (lf 3260747) (lf 3260747)))))) (node (node (node (node (node (lf 155653) (lf 3490127) (lf 6936777503711955402790) (lf 155653)) (node (lf 88255274378863047984037892) (lf 95663954444304) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 96718788228421268288241696) (lf 122606687084582) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13429788193594314358828) (lf 6789032397843495747592) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 1122439) (lf 89620666875920) (lf 7453331383668640809016) (lf 1122439)) (node (lf 8633913991695749628042) (lf 117658213859356) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1810635) (lf 1004393986301149204) (lf 1810635) (lf 1810635)) (node (lf 66528306077785) (lf 9002857859474782650376) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14161240211) (lf 878304193461829676) (lf 8117540285406610391122) (lf 14161240211)) (node (lf 7717969971) (lf 9298275998224501112872) (lf 7717969971) (lf 7717969971)) (node (lf 51133398212635) (lf 1004418176765280294) (lf 51133398212635) (lf 51133398212635)) (node (lf 9445872513900345131228) (lf 882786895388770324) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 51131384569869) (lf 786467) (lf 51131384569869) (lf 51131384569869)) (node (lf 12953526441) (lf 1135007169977909302) (lf 12953526441) (lf 12953526441)) (node (lf 15906709733) (lf 1004423675799896124) (lf 15906709733) (lf 15906709733)) (node (lf 3277077) (lf 972868784883023908) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1204363) (lf 3473761) (lf 9003001991155533185062) (lf 1204363)) (node (lf 1384489) (lf 1116994970222805008) (lf 1384489) (lf 1384489)) (node (lf 1663171) (lf 860280996443275272) (lf 1663171) (lf 1663171)) (node (lf 62129856946281) (lf 8559955857719852957704) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13624270987) (lf 119859854393360) (lf 9002902921859335503928) (lf 13624270987)) (node (lf 33538124849165) (lf 774711501327269928) (lf 33538124849165) (lf 33538124849165)) (node (lf 15906611341) (lf 1044940126843371540) (lf 15906611341) (lf 15906611341)) (node (lf 136905641238745) (lf 7231790286609372577804) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12282159251) (lf 13087653934) (lf 12282159251) (lf 12282159251)) (node (lf 7852236851) (lf 117659287601196) (lf 7852236851) (lf 7852236851)) (node (lf 14832853149) (lf 1004411579963850794) (lf 14832853149) (lf 14832853149)) (node (lf 2056431) (lf 7305712375291212873748) (lf 2056431) (lf 2056431))) (node (node (lf 121508719730837) (lf 1135026965952036954) (lf 121508719730837) (lf 121508719730837)) (node (lf 7010609527555859234970) (lf 117660629778496) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15638257831) (lf 1044957722250641476) (lf 15638257831) (lf 15638257831)) (node (lf 3309861) (lf 909824986230177828) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630814725) (lf 3195245) (lf 9003001993354556440618) (lf 4630814725)) (node (lf 57727112224777) (lf 117655261069328) (lf 57727112224777) (lf 57727112224777)) (node (lf 15503909063) (lf 1044957718224109576) (lf 15503909063) (lf 15503909063)) (node (lf 16846315699) (lf 6936723444023752441864) (lf 16846315699) (lf 16846315699))) (node (node (lf 11610988683) (lf 864780749122306076) (lf 8560172059089269456956) (lf 11610988683)) (node (lf 131403384971431) (lf 819747497601056808) (lf 131403384971431) (lf 131403384971431)) (node (lf 120410953375891) (lf 105015977410596) (lf 120410953375891) (lf 120410953375891)) (node (lf 16980599019) (lf 8707628891700623392780) (lf 16980599019) (lf 16980599019))) (node (node (lf 14564139157) (lf 1135014320695902262) (lf 14564139157) (lf 14564139157)) (node (lf 11363716799950966112276) (lf 837765195719196718) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 843877) (lf 1004413779524010034) (lf 843877) (lf 843877)) (node (lf 8658034785) (lf 8560136008302017871892) (lf 8658034785) (lf 8658034785))) (node (node (lf 1319055) (lf 819740897712504848) (lf 1319055) (lf 1319055)) (node (lf 4362575901) (lf 786510) (lf 4362575901) (lf 4362575901)) (node (lf 16712016103) (lf 1004421477716131914) (lf 16712016103) (lf 16712016103)) (node (lf 3424567) (lf 882808885621522468) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11208302727) (lf 3539321) (lf 7305793456577180106802) (lf 11208302727)) (node (lf 58827026554891) (lf 756690506821730332) (lf 58827026554891) (lf 58827026554891)) (node (lf 15638143173) (lf 1004406080392364044) (lf 15638143173) (lf 15638143173)) (node (lf 8121147447) (lf 9002812823478508863496) (lf 8121147447) (lf 8121147447))) (node (node (lf 18143082815497) (lf 837761900606865448) (lf 8117459212916736180292) (lf 18143082815497)) (node (lf 7583834159) (lf 9298023796645367906344) (lf 7583834159) (lf 7583834159)) (node (lf 8191327264458147414166) (lf 129755190755364) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68726792364093) (lf 7969876222341210996748) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10537361555) (lf 105564055928896) (lf 10537361555) (lf 10537361555)) (node (lf 9076653869361651826838) (lf 1135002771931398190) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1892515) (lf 1004413779926663224) (lf 1892515) (lf 1892515)) (node (lf 3318163) (lf 8117540251321749930004) (lf 3318163) (lf 3318163))) (node (node (lf 4362346513) (lf 1116985074618007568) (lf 4362346513) (lf 4362346513)) (node (lf 139100905906333) (lf 16912449632) (lf 139100905906333) (lf 139100905906333)) (node (lf 109412288176133265261412394) (lf 1044957723592818776) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3195205) (lf 972888576092618788) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 155655) (lf 3277139) (lf 8707691956389057855526) (lf 155655)) (node (lf 88859811084653856798556166) (lf 837769590141796368) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 869299194305118368) (lf 122608834625599) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16980484325) (lf 9002641686692668473352) (lf 16980484325) (lf 16980484325))) (node (node (lf 11342520453) (lf 94568939094032) (lf 8707709980683172020280) (lf 11342520453)) (node (lf 3020251149) (lf 136349911810076) (lf 3020251149) (lf 3020251149)) (node (lf 15906611403) (lf 1004400583371014164) (lf 15906611403) (lf 15906611403)) (node (lf 66527500640313) (lf 9002902895471056437256) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1243008891726479364) (lf 963877534184423468) (lf 9003056064037875679324) (lf 1243008891726479364)) (node (lf 133603213598867) (lf 95669054717996) (lf 133603213598867) (lf 133603213598867)) (node (lf 9224371956933029675210) (lf 1044957720237375526) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9335178535360133824700) (lf 1044916484390027284) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 85837127663781805736280076) (lf 16643981347) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1116998273120780456) (lf 9298023806540972556346) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 15906676933) (lf 1062972120223285308) (lf 15906676933) (lf 15906676933)) (node (lf 3391773) (lf 1098969576328445988) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597587) (lf 3162467) (lf 7231925411090868355114) (lf 1597587)) (node (lf 57727112241189) (lf 105560632983568) (lf 57727112241189) (lf 57727112241189)) (node (lf 178125514752004) (lf 1004403881100640264) (lf 178125514752004) (lf 178125514752004)) (node (lf 7852679251) (lf 801715503818375176) (lf 7852679251) (lf 7852679251))) (node (node (lf 7453250302387237781643) (lf 13087146000) (lf 8707809059874974351416) (lf 7453250302387237781643)) (node (lf 103915460059277) (lf 6715398561528040243240) (lf 103915460059277) (lf 103915460059277)) (node (lf 12322848423038629232654) (lf 1098983322371915796) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 9445854497302812360920) (lf 765688905285795852) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 14429905047) (lf 1116999921649516590) (lf 14429905047) (lf 14429905047)) (node (lf 4094107685) (lf 136350985551916) (lf 4094107685) (lf 4094107685)) (node (lf 1826911) (lf 1044957720505810986) (lf 1826911) (lf 1826911)) (node (lf 2023647) (lf 9002812830075578630164) (lf 2023647) (lf 2023647))) (node (node (lf 8117414157133615939732) (lf 136352529055840) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 9224227823600260169882) (lf 136352327729216) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16577781927) (lf 1099000917779185732) (lf 16577781927) (lf 16577781927)) (node (lf 3162411) (lf 1062947375842476068) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10000375941) (lf 3285391) (lf 7748461271151486107698) (lf 10000375941)) (node (lf 57728185999369) (lf 136347495694352) (lf 57728185999369) (lf 57728185999369)) (node (lf 14564253893) (lf 1099000913752653832) (lf 14564253893) (lf 14564253893)) (node (lf 8389566579) (lf 8560036922513145774088) (lf 8389566579) (lf 8389566579))) (node (node (lf 11611119757) (lf 107212853477404) (lf 7969903270327254335548) (lf 11611119757)) (node (lf 1071961176664260774) (lf 7084387486198430908456) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 981902380672499858) (lf 108864469516324) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16846315707) (lf 7305712370893166362636) (lf 16846315707) (lf 16846315707))) (node (node (lf 14564139145) (lf 963877535123947578) (lf 14564139145) (lf 14564139145)) (node (lf 93696104730989123407855654) (lf 864786793483468846) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 843843) (lf 1004423675128807474) (lf 843843) (lf 843843)) (node (lf 8657838145) (lf 7748515297854340235284) (lf 8657838145) (lf 8657838145))) (node (node (lf 1269903) (lf 85769423388688) (lf 1269903) (lf 1269903)) (node (lf 8389107757) (lf 119853210615886) (lf 8389107757) (lf 8389107757)) (node (lf 136904835899561) (lf 1044957722653294666) (lf 136904835899561) (lf 136904835899561)) (node (lf 3391803) (lf 1044938474622779428) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11208417415) (lf 3391869) (lf 8707746006181656166450) (lf 11208417415)) (node (lf 102816082665643) (lf 774704905331245084) (lf 102816082665643) (lf 102816082665643)) (node (lf 1777801) (lf 1004413776973873164) (lf 1777801) (lf 1777801)) (node (lf 16712130775) (lf 7969822176946659196936) (lf 16712130775) (lf 16712130775))) (node (node (lf 1204243) (lf 13087604776) (lf 8707836088069808390212) (lf 1204243)) (node (lf 7583670313) (lf 11275206696) (lf 7583670313) (lf 7583670313)) (node (lf 1777753) (lf 1004396186532397094) (lf 1777753) (lf 1777753)) (node (lf 114852675792886373586534460) (lf 9002893890470824935436) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12550627475) (lf 1597518) (lf 12550627475) (lf 12550627475)) (node (lf 3825655849) (lf 864791191529979958) (lf 3825655849) (lf 3825655849)) (node (lf 1990819) (lf 1044940129259290680) (lf 1990819) (lf 1990819)) (node (lf 3227913) (lf 8560280123490093989908) (lf 3227913) (lf 3227913))) (node (node (lf 12953329821) (lf 837764092583575568) (lf 12953329821) (lf 12953329821)) (node (lf 1135011022429847708) (lf 981902372954128470) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 16040943819) (lf 1044957723861254236) (lf 16040943819) (lf 16040943819)) (node (lf 3342661) (lf 1044950569250865188) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1106053) (lf 3211609) (lf 8560136018197622521894) (lf 1106053)) (node (lf 127005338443943) (lf 100062001020944) (lf 127005338443943) (lf 127005338443943)) (node (lf 1153027620231119008) (lf 127558314950719) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1957999) (lf 6789068426640514777096) (lf 1957999) (lf 1957999))) (node (node (lf 2885787659) (lf 107214597963792) (lf 7748515317645549535288) (lf 2885787659)) (node (lf 59926403964965) (lf 1134992876326748188) (lf 59926403964965) (lf 59926403964965)) (node (lf 1941701) (lf 1004406080929234964) (lf 1941701) (lf 1941701)) (node (lf 113643749955258445145505848) (lf 9002983960264349253640) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1237015) (lf 94568939651116) (lf 1237015) (lf 1237015)) (node (lf 1089973376418857106) (lf 9150404810258172526636) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9224371956382669815962) (lf 1099000915765919782) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 974959) (lf 7231871355800711905300) (lf 974959) (lf 974959))) (node (node (lf 121506572230805) (lf 981902379597906006) (lf 121506572230805) (lf 121506572230805)) (node (lf 94905178124558541550665754) (lf 138550948364346) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7449944167) (lf 1004411581708681284) (lf 7449944167) (lf 7449944167)) (node (lf 3408159) (lf 909820588183601188) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1409359877) (lf 3178857) (lf 7969822195638356869162) (lf 1409359877)) (node (lf 31338833174537) (lf 14362001424) (lf 31338833174537) (lf 31338833174537)) (node (lf 1876165) (lf 1004410478170505224) (lf 1876165) (lf 1876165)) (node (lf 7718199347) (lf 891787497707962376) (lf 7718199347) (lf 7718199347))) (node (node (lf 80999653353768227677749252) (lf 138551552344080) (lf 8707836081472738623544) (lf 80999653353768227677749252)) (node (lf 103365704237196) (lf 783718700582027304) (lf 103365704237196) (lf 103365704237196)) (node (lf 63228026216531) (lf 91265840758820) (lf 63228026216531) (lf 63228026216531)) (node (lf 9445854497302006923448) (lf 882782497342259212) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 12416376969) (lf 107214598160438) (lf 12416376969) (lf 12416376969)) (node (lf 7852204069) (lf 1135001672419639340) (lf 7852204069) (lf 7852204069)) (node (lf 778319) (lf 1004403883919212594) (lf 778319) (lf 778319)) (node (lf 1827007) (lf 7969822183543728963604) (lf 1827007) (lf 1827007))) (node (node (lf 270363) (lf 136352529055856) (lf 270363) (lf 270363)) (node (lf 35738222026781) (lf 963875880890449984) (lf 35738222026781) (lf 35738222026781)) (node (lf 62129454243881) (lf 1004421477447696454) (lf 62129454243881) (lf 62129454243881)) (node (lf 3522863) (lf 891813885987192868) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1006706695) (lf 3195253) (lf 8707691962986127622194) (lf 1006706695)) (node (lf 128105521160329) (lf 1135043453861691408) (lf 128105521160329) (lf 128105521160329)) (node (lf 1908935) (lf 122604942032908) (lf 1908935) (lf 1908935)) (node (lf 139104933028069) (lf 6789203534629336137736) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3154239499) (lf 1116999920441557020) (lf 9002983988851651575868) (lf 3154239499)) (node (lf 3154485289) (lf 837761896110571560) (lf 3154485289) (lf 3154485289)) (node (lf 1761367) (lf 115461539381284) (lf 1761367) (lf 1761367)) (node (lf 9298289549712696230074) (lf 6936804511016068513804) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 972878684649324680) (lf 102265521045562) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 101717107859607) (lf 11677728814) (lf 101717107859607) (lf 101717107859607)) (node (lf 1892581) (lf 1062972119552196658) (lf 1892581) (lf 1892581)) (node (lf 141304157634752) (lf 8707745989688981749780) (lf 141304157634752) (lf 141304157634752))) (node (node (lf 1564823) (lf 783718697226534928) (lf 1564823) (lf 1564823)) (node (lf 106115557187741) (lf 136353804124246) (lf 106115557187741) (lf 106115557187741)) (node (lf 1925227) (lf 1004421478253002834) (lf 1925227) (lf 1925227)) (node (lf 3350935) (lf 990899676335603748) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122313) (lf 3539325) (lf 9002920932959310135346) (lf 1122313)) (node (lf 129205167038635) (lf 819740901605031964) (lf 129205167038635) (lf 129205167038635)) (node (lf 1663051) (lf 1044940126306500620) (lf 1663051) (lf 1663051)) (node (lf 16577781975) (lf 9002839845076273135624) (lf 16577781975) (lf 16577781975))) (node (node (lf 5570256915) (lf 92369916395560) (lf 9003002007648207601732) (lf 5570256915)) (node (lf 4362412049) (lf 9150548923247225389096) (lf 4362412049) (lf 4362412049)) (node (lf 1777879) (lf 1004403883113906214) (lf 1777879) (lf 1777879)) (node (lf 141304224719069) (lf 8560280119092047478796) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14698373275) (lf 136352529055822) (lf 14698373275) (lf 14698373275)) (node (lf 8120705081) (lf 12214599734) (lf 8120705081) (lf 8120705081)) (node (lf 7047258181) (lf 1099000916973879352) (lf 7047258181) (lf 7047258181)) (node (lf 3178765) (lf 9003074038853966594068) (lf 3178765) (lf 3178765))) (node (node (lf 352291) (lf 94564442800144) (lf 352291) (lf 352291)) (node (lf 516151) (lf 1117010363386036310) (lf 516151) (lf 516151)) (node (lf 15772246187) (lf 1062977068226936936) (lf 15772246187) (lf 15772246187)) (node (lf 3342663) (lf 1098997064119549988) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 8560181054193896308774) (lf 1597573)) (node (lf 8486322024707362447522) (lf 12482723856) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 614467) (lf 105012487553032) (lf 614467) (lf 614467)) (node (lf 7449731119) (lf 7453151213295266594824) (lf 7449731119) (lf 7449731119))) (node (node (lf 10403029131) (lf 13086867472) (lf 8707746009480191049784) (lf 10403029131)) (node (lf 7315234853) (lf 7084324435803647606824) (lf 7315234853) (lf 7315234853)) (node (lf 1941645) (lf 1004413777510744084) (lf 1941645) (lf 1941645)) (node (lf 136905775456441) (lf 666609713080860684) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1237139) (lf 1135014320024813612) (lf 1237139) (lf 1237139)) (node (lf 3825623061) (lf 7896071249239915102252) (lf 3825623061) (lf 3825623061)) (node (lf 68725718605853) (lf 1004403883382341674) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105583) (lf 9002776801278559600660) (lf 2105583) (lf 2105583))) (node (node (lf 103914654638229) (lf 1135024766928781398) (lf 103914654638229) (lf 103914654638229)) (node (lf 138001394393267) (lf 102262098362426) (lf 138001394393267) (lf 138001394393267)) (node (lf 6912794663) (lf 972885284470063172) (lf 6912794663) (lf 6912794663)) (node (lf 3178789) (lf 828760191729549348) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483134469) (lf 3309929) (lf 7453367404769078444074) (lf 2483134469)) (node (lf 2751766537) (lf 16643981328) (lf 2751766537) (lf 2751766537)) (node (lf 12027736550504854511682) (lf 1004418174752014344) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16443662515) (lf 1062924286098178056) (lf 16443662515) (lf 16443662515))) (node (node (lf 9887652997285959254020) (lf 878296495806578716) (lf 9003056044246666379320) (lf 9887652997285959254020)) (node (lf 1433647) (lf 6863008542915004121128) (lf 1433647) (lf 1433647)) (node (lf 12470404365078690807826) (lf 105015306240036) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8389615675) (lf 1062926485121433612) (lf 8389615675) (lf 8389615675))) (node (node (lf 12416458901) (lf 100066497790006) (lf 12416458901) (lf 12416458901)) (node (lf 7852236821) (lf 819750796135940142) (lf 7852236821) (lf 7852236821)) (node (lf 12987084341976450695256) (lf 1004410480989077554) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 8658067569) (lf 7231970434992514236436) (lf 8658067569) (lf 8658067569))) (node (node (lf 778263) (lf 1135043458626453624) (lf 778263) (lf 778263)) (node (lf 8389107771) (lf 1116998268758130752) (lf 8389107771) (lf 8389107771)) (node (lf 13282160193960349040680) (lf 1062972120894373958) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3391797) (lf 990893079265738788) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4764917767) (lf 3375481) (lf 8117414167024857743410) (lf 4764917767)) (node (lf 1044936279962468488) (lf 6862945485923151052828) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 15637995657) (lf 860285394758287372) (lf 15637995657) (lf 15637995657)) (node (lf 138554908754148) (lf 7748434226463977652232) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 11745222795) (lf 878296496611885096) (lf 8707908141265799938108) (lf 11745222795)) (node (lf 4362461225) (lf 105564391079976) (lf 4362461225) (lf 4362461225)) (node (lf 65426781003847) (lf 120959097602084) (lf 65426781003847) (lf 65426781003847)) (node (lf 70926889558109) (lf 9002839847275296391180) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 3959660571) (lf 1135014320964337722) (lf 3959660571) (lf 3959660571)) (node (lf 135801968418967) (lf 95665028595758) (lf 135801968418967) (lf 135801968418967)) (node (lf 1876131) (lf 1004406083345154104) (lf 1876131) (lf 1876131)) (node (lf 3219847) (lf 7969903248337021779988) (lf 3219847) (lf 3219847))) (node (node (lf 1318945) (lf 11274616848) (lf 1318945) (lf 1318945)) (node (lf 139100906021021) (lf 136354072559706) (lf 139100906021021) (lf 139100906021021)) (node (lf 7315742763) (lf 1062972121699680338) (lf 7315742763) (lf 7315742763)) (node (lf 3506497) (lf 972886377069330468) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1188972292462395396) (lf 3441023) (lf 8707908135768241799218) (lf 1188972292462395396)) (node (lf 6862972516324592599178) (lf 9297996768450533867548) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15772377291) (lf 1099000914021089292) (lf 15772377291) (lf 15772377291)) (node (lf 2039929) (lf 7969840191345168711688) (lf 2039929) (lf 2039929))) (node (node (lf 12013707411) (lf 1135014319756378152) (lf 9003002008747719229510) (lf 12013707411)) (node (lf 11215908652483279650832) (lf 1116985074618466344) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 51133398278219) (lf 1004410480183771174) (lf 51133398278219) (lf 51133398278219)) (node (lf 139104664527069) (lf 765693303332306964) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 51129505521677) (lf 14362001475) (lf 51129505521677) (lf 51129505521677)) (node (lf 12953526455) (lf 963870382258569270) (lf 12953526455) (lf 12953526455)) (node (lf 7315693605) (lf 1004411581171810364) (lf 7315693605) (lf 7315693605)) (node (lf 3326221) (lf 882796790993436708) (lf 3326221) (lf 3326221))) (node (node (lf 1466531) (lf 837765192095219728) (lf 1466531) (lf 1466531)) (node (lf 1564855) (lf 136347495825504) (lf 1564855) (lf 1564855)) (node (lf 110016824881924623630630956) (lf 1099008066416705644) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3293515) (lf 1062977062656868388) (lf 3293515) (lf 3293515)))))) (node (node (node (node (node (lf 286725) (lf 3539279) (lf 7231925408891845099558) (lf 286725)) (node (lf 1368103) (lf 95665028186128) (lf 1368103) (lf 1368103)) (node (lf 106115557171361) (lf 122607492390962) (lf 106115557171361) (lf 106115557171361)) (node (lf 16980484331) (lf 6936606350433440595976) (lf 16980484331) (lf 16980484331))) (node (node (lf 11342520455) (lf 107212852920336) (lf 7969840217733447778360) (lf 11342520455)) (node (lf 1417261) (lf 119857237147676) (lf 1417261) (lf 1417261)) (node (lf 1941707) (lf 860280997248581652) (lf 1941707) (lf 1941707)) (node (lf 66528306077753) (lf 7969876220142187741192) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14161436819) (lf 864785697394393132) (lf 8707854113463434182744) (lf 14161436819)) (node (lf 92487031319406406267060242) (lf 6715398563727063498796) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 67626072694859) (lf 1004421475300212774) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445872513900345131196) (lf 891794094777729044) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 85835946946058649289785356) (lf 1597536) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 136902151184553) (lf 105565599039546) (lf 136902151184553) (lf 136902151184553)) (node (lf 16443580645) (lf 1044940129527726140) (lf 16443580645) (lf 16443580645)) (node (lf 3293461) (lf 990883183660941348) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1335435) (lf 3490145) (lf 8707908129171172032550) (lf 1335435)) (node (lf 2751782949) (lf 12885426192) (lf 2751782949) (lf 2751782949)) (node (lf 1728707) (lf 860285394489851912) (lf 1728707) (lf 1728707)) (node (lf 7584194665) (lf 8707529810309797806088) (lf 7584194665) (lf 7584194665))) (node (node (lf 11476885643) (lf 10939531280) (lf 7969903268128231079992) (lf 11476885643)) (node (lf 59927477723173) (lf 774711502401011752) (lf 59927477723173) (lf 59927477723173)) (node (lf 1062970471896088716) (lf 1044957719029415956) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 136905641238713) (lf 8559955859918876213260) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14429642899) (lf 963877534318641198) (lf 14429642899) (lf 14429642899)) (node (lf 3422855189) (lf 119858310889516) (lf 3422855189) (lf 3422855189)) (node (lf 139103053766813) (lf 1004421475568648234) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056415) (lf 7969795161945964691476) (lf 2056415) (lf 2056415))) (node (node (lf 121508719730829) (lf 10939662432) (lf 121508719730829) (lf 121508719730829)) (node (lf 9224227824150620029098) (lf 119859653066816) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16040911047) (lf 1062957277017636932) (lf 16040911047) (lf 16040911047)) (node (lf 3326245) (lf 972875381952888868) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9463472261) (lf 3244397) (lf 6936804531906789441586) (lf 9463472261)) (node (lf 3825541129) (lf 1117010363385823248) (lf 3825541129) (lf 3825541129)) (node (lf 14430036103) (lf 1062954524547579912) (lf 14430036103) (lf 14430036103)) (node (lf 16309182643) (lf 7231871349203642138632) (lf 16309182643) (lf 16309182643))) (node (node (lf 95118293049477) (lf 13087506460) (lf 8707746011679214305340) (lf 95118293049477)) (node (lf 131403384971407) (lf 819747498674798632) (lf 131403384971407) (lf 131403384971407)) (node (lf 133605092909203) (lf 122608163455012) (lf 133605092909203) (lf 133605092909203)) (node (lf 16980599003) (lf 9002776796880513089548) (lf 16980599003) (lf 16980599003))) (node (node (lf 12416458889) (lf 864793393975787578) (lf 12416458889) (lf 12416458889)) (node (lf 1499191) (lf 105564793733166) (lf 1499191) (lf 1499191)) (node (lf 876645) (lf 1004418177570586674) (lf 876645) (lf 876645)) (node (lf 8658034753) (lf 8707709960891962720276) (lf 8658034753) (lf 8658034753))) (node (node (lf 1564833) (lf 837755296490422288) (lf 1564833) (lf 1564833)) (node (lf 8389140541) (lf 917582) (lf 8389140541) (lf 8389140541)) (node (lf 136904835915945) (lf 990902981514461258) (lf 136904835915945) (lf 136904835915945)) (node (lf 3506487) (lf 891816085010481188) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13355786375) (lf 3187075) (lf 7969876243231931924530) (lf 13355786375)) (node (lf 90068884532267570048622626) (lf 9150341751067296202780) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 14564237449) (lf 882810539720867852) (lf 14564237449) (lf 14564237449)) (node (lf 7986667575) (lf 6936804508817045258248) (lf 7986667575) (lf 7986667575))) (node (node (lf 1140957193) (lf 878304193193394216) (lf 9002902928456405270596) (lf 1140957193)) (node (lf 7583686673) (lf 117659019165736) (lf 7583686673) (lf 7583686673)) (node (lf 9076798002144061571222) (lf 129757338239012) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 114852675792889672658419772) (lf 8117450174931155845132) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10537361547) (lf 107215269527616) (lf 10537361547) (lf 10537361547)) (node (lf 9076653868811560468630) (lf 837769593765707830) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990891) (lf 1004418177973239864) (lf 1990891) (lf 1990891)) (node (lf 3326211) (lf 8560262109091584475156) (lf 3326211) (lf 3326211))) (node (node (lf 6509830161) (lf 1134999473395925008) (lf 6509830161) (lf 6509830161)) (node (lf 864795044787617948) (lf 16643981424) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 16040960235) (lf 1062972122102333528) (lf 16040960235) (lf 16040960235)) (node (lf 3227973) (lf 1044946171204288548) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 155659) (lf 3342675) (lf 9002839861568947552294) (lf 155659)) (node (lf 88859811120682653817520134) (lf 864791188308672528) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1153027620231151800) (lf 122609103093823) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906676909) (lf 666607514057605128) (lf 15906676909) (lf 15906676909))) (node (node (lf 1384585) (lf 107213926793232) (lf 9002857885863061717048) (lf 1384585)) (node (lf 7315234859) (lf 138548935098396) (lf 7315234859) (lf 7315234859)) (node (lf 14832722061) (lf 860288693830090772) (lf 14832722061) (lf 14832722061)) (node (lf 113643749955258445950943320) (lf 9002920909869565952008) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10537312403) (lf 981891932693938220) (lf 9003074085033454960744) (lf 10537312403)) (node (lf 837769598262853778) (lf 783720900679024684) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8191345281055680184474) (lf 1062954526560845862) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445872510601273245884) (lf 1062930883167944724) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 85837127663781805736230924) (lf 16644595832) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1531963) (lf 119859250413626) (lf 1531963) (lf 1531963)) (node (lf 16443547845) (lf 1098983325056270396) (lf 16443547845) (lf 16443547845)) (node (lf 3490077) (lf 801734195516096548) (lf 3490077) (lf 3490077)))) (node (node (node (lf 7158066364012550996100) (lf 3260771) (lf 9002812842170206535722) (lf 7158066364012550996100)) (node (lf 3825541159) (lf 1116998268757737488) (lf 3825541159) (lf 3825541159)) (node (lf 1459221259480481796) (lf 860290892048072712) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7852679219) (lf 828737101985251336) (lf 7852679219) (lf 7852679219))) (node (node (lf 1155085) (lf 136350381572112) (lf 9002956965054864048184) (lf 1155085)) (node (lf 130304812884139) (lf 6862972514117985091624) (lf 130304812884139) (lf 130304812884139)) (node (lf 12322920488879339945998) (lf 1099000914557960212) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 9445854497302812360888) (lf 801717702841630732) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10134659209) (lf 1135014320159031342) (lf 10134659209) (lf 10134659209)) (node (lf 4094107669) (lf 138550008840236) (lf 4094107669) (lf 4094107669)) (node (lf 794719) (lf 1062954526829281322) (lf 794719) (lf 794719)) (node (lf 2023615) (lf 6936804515414115024916) (lf 2023615) (lf 2023615))) (node (node (lf 8117414157133615939724) (lf 138549404860512) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1548349) (lf 138551351017536) (lf 1548349) (lf 1548349)) (node (lf 15503777959) (lf 909835989198389318) (lf 15503777959) (lf 15503777959)) (node (lf 3195179) (lf 1098976173398310948) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221666949) (lf 3441009) (lf 7969822200036403380274) (lf 13221666949)) (node (lf 101716168335497) (lf 138546787385360) (lf 101716168335497) (lf 101716168335497)) (node (lf 15637995717) (lf 860268902083624972) (lf 15637995717) (lf 15637995717)) (node (lf 8389599349) (lf 9002758780282980319240) (lf 8389599349) (lf 8389599349))) (node (node (lf 774704907278172292) (lf 89620667564060) (lf 8560199080687033729084) (lf 774704907278172292)) (node (lf 1071961176664260750) (lf 102265856147496) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1089988771729391762) (lf 122608834625572) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16846250203) (lf 7969795157547918180364) (lf 16846250203) (lf 16846250203))) (node (node (lf 828750302433935496) (lf 981891933633462330) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 93696104730989123407855638) (lf 9150449847353957941294) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 942187) (lf 1044940128856637490) (lf 942187) (lf 942187)) (node (lf 17249050873) (lf 7969876226739257507860) (lf 17249050873) (lf 17249050873))) (node (node (lf 1564827) (lf 1116978477548142608) (lf 1564827) (lf 1564827)) (node (lf 8389107741) (lf 119861129461846) (lf 8389107741) (lf 8389107741)) (node (lf 15638241449) (lf 1062960575552520266) (lf 15638241449) (lf 15638241449)) (node (lf 3440955) (lf 1062952873400696868) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13355901063) (lf 3416479) (lf 9002893911361545863218) (lf 13355901063)) (node (lf 96218878664843) (lf 7084333436405832597532) (lf 96218878664843) (lf 96218878664843)) (node (lf 1908873) (lf 1004418175020449804) (lf 1908873) (lf 1908873)) (node (lf 16712130743) (lf 8117396129536604045320) (lf 16712130743) (lf 16712130743))) (node (node (lf 3422724115) (lf 981877088682983464) (lf 9002983993249698086980) (lf 3422724115)) (node (lf 4362444817) (lf 136350717116456) (lf 4362444817) (lf 4362444817)) (node (lf 66526963769431) (lf 860285396503117862) (lf 66526963769431) (lf 66526963769431)) (node (lf 139105067245757) (lf 9002902897670079692812) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14698111123) (lf 117660831105102) (lf 14698111123) (lf 14698111123)) (node (lf 8120639543) (lf 9150449851752004452406) (lf 8120639543) (lf 8120639543)) (node (lf 8929278100447367282850) (lf 1044957721445335096) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260681) (lf 8707854076080038838292) (lf 3260681) (lf 3260681))) (node (node (lf 1581217) (lf 864785690750451728) (lf 1581217) (lf 1581217)) (node (lf 1135012671898615964) (lf 981902374027870294) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 16040943787) (lf 1062972122370768988) (lf 16040943787) (lf 16040943787)) (node (lf 3162439) (lf 990910671452045348) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138821) (lf 3277145) (lf 9002857875967457067046) (lf 1138821)) (node (lf 100616656707719) (lf 100063074762768) (lf 100616656707719) (lf 100616656707719)) (node (lf 1597507) (lf 860264503768612872) (lf 1597507) (lf 1597507)) (node (lf 7584211023) (lf 6936642379230459625480) (lf 7584211023) (lf 7584211023))) (node (node (lf 5033271307) (lf 102265520603152) (lf 7969876246530466807864) (lf 5033271307)) (node (lf 59926403964941) (lf 6420241649148895789096) (lf 59926403964941) (lf 59926403964941)) (node (lf 1613965) (lf 882810540257738772) (lf 1613965) (lf 1613965)) (node (lf 136905775554793) (lf 9003001974662858768392) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3691175955) (lf 107213927350316) (lf 3691175955) (lf 3691175955)) (node (lf 8929061901273685835922) (lf 7084387488397454164012) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1810525) (lf 860285396771553322) (lf 1810525) (lf 1810525)) (node (lf 115457138689183988937637950) (lf 8560036929110215540756) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 103914386186381) (lf 117658683834454) (lf 103914386186381) (lf 103914386186381)) (node (lf 94905178124558541550600218) (lf 963872581281824826) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7986815079) (lf 909834889686761540) (lf 7986815079) (lf 7986815079)) (node (lf 3440927) (lf 972870983906312228) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2483101701) (lf 3211625) (lf 8560118005998136262698) (lf 2483101701)) (node (lf 57728185999399) (lf 14630469648) (lf 57728185999399) (lf 57728185999399)) (node (lf 1613957) (lf 891817738707189768) (lf 1613957) (lf 1613957)) (node (lf 16577896691) (lf 972852292208590856) (lf 16577896691) (lf 16577896691))) (node (node (lf 9887580933094851559428) (lf 756694358065217564) (lf 9002983986652628320312) (lf 9887580933094851559428)) (node (lf 129754989961386) (lf 783718701655769128) (lf 129754989961386) (lf 129754989961386)) (node (lf 50033618214931) (lf 122606686879780) (lf 50033618214931) (lf 50033618214931)) (node (lf 9445854496202495295672) (lf 972854491231846412) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 14563860617) (lf 13087719478) (lf 14563860617) (lf 14563860617)) (node (lf 7852204053) (lf 1116987273641852972) (lf 7852204053) (lf 7852204053)) (node (lf 1827035) (lf 860290894866645042) (lf 1827035) (lf 1827035)) (node (lf 9445859000902036996286) (lf 8560117993903508357140) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 270359) (lf 138549404860528) (lf 270359) (lf 270359)) (node (lf 68723839311931) (lf 9150548936441364922432) (lf 68723839311931) (lf 68723839311931)) (node (lf 66528037642281) (lf 1004423676470984774) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309873) (lf 909828284765110308) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1543577607) (lf 3277173) (lf 9002839868166017318962) (lf 1543577607)) (node (lf 101166412513416) (lf 6346436651858344083484) (lf 101166412513416) (lf 101166412513416)) (node (lf 1630345) (lf 860278797688422412) (lf 1630345) (lf 1630345)) (node (lf 1135043461982863588) (lf 6936777487219280986120) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5301723147) (lf 1134996726765027356) (lf 8560280145480326545468) (lf 5301723147)) (node (lf 4362461229) (lf 837761897184313384) (lf 4362461229) (lf 4362461229)) (node (lf 48934106587207) (lf 122609640030244) (lf 48934106587207) (lf 48934106587207)) (node (lf 2072701) (lf 7231952416195958210572) (lf 2072701) (lf 2072701))) (node (node (lf 972878685320429704) (lf 107214866874426) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 135802102669479) (lf 11677859886) (lf 135802102669479) (lf 135802102669479)) (node (lf 1925349) (lf 1098983324385181746) (lf 1925349) (lf 1925349)) (node (lf 3162371) (lf 9002893894868871446548) (lf 3162371) (lf 3162371))) (node (node (lf 1826967) (lf 819747494782369808) (lf 1826967) (lf 1826967)) (node (lf 139101174472891) (lf 138552827412566) (lf 139101174472891) (lf 139101174472891)) (node (lf 7449976939) (lf 1004423677276291154) (lf 7449976939) (lf 7449976939)) (node (lf 3375425) (lf 1044942872669356068) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9740061023700435124228) (lf 3359103) (lf 9002983983354093436978) (lf 9740061023700435124228)) (node (lf 102816082649227) (lf 7084387479601361141788) (lf 102816082649227) (lf 102816082649227)) (node (lf 58829979639883) (lf 1044957718492545036) (lf 58829979639883) (lf 58829979639883)) (node (lf 16577781943) (lf 7231970428395444469768) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570453523) (lf 107213658914856) (lf 8707908145663846449220) (lf 5570453523)) (node (lf 7583834153) (lf 9298122875837170237480) (lf 7583834153) (lf 7583834153)) (node (lf 16711885015) (lf 860290894061338662) (lf 16711885015) (lf 16711885015)) (node (lf 141304224719037) (lf 9003001976861882023948) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 8043618171440365453450) (lf 138551552344142) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8120639529) (lf 12214730806) (lf 8120639529) (lf 8120639529)) (node (lf 7047258149) (lf 882810542942093372) (lf 7047258149) (lf 7047258149)) (node (lf 3195149) (lf 801731996492808228) (lf 3195149) (lf 3195149))) (node (node (lf 417827) (lf 94565516541968) (lf 417827) (lf 417827)) (node (lf 516143) (lf 1135024762163953750) (lf 516143) (lf 516143)) (node (lf 9224444023324234301610) (lf 1062977070374420584) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3162443) (lf 1044956066809085988) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1138823) (lf 3375457) (lf 8560199068592405823526) (lf 1138823)) (node (lf 8486285992611741450374) (lf 963872580610506768) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 680003) (lf 122604673597448) (lf 680003) (lf 680003)) (node (lf 16040943791) (lf 7748299118475156291592) (lf 16040943791) (lf 16040943791))) (node (node (lf 11476770955) (lf 1335312) (lf 9002893914660080746552) (lf 11476770955)) (node (lf 4094009357) (lf 94569274638376) (lf 4094009357) (lf 4094009357)) (node (lf 15906611397) (lf 1004418175557320724) (lf 15906611397) (lf 15906611397)) (node (lf 141303956283625) (lf 6567707499954620760076) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1237127) (lf 878307492130979886) (lf 1237127) (lf 1237127)) (node (lf 7852204083) (lf 864785693971841068) (lf 7852204083) (lf 7852204083)) (node (lf 68725987057693) (lf 882810541734133802) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105567) (lf 6789203541226405904404) (lf 2105567) (lf 2105567))) (node (node (lf 121508719763613) (lf 119859854442586) (lf 121508719763613) (lf 121508719763613)) (node (lf 103916399583387) (lf 1116994970223247418) (lf 103916399583387) (lf 103916399583387)) (node (lf 16040927463) (lf 1004421477313478724) (lf 16040927463) (lf 16040927463)) (node (lf 3195173) (lf 846774590507466788) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630618117) (lf 3342697) (lf 9002893906963499352106) (lf 4630618117)) (node (lf 7046766629) (lf 16912449552) (lf 7046766629) (lf 7046766629)) (node (lf 12027664488512300269574) (lf 1004421473286946824) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16577880275) (lf 1098953083654012936) (lf 16577880275) (lf 16577880275))) (node (node (lf 9887652997286160605188) (lf 878301993364799516) (lf 7305793462074738245692) (lf 9887652997286160605188)) (node (lf 3154468903) (lf 7084369471799921393704) (lf 3154468903) (lf 3154468903)) (node (lf 12470512451469747699730) (lf 122607492284452) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8255266907) (lf 1098955282677268492) (lf 8255266907) (lf 8255266907))) (node (node (lf 14563942549) (lf 107214598438966) (lf 14563942549) (lf 14563942549)) (node (lf 7852040213) (lf 819750797209681966) (lf 7852040213) (lf 7852040213)) (node (lf 106390194929471084095537184) (lf 891817741525762098) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8658067553) (lf 7453331363877431509012) (lf 8658067553) (lf 8658067553))) (node (node (lf 86441664369572614215221262) (lf 756690501989793808) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 33539064438813) (lf 1135012667536048192) (lf 33539064438813) (lf 33539064438813)) (node (lf 13282196222757368004648) (lf 1098987173548294214) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3506485) (lf 1044936275599491108) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4765048839) (lf 3424633) (lf 8560136024794692288562) (lf 4765048839)) (node (lf 127555698237576) (lf 7084306414808068325404) (lf 127555698237576) (lf 127555698237576)) (node (lf 1777861) (lf 1004400582834143244) (lf 1777861) (lf 1777861)) (node (lf 138555110105316) (lf 7969795155348894924808) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 11745222791) (lf 878297596123529256) (lf 9003056046445689634876) (lf 11745222791)) (node (lf 3154452497) (lf 7896071247040891846696) (lf 3154452497) (lf 3154452497)) (node (lf 47834326425623) (lf 122610311200804) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727329366109) (lf 7231970430594467725324) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6107144219) (lf 13087801408) (lf 6107144219) (lf 6107144219)) (node (lf 7010591510958326464662) (lf 1116988373153349678) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1925351) (lf 882810542673657912) (lf 1925351) (lf 1925351)) (node (lf 3252619) (lf 8560199058696801173524) (lf 3252619) (lf 3252619))) (node (node (lf 2214830097) (lf 963862685005709328) (lf 2214830097) (lf 2214830097)) (node (lf 106115557073053) (lf 138553095848026) (lf 106115557073053) (lf 106115557073053)) (node (lf 7449960523) (lf 1098993770618060882) (lf 7449960523) (lf 7449960523)) (node (lf 3522881) (lf 990900775847247908) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1188972292932182022) (lf 3473791) (lf 9003056040948131495986) (lf 1188972292932182022)) (node (lf 8633913991695816810658) (lf 105563585773596) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 14698504331) (lf 105013292859412) (lf 14698504331) (lf 14698504331)) (node (lf 66528440393833) (lf 8117414143935113560072) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14161191059) (lf 878297596391964716) (lf 9003074066341757288518) (lf 14161191059)) (node (lf 1466419) (lf 1134999473396383784) (lf 1466419) (lf 1466419)) (node (lf 67626206978131) (lf 891817740720455718) (lf 67626206978131) (lf 67626206978131)) (node (lf 139104664527037) (lf 801722100888141844) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 33537050976269) (lf 14362894422) (lf 33537050976269) (lf 33537050976269)) (node (lf 136902151184567) (lf 963870383332311094) (lf 136902151184567) (lf 136902151184567)) (node (lf 7852564549) (lf 1004413780195098684) (lf 7852564549) (lf 7852564549)) (node (lf 3490065) (lf 891803990382395428) (lf 3490065) (lf 3490065))) (node (node (lf 3020234789) (lf 864786790262095888) (lf 3020234789) (lf 3020234789)) (node (lf 1564847) (lf 138546787516512) (lf 1564847) (lf 1564847)) (node (lf 13429734148749317144620) (lf 5460866824533992112136) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3342667) (lf 1099005860212703268) (lf 3342667) (lf 3342667)))))))
set_option maxRecDepth 524288 in
private def p30804 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd9e1fe8366875b0fec1d643a787f60e9a1d2c3fb074908860fc8220843b07e410e422383f2088a141c1fb05050c3e0fe830e862707f418944d3884e134a266c4270999086e0fc821a89d714e427544e98a7213a2273c53909cd0d7e1fe835e86c70ff41b1465f81ba197a896c3fb22590c5e0fe8316862307f4188431583fa0c52142c1fb05091126211844889a3109c26844e38a72138a272c53909c9103e1fc840e88230fe4208440d87f2103228ac5370a29144629b85108a1f14dc28745138a6e144a904c4232411480e1c19202a3fb13d48fe44cb884e132a8d7c1ed235d452e29c914aa30707f48c1515587fa45521aac1f906a90b3e10d82210b520b3a90dd12f0442169423947958f2a06fa90cc0430861485e2c385d3242b158432b48139052204a3e2c8610f89484e0b481a890b31fac42c521183da104a907c1ef082548360349207043d1ade03286b6a4171cdc16481daa41301c42d78448a40f037c06e802e8863106421852058ac6008c10f520387fa19bc0908362a40314bc3a6853ea3ff0bac1768a2c899f109c26751fd824647c28fdc1e31056062c3c8c7e10f2147de36483a68a8714bc2a14e2387fa04841af4e0b9046217e430885e9bff47dc7058183030a37fa705ce2302fe382a8fcc5a50ba547de70b8e07030239fa8fac71b0e461c12267c647099d47ce0b380c1035147c629c8675088a13a2267c107099d0ea61fd83a8a3df07040e5814e8f671f543d951ed8392075c0a751eb81fe13428f4c0650441132e29b85390995479e2d685a90e6d47960f5814e969f0b9c5a751e3884e03fc26751e18d920ea28efc7510821477621384cea3b720f43b8c81d0ee147660fc85a504390eae1fd83aaa3af0fec36483aaa3ab05a40d751d38e76193c37442d187fe0b428e8c3f903da10328e7c5750b7d47364ea89db05ca278a8e5c2cd2393188430f856ea38f135c279426b83ea02541354433852e10ca8e2c44908e5470e2ba8430a3831c8c38c86b4a37f048c27351bd87f618e431e83ac885f00fc21751bb8382072c0a847ad83ea026413544338af6177420c81f5012a00fc13587ad08651fae40e87eaa37307040e581568f0f20743c351b78b161bfc32b51b58e0219628d9c7ed0f131f543c4512f8b5e44ba8d8c7510e1546be1f18751082546b63a08404a35714bc3a48540a3531064217c57b085d469e81e879ca34b1b0c3a787368d57108c29c84488d3b1a743558736a347026413447b990ce1ee28d0c2e105ee27fa8cfd19f0b0215f487d519f9fb215e47ed4159847a08c47be415582aa070c0ac519d820e134a1a7c3f5069d466e3b587e4a33300e42175197884601ac22441898a5e15040c491959042464e437878ca32307bc8c7c12302ad1b0e36286c30add087e0fc821ea25f07e4897441587f210528c6c5870d4e174a8c5c7dd104f20a44135189809a03e40175187824207bc1be8156a30b1b040b18394a307191c0838312836718dc2b7866b0cb506c60d881c1036545b62a9916d0c0546062ce805f088545fe82b807b22fb1e7c3b5c8690ed545ee07e9179809a45de0d081128d6f01c423946b38d6e1c6c3595175a2ba1e828b9c24520ad211e36f86028ebf1d7c42385fea2e31d643f1516f847e0a2482b516d9086219c416516b8c4e17fa8b4c5db0bfd459e3708600a2cb07bc0a9516383d6054a0cdc0cf0322066c0ed5161885e180c8afc7e722bb216c42351538c4e16f23d6d1530f59456e11f9056a2b33eec8abc329216d455633c812d06c51fde3fb915390ce1f8a76cc4971db145463fb88670f39081601f81f50526160c102514f827604bc0ed514d8afe010c219514b8cf204b4273514983c606fc29f879310f2207a3c2c84d0f091a5e34b869f0e6d451e0c080bea28b07140e182d10e560d928a1c6c70a21181604f80ce86ab1694128835500da0882300c6050a8e18028a0c13103b544fe2ed8602a27b15bc31186390e6d44ee2a485bc81f303ec07c81da8e1f0ffc167470d8e1a1c64387512783fa449a3f9c81d0fe51fbe43387f68eb31d643f74f958bba176c7ca503d90ce1eb241bc12303b520362ee85db20791d863b0880c8ebb1d7441b47fd8ff2216c40547af8eca1ec2165c3ff05951d963b287fc8f571eac43487ae8f53219c3d451398b3616fa89bc0ff022544d6093812b005d04960948125005d44ce08f811d005d104e1fc8412a2631b1c0b58510a25f01c4110512d87aa07b42094b6f8f9621e44354ae381fa0c4a32fc7210e3a09bc16746598cbe156432c4ac995c60dd41b5837315912b8e8968b6f06da2b8a896c36f06ee2afa762c29d05360a24762512b9fe60a8c75b4b19a0020a8c75f43b987720f0c1d88b1887732c6c1dc8b86a25328f451c84ef1469449e07e863d062544960e181cb035d448e0f5812102ad447e0e281cd035d415e0f88204a08f415c823911f1fa20c6c8315057a0ae0cc418c832d1f5d4486390871902d20ea288fc31f066a3e7a88ed11d12ce226c173891ea23b447449582e31159411e8239057a0ae0c9419d8f9ca0af3f0c1909056a08f3ec48238329211d447617282fb1121446e390871f223301a403681daa22f0b9417d8a08a22b0134089442d883210b2889d113222a00cc01b8e9ca22b444c707803d1bfd444e01a803b00823802888c1e90809) (ReplayFast.packedGroup 6 0x4c3e0f7840ca61b016401c930b80fa466c216530982ea1b4c28852b58e7e4ad2983c15d0d7a0e528ebc3db23ad4c1639f85190a814c0e1ef8412a6031c7488d82d0a5f30e1c97c52ff8a3e063297ec7c50f9d21063e68840a5f7147c57852358a3e48d28e5c58308611bb68e586eca5f31d4c20a5235878248d297bd2f7049608f47df52f79ce208fc71747159046209442f88510d2a1c543145189813e07ec8c452f58a3a2f9290fc1e302be146c90f853ea5e70a8c14e8eb0a2573b6c14d8fc09de344ac14e829b1de14bc609684eaa5df1aec91552ed8cc61a4a975c16503514ba61fd816903b54b9e0b483aaa5cb05ac23e851290b315fc21888590ca14b8e517911714a14ab608d92aca5c34af482352df813e4b72948d29108614b762f58280a4f30f7493c52db87ca184496cc0cd05754b5e0b491e094330dac50c52d58c7a196a969c11b0cce06fc3e3834ea5a3037c10c82d0a59f1d8426052cd808e033a962d2c502de0c3a965c58b0cad083e02c820ea5930b2c0e98366a58b460c9628310a58f1aec37552a1a542062a962c6450a214b0e06683d923a94b061af867306294afe1809180a57b03f418752bb825a13a295cc12309d14ade17c82f315514ad629f91cb0dd14ace3e48876a4571cfc91552b1a40e0b42957c427084a143a956c667069d4aae18f9180a55311fc0b98512a54f1e5c4034b9b8d7a1aec5cd52a586f6105438d871d25314a8e3c8818ca5431e3c3e8523582ba1af491a818ca53f0134067478d8a3e1e3294ec26f0e1d4a6e05782b8a52f084416682cb0e564a5a933c4b1095e1664933847aa5330844168929783a60d9292dc3d324b54a563be87eca5271fb421852918b7e4a3e3ae87e4a51b01248d1802ea517472c29f52898b0e196a943c12102a54a162ab85670cb54a0e0f581aea50303dc8d0527f8f1e1f7292fd2470861496e92f826d082607040e2925aa4fb0714209525782ba495a93dc16502ce00ba92bc3c124ad49e60b491d6a4ef163c32d52758efa212a939c6710e6d49c630e84aea4df190439b526d83da4752935c75d0f3d49a63ee88270a8549760b4925ca4cf1d943cc52658c6e196a931c51f0e7e1502930c751241d497e13687190e3a0eac0e69236a4bb09b492dd23724b31c941d552578d7a0e5a92ac5eb04fd20de29c8836a4a70444087802ea4a320c440884e0a49f17e425351ff8e9247fc8ce524d8eba2112925c20704b5492616582d10c3e0a0a923c7a70fd949160e9814ea48709c42fb5241824a0d9291fc6d30a2948f60f78385082948ee0908362a4731b340b6830d075948de136870ea46b1bac3c8c79110e948ce13082b8a46307140e98150a45f04841b2522d80ca087a915d1ff0a8148a62d2821ea44f45d4301522183c64882912c1750da6144a911c72b09d148868ce921fa32a063290ec15502420e3290dd18b0a8148363638512a4171d843f4520183a6055a8ffc6eb2397215c41051c388621fac3cc51ad8f661e6a8d1c06100c6076a8d0c7630f3146662c285d2a2df07bc20a5161837e20ca8a4c58523f1451e39f851f0a7d45163e9882aa223041c323831491070054010811291030ffc905419b809a066a43fc52f229121f620c9160859f07e4167487b83f2486a43cc3ff239506260f1818890df07e4906486d8076451a423c579108d21a617491fe90cf00e48e1486185f2468242dc3f12359214e20c91989053178c8d1481d838e4512402c57722dd099e0fa826684d307d413445418a5e150221ec41b0879110e20d8442841f07cc107420d83e60832105c1f304150d361fa834c86970fd41a5439387e60e4a160c3f705810c1e0fb83068fc30fc4888440587e21012215c419085512fe20f84be887f106c21f44418836110225dc41f097512f620f84bc895f14d425747978fc21e5a3efc7e10fbd1f4e3f087d28f931f843e447b58fc21ed20dfc829037d1e3e414878e8fab20a4402477f90521dfa009c7d500251e9e3ea87a68efb1f543be47738faa1dca3b1c81d0ec5206640e88188ef720743bd485190a62142401c85310052046430881090af21bc43647cd90de1f323dec86f0f7920be43c882e8ecf21e43b3480190f220023e5c8790f951f0643c87c0909b213442b481b909a206a40bc84d102d1fe642d87f88ef3216c3bc481590d22052416c86710591d5e43387569013219c404471790fe1c5a43bc8830e2d210643d87169067220438b483190fa1c5a417c8770e2d179642085e48aa720bc2a9482d905a154a3cdc8330aa51e664188552837f1e640df47978f3606fa3c9c797037d1d9e3c981be80271d9c00947638ec6004a3adc75b00251d5e3ab80128f1b078c2978541104221bc3c6815d031621b435e86e9103e21e43e5832b07290e461f98390872b0fcc1ca439787e60e5a270c53309c112b629a84ac896314d42584479883a11e223dc41d08f5130620f84c08a7f14bc29f453d8a5e14f28fbc1e9240147ae1fd91f6a28714dc8a151df87f2477a8f4c1f923d146fe29c91bea3c30fec8f051ab884e47aa8cec1e723551eb62f187aca30b191c8ce514d883245328c0c3f3230944c620d91808a4f149c89842cd87fe0b32169c3ff05a509f60fd827c850307ec140427f83f609fa286c5370a191206212848095c707f4571436187fa0d821b2c3fd06c9)) (q (ReplayFast.packedGroup 6 0x4e32625c1d5038e055a14fc3fd157e0ffc8ec8253038e09440ea9339053e2afc1fe83ff23b209446648d5f1b56449c18d8d3a853f2afc1fe83ff23b20944129829f1b7e30ac62591270636309a6dfc29f0b060ff455f83ff23b2094c9cd85a50446014c6df429f87fa2afc1ff91d904a64e6c2d2822300a6089412883fb07f230746608ce922ee4e34629807b0eda1dcc3bc87ed10a615ec672939f198a100c14f8a1b017e27bc1e0861114614e7e0ea81c70dfe19643528156a2ef0ff455f83ff0b4a088c0108015273e45dc662539f87fa2afc1ff91d904a64e6c9cec489093612746688cdd19ca176c2bd86e5054221f29cdc045007230729ccc56705094e5e1438289267e347a6efc0f11bbd4e5618d93771915377e1fd83fd1a160c5c31e8ddea7270c749bb8cbca723025404b938f9a3e4d8c6cb538d81ce314a9c5c0390862466c03d538585760ad42f582849a370a1c144933f1a354dfe9bb8d4ea67f0fec1fe83ff04fe4cfc13e537da6fa15dc2ba8cc8a6fb368c2c18ce0a65f1f143c945bb8eba16ea6adc2fb05ce2d1a66cd34b199a4c9c11293350d1a11b466c42918ace195a05ad377016a332469d937f06420c6c6d58d771abe162c37f938a816b4ddc9a58291199a32f46ad8cc12712307401c805b016a33a41958c7f265e36fe112935e816b4d2c1488ccd26ee32f46ad8cc12712307402d803903ee10641fd83f91b7e31fc0778323198a1bfc1f583e902f20a1c15782b31972314c04a80e70eae1dd405a4dbfa69633349c48c1d00b600e4670859903aa1cbc0a284e919b210c43f187590886135c66a8d7b8c76478a6adc3fb07f20c7c18e831919d231fc66286ff07d60fa40bc81a1050e0abc6298cb9007e10c494a8c2085230fec1fc804526fa0a44190832706364e146df858b1af6356c1f48287055e0acc82b87a50ef60fec1fc83e9050e0fac0bc938b1a363084630538b87fa0ffc32e86590ac20e2c10e4d5b808a4d2c6ad4d7b808a4d2c37f8d5b9af6356c2189365185e4e2612793269b7f4e14022934b1b7e32b46b9932f049e312c9c3c05b26bf4d7c218538587fa0ffc112821d264e15542b08d871bf209146254d87847e361c9c1c6ff0cb90a469bb8d571a9e0a441128245264e309a148d31f07f60fe41438cb31a2e0a4499b8d36a6fb01149bb864b06520cfc19a8d331a9e322c997822524be4de682b8805050e32cc68b532f87fa0fe49974d3fa6ee4d2c1fe83ff0652011469f8d5326f2086c112937d27030a7482b537f99924dbe1948d3aa6b30fec1fe83ff043608740109358a6a3016c03e534fa6960fec1fe83ff26de4dc49bb8cbd1aa601149a8855f26f2086c112937d20ae0a1c14a934ea6fb08942cc937b8f3e1d748a95379a6a2157c02283fb07fe007c0328285184e345c1229367052a415a9a8c04507f60ff41ff821d0446089400f8065184e4d9c82b8287052a4d429bbc3fb07fa0ffc9bac311061e15849b9c02104454dc61fd83fd1b56320c69d536f87f60ff469f8c831b7d4db604f8284a6d7069c15b5369812a02e261bd34b07fa0ffc2c985990446019461b53678f4a1fac4295365806e362e02d935e840b0fec1fc9057040a0c9c190828718f232a46798d8aa6c70fec1ff93618bea02ac142535f8fda4d763b9807ca6b7088c9acc561062d4d5e25f93558ec21fc29a9d17d20ad4d4613e8d16a69f09fc68b534d8c6a20b29a5c3fd07fe4d262d7807104454cfe2af801f0445343e04b8d0ea46702642f1847a9a27025c05e4d0f8f4a1dec05e4d0b87f60ff40838647062d33fe057923299f745742fe4cf787f60ffc99f4cb387f60ffc92a4abf957e32ca679c1a107cd33be2b8916a990718f41884c21812a02f255fcabf1a1633bc18d8cf30716308262bc7790f41308662b8d0b19de0ca4689832119ee0c6c679832719062afc1128141184200dc67d87a520ae15f49a38d0e98af342c67783291a260c8467b832719060fec1fc828707ce0fa40d086ff18ad33ee6858cef064e320c18d8cf30282308401b87710fd633fc8e58cfa99ff342c677832719060c6c6798141184200dc55f822519fd4d1e37f8658a68b068c88a53438dfa196267fc07d00b6112c67f53418e060faa99fc09f04f94cf63cf875d0f4245742bb829d0c4e17fc2a485baa67311940ab53358b32473a995c08f02ad4ca631a80f7097d342e1fd83fd06224af431e8c83067e344a55fcabf265233ba55fccb326724cac1fe83ff07f20c9c18d8c8319e60e340a08c21006e342c55f8aad266a0b5c82b4c579a1e0aa462b533b87f60fe430180bd0dae05e41f5532fa65e0e3299cccb30b0615f467d84951a1d4cde37f83e8a66b1e943b882e301014cce27c86b0a66318ec8d5532f8e421cbc996c6af028a1ab2995d32b265233bc1fd83fd07f232cc18d832719e6320c1c681411842342c567532987f60ff49944d0b848a0ca468586a71a254cae1fd83fd060233bc994c311257a18f46418d13067e32ca993c3fd07fe4c96032821aa6470f1c42d5321876e046c333830106d60d3c42d87c10fad4c7e022931d8856491e9239056a63701140208f1aa63307ec0fc82cca62f131c275526f8c8a49ba98ac66506020dbc1a653138d7a1baa94ec02f240e4a72938c70f05a209c410a856e81b7036c93845538ec2154a988c12302a1) (ReplayFast.packedGroup 6 0x31d6218915f0bfd305e1fd83fd182e0c42630c431241612fa60bc567182e321c02280b5044e0a2498e4c5b81da377a623c7eb2299310e1fd83fd190530de012830e984b0fec1fe92bc982f0fec1ff936c957f016403e421d85fe0fec1fe92bd26e2081619f8c96816b2afc9bb80b5182e08146668c430aee2afc62e8d3b093a34fc9a740b5982e333410e803718c208146218577016a30946a98d3b26ce309e1549056816b02d460bcccd043a00dc6308205188615dc24a84970906124c6128d5318ba350c6a582a90bb6025c82b879d0f4a1e843f7877b22ba30da423c5dd108d087655f937704390a7e04b84fd08f508766138c61040a33346218577053e087469d84310fda1e9c82b880526f20a7460b421d853e08146308ccd188615dc10e84950906415c6a98d430f42189c2ed875e853f08146668045007a34ec24b8c5c816b33346218577053e02d455f4c27840a2afc1fd83fd07fe157c2b382230042019418b8c26984b4ddc55f4c17840a2afc1fd83fd07fe354c6978c47050a0194012935a88cf45d42ff4205840a125c60b8467199a310c2bb8abf26963094630905718b61e848ae92470bba176c69193631b5d3186621823f1999316e6218599184a305c2338ccd0aee4dec82b4c3788f630be05e851d227d30966128c79182e08142338ccd188615dc11f90570f4a1dec2418dcf012e02e40738463188d309624a8204982f081410ec42918c23332102cccd157e081410e8287267e305c1448c5a982f0a6c666421d88ce33346218577157e4d2c10e824520ae1e943b887eb1b964d446c9421d840a119c6668c430aee2afc1fd83fd07fe30dc82b8d1b044a090c190821b043a4c9c60b8c2f003e157c6198285086230943f687e70bba02543be915d267530de2338ccd188615dc3d287eb08621e7c3ae8abf188630dc666857718664c9c9c482251abe11b46ce868d0b7d08162338ccd188615dc55f82051a5635b46199327044a415c3d0915d093a31d26b6cc43157e4d2c6c98ccd0aee091482b87a50ee24d42695c20508ce3334621857722b63334621857724bd346e6668c430aee0a7c55f9057044a02d49938c46840b333455f820527120c6c68d420588ce34ac55f8287267e33346218577086208146128295093a311a102c7ed0f4e2afc143933f08ce33346218577053e4d2c12293651a4602d414a82049a572afc9cb8ccc98c30a747ca4467999a00dc01e8045157e0c6c1948c1708ce125c6194467853e2afc39083fd0e5e0ffc03293890446357c6b985550ac2119c35a865a982f305c9c48c6098eb333462185771b4e45ac2ee85db271d310e14f8abf18864e246b68ccd06364dfa621c29f18ea310c24e8df49887333414f8abf18860a1c14a8d2a98870a7c6218c751b0e36e46d18dcb0fda1e9c6668037272536e624b8c749b0f333414f937d0afa128c6fa4c75853e36e46fa8dd9053e31d46c38ccd053e2afc14382931a574cfc6954dd9853e12549be4d87853e36e46fa8ccd188600dc55f83fd07fe376482b8225016a08749ac858d0ac2353c19483211b0e37e26ecc29f0f4a1fac6e584951b45372e6668037086136e614f8c75199a310c01b857d055247349c68dcb012e36e43ce87a50f421fbc3bd87eb22ba11ec05e86030a3a37ac24984311b4536e614f91cd199a0aa42be8abf269636e402d8037083607c40ea83fd0e5e0ffc82b8225048208749ac8d6d0ac2164c6a78327194a051427491e31bb218d4940538d853e333463a82a90afa310c01b93631a564e349c9c23d20ad4e3604a87a50ef64ce607380b8a39b17742ed8d2b26c6372a666d339199a4734629803f08c6332299cd1cd199a30740198c52a39b4734666939b2671473699c8abf264e473414f8ce10c4e15c41fe83ff00ca088c2c982250b7a20f43f5842aa39b339424e8ccd19ca314c01f91cc99b3336401c803318cd3366619803f182d33366668cd92673125c664524d85b20bbc5a647778eee1dac03d52478ae22afc31385ff050e0a3c151933f18b5477631382a30bfd36fe2cc85bc999b477414f83ff07f233846298ce50ae2333465c85dd052e0ae43138b0f163e17fc17192471091333614f8ce10c4e36fc112829f19c22afc9a58ccd267e0a1c9b18cd10bb615c42cc85bd249a17fa923c77b26d1477666c91cd892a33226dfcabf19b20a7c6649327092e3074670938d07fe0fe412591cc99b310a414f8abf1b7e4df467084310fca1d749c48cd9198136fe214829f157e4d2c9be8ce1199a30742cc805b0496214c3f687e50ee61d7403d85bd271a189c24e8ce4853f2afc1fe83ff23b2094414f8dbf19824e4c63f4dbf853e2afc1fe83ff23b209446df4f95957e0a1c99f829b05124e5c62d84a31a5d36fe9bb8dbf191e0c9c6994dbf86664e52615c63b23b90a7e1fe8abf07fe47641288253053e36fc7ca833518553e566df829f066a3e528bbc6df227d3e566df80371f2a0a7c2c083fd157e0ffc8ec822504a2357c68d924710a53e5655f83fd07fe11940e391d904a609440ea81569b7f0a7c55f83fd07fe1694111801f00a64764112825104a607540e38dbf198a3e5499c8cc89f2b30742bf939b08621fb43b9807b271a068494f849d0912126c14382ad19ca33747ca86df10f936fe60e8c4b08ca33242bf939b08621fb43b9807b273a))) (q (q (ReplayFast.packedGroup 6 0x2f4c24c849b1bee31dc217803f0fda1df454882fb082a2e92548c2a31a7d298e29c85370a322f3a523c53917ad290e8d9810c902b20543f24a418456338a519c2a919c521069a38dda8f9b14e458e884114662ed452285390a6e2fbc39881d905c60bd45ad8af30e1e0b4491b8211071609841038b9916fe2fd498a81630d820ec43e187cd072d28ce29c8bf10e3e07241c4841307a64c0c5fa83af07c22e6454887450f1a2fda509c3e50e15210660a871f03922104519838508260f4c98183af07c2290417c8c15108228cc1c281c90e3e104c1e99303075e0f8452082e107120df43a48a1294831d2429c8ad114c61e3457b4a33982a14e45198a4114860bdc4ef4a438a7230545198a2914830be417d8ade946721043a4873103b214e4296853707160e0451982e705f62d245d18bb1176e2dac16892370c2e19941038a43171128ce29c8a1305ca28a2509c73103b214e42968537146629045018a13148e185c16892370cca081c50f8a43a62a1b0495948418a7221045d982fb1485210629c8bcb0c2e14dc5f6871f039214b41be838908260f4c5be8bf3075e2e5c33287430d82210495f4b1d8a722c745e9525f8536338a58ec539163a497c17682f125020e144ef52818a7228a292fc53913e62c7617c82f305f62a841c28b1ca48f00cc073829b22eb4d4c04051398a7231dc2ba925f18e24a0499391390d1a318c8ba84310fda1dcc0a08c191b16491a89cd32718ee15d489c5327a64e31da947c0ff09a544e689c883d0fd645d4218528198a24a046288c77251e19f4021857508621f943ae932722714a3e628928f18ca46dc31e8c5f064e3152947d34f18a1497e63b8575251e3194993925f18a2010c21887e50eba44e433e934f067a31f29a7c58b0cb618f41918c5ea4bf31dc993925ea69714e429b933aa68f18ec265533b81fe133299bc42723094a3e9479327847e3152978c703034a14aa947d1750aea10c43f2875d227219f492f8c51268e4a0663e833f18a933162de8cc500f5497e8ba857508621fb43b9925ea39b4734635525f8a72050c60c9351248f01f46358059239b482462c5175808a315289cc5750a724cd46359209227231628a6c575047e4c7a7caca8f1c1314645434df58bb637ae2bd8c749bbf07bc1c484149bb307e412c4dcf9c161a4a6e5c38106c936e694785bc9b5f092c8a94d9d80be08326c7c5a51a55361e3e683949ae735cc194832b1c1d35ce709833f1c5935b61a882d08fff12fc00684428f67178c04a829308f61ffc3d9877d0f4e09a405c8d5785be415a6a9c6c70a19350e2b082208bfb153c2fe4d3f812e02e2049c41f01ea024c3ab4d37829604e40ed4d3382d61452697c399062911062cc805b088109ae2ee829704d534ae1a882209a471b24383420f8b36083a68dc5990b7d345e1a88312995b19e49784ca9807a00dc7044c97a41610c2647c15104aa054a63fc74d0a81313e1fd83f9266d1ff6131821d0ffa34ec1938c968ffb31fc131821d0ffa31741938c4e990f1aa48da47fd99161ff46438c8b064e345a645c2ad19ed1ff63fe8c8f19160cfc6ab4c8f8ffa0ca41938cac8ffb160c02283fb07f21ff464584310fda1e9c6478287052a0fa437f8ca88ffb346c19383fb07f21ff46a94c9381ee324a647c583008a02d41fe83f920ae0c6c112822d191e0e343538ca49a370a541938583008a02d41fe83f908621fb43d39057066608941168d33071a1a9c6a74c938c6a130263fc263043a31fc69b83271925342e37e8ce98b16197263fc263043a31fa66ac21d199b0c8469d4cc585ce083265cc583008a10c263fc3210672322a623c5dd0c05305e354865896771f7c4324263843a098c6628cbd07fa0fe459d830107622da259dc3fb07fe0fe4293cb41170e0b8c50e4263843a32f46648b3b19aa03dc31a8c5307f60fe41318cf707d20f9c65c81a1034e31fc60b852719c9305e02187290e4217e42bd870508621fac6854263997a098c6608c5307f60fe460b8c7f188e03341f54c478086314c6748ccd0fd6311a60bc2b319ca15ec05a8141183a4e6c02c823126bd2cee6298b3b18a6305c6858ce9865633a2685c84907f60fe46668cf707d232e436b86ff19ca15ec2ee828f0c05333642483fb07f20a1c15982ad19ca32e42bd85dd019a0fac36b8602982f010c62983fb07f21fac1958ce9188e0fa41598c16988f1bfc60bd1a919c92cee63f804d16752d4e2ab82909677068489b47fd8dfe0acc1f44263997a314c1318c7f016a0d241fd83fd07fe0fe418c8cc503420f9c1568cb9057e2cea131c31d1979087610e8c1704c6314a293c4a50922337466880990bc613f426087fd08f5098e6858cc907f60ff41ff83f9061e4af4188802518fe159c31e828519d232e4666826307d60fa40d382b3188e337436f8ce484c733a466a8cc918fe1ca41fd87350e420ffc1fc86d7188e0f9c0d3852719ba1c142488cd109fa2e3c5a98263164d311e14382b319ca177462388490c0533366748c7f067a331262dc7a90419305e10e8c170afe332260bc21d07f60ff46418ce8843b0bfc10e85830b024dc210ecc25043a305c62d8c4318f5316e10e8c25182e0cfc6274c17982e0cfc02280b508621fb43c487a71886089c62d4c798bba17fa62dcc5b07f60fe482b8339050e363c1f381790219) (ReplayFast.packedGroup 6 0x3dc407801300a610ec3558d948a0314dc5e18bd9015e129c2c585f909b6025c32581c903a214b42ba803f08621f8c3f687e90fde20243be881b053e298c2a785e1098203cc07a84ff150e148405b81af0dae1cfc06981e7075e1b9c32e88730c7a301c0df44ff8a6e2f6405784a702f206145f6851f151e1bfc14d8cc689b74d1c6e18dc91b3215d401f84310fc620243198dd10b16136c6498d450c7a197437f8717030a35fa26dcdc9268e370c6e8803f0aea10c43f1841f0a72140427f853b17a22f144c284b5096e035c26d8dc508a636c42cc843b105a1d5c30d80950bcb12bc3ea85e489b72f1429c8bd1181e14b426d84d71b6212b422b8807147230ec07287968a774d1c6e18dc90a02162c20f8c0f0a7214b428c851b0e2e2f5c4c88bc9096e035c669865d0cb218f46a2831b1aca1aa46e284db09ae14ec3cb880709591c5e05781c903a2184437f81af1afe334c1528a6a8c6702bc92744d9a68e0014393871f0a7214dc24a845f08c6112c26c8dc31b8a37246e88a331b62135c5e88bcf164a146428d8a4714262a1226cd34717de13646ee8c3d1b6615c4019805b09ba1c5c3fc86328e2f1db403e46338ef220c226ec24519ad136604b85390a5a14dc27e8bd9178626045e78a3717b6079c06986170e9213746068dbd1b6a12c42ed84db09b2201c401829f0f2e1c5c3fd80f50c664b3a26ec41d0a5a135c26e8c131bce150c2b885db103e2004417863324cd2fbe9a38de31bae37bc6208db70ae2016c2cc84d708861d6441a8dae97db14dc5ec8b270a3e18445ef4b89a68e02bc0e481d10a6e328c64e81ab193e13f43d98a87193a328c9a38c9f09fa14dc5b5c0b3146d1ece27e8537164e13f43d98cab0ae2176c14f87ef108645aa3d9cb6b030a325464085770f652dae29b8a868f6700f415787b31911298e27e8c9294871d742dc4831a2ba20c2520c0fd062928ce1548cd29063025c2ed829f08f620c41548cd69063025c6174811a24e355223cc03d0aee1f8c3f687ef10121df43d39057048608b41228831012e02f44088d851b0213f423c48319afe0c8441844798c96324c23c88319a0635946a2879586a2449a23ccc93012e11e405e847b0172153c0ef80d3098203cc07a87951023061462081411ad51e562968c09068a1ef43ca480b8c7a34ba3e6c29718424a548d4479390be20c2266ce0b0d2903664088792800b298c6e68b890bb603646d284cd1bda2dac6ed84fd10161f346fd862d0982003c002847b0fee46a23e6c7cd19c5202e2ed880b0ec21fe43f4847b000646a23e6c7cd194e03646d284cd1bda2dac6ed8a631b9a13f45c4857b0bb601148d487e30fce1fbc404915d08f6324c04c8d511a5a18f407e83150732362437282a70c051f3606c8da5099a37b45b58ddb14c6373427e8b890bb6010c07891a90fc61fb43f788090f120a7c23d8c930982043463b80991aa218ac0bc81831a5a3624156839907ce0c44671837d066635ba033c0670d55133629b87cd0a5605e406c8da5093631dc01f8a631b9a025c5c4853923521fb43c4877d017a0aac6c481a5194e290c0868ddb01da13323e6c0d91b4a126c63b803f14c637345c4857b0bb61b5c8d487e722ba28cc30140d9892603646ed87cd1bf62e242fc8a631b9a1c9c38f85371bda1c1427e88418dbe2f7a06cc5370a721f346fd934b194e108406c47cd90821f3422f8de48f9b163c3e681d70a72072427684d71b7648246868451188a05440ab8059009e2fb43558021022629045f7803719c52fbe5c4807d0ed61e7c671857d20ae0aa41538c77034236225f6c05903e6298c6e68b890bb610742b085930cb60e0c8938ce31aa215f401b822b0c6a4d743cd4b89971231dc24e8df6971337dc5318dcd1712162c24c8ded092a369401f93471bb613f45f693471bb610b43f184f910124b546498d5097db14dc5ec87cd0e3e1cb46f284ef17ba1ad41c48bcb97b628dc17d8ba6976f02bc0e481d10a6e042c0c081ab09fa2a1a5c4cdf7171212646f640d9a30a03625c4cdfb1bee2edc6968bcb1712329a5e5cbcb24be298c6e68dfb012e14dc24a8da50afe10c43f6877d017a06146c482af2696376c27e8b26979700fc24a8da4976f37ec5318dcd1712329c5db803d19c52ede9a58ddb19c613f42c087b2908f0a5c4234a638a7214dc5318ddb176e120401284cc976f298c6ed85670995298e531848918ed2a3e29b8a8f17be146c5f2487d8af621f2531cce3007a121c6fb82a90afa2ecc69680950bba298c3ba877d0ef640f442587a504d217fc1709056976714dc2fac0ab0bea1202531c03d090e37dc154936914c6107c04a85dd007a0aa42be842f0fc61fb481e87a71aae09a25d8c0fd174718f418a4a43807603c420f8a43085d2e5e380852a97130cfc6714b7d8dae14aa26fc4df09ba12ac254916096d7132c29c934b194e18ec6fd84cf01b30cac6a840d781ae03643ab4b1d909a1942579c5390a6e4cda56fc22b26192a4631e865c94c7120c6d2497d89f219623e6c7cd14c625f46d2849314c714dc29c8bcf17a21c9c38f81c903a237b4531851b148e2a145488dcd09fa376c265934b0c7606ac24e8704952337b429c8537179e2f4428d8a8514c6291c0e481d10912121c63b81af1bee0f945198b2492fb25f42428dcc92fb14e44be871f0392)) (q (ReplayFast.packedGroup 6 0x6140068c9d195e328c0bd80f5194602bc0e481d1035614dc5438b6b0f6503d629c853701e905ee29c853709fa03d664f8427230a004e0098c8c81cb14e42cd8599190a482464d401386523202006c18507960034009845f0e3e1cb435687270e3e14dc5ee8be30a322fac24a870480270f2c0c2800d00264d2c22f85390a6e03943cd8de881cb0014393871f0a6e1a146ea84fd092a1c144208de6802700146e980e500261a1c3428d65028a3712072c71f0e5a4cb2009c01308be3712009d34b1b8614e42258db10023135c5ea400d8796061400284772696004420c8575007e00340098dc31ba618b421887e301c620b40f88cd281c714e42cd85991a0648246d84013807e00142ba8419269614e4071801310ce1fb43b984dd26a236cc904930d1a09038e01f829f0fee10c2009d34b016d00361e5818508ee0044002934b0a9200346e18de1012e177c2f08013016f11b461e4013a696039c009803f0aea10c43f6877d01ca1f943ae8c110a5a02dc0bd8cd7048a1b6c9c5867f0d06015c8b040138aea015407184dd271500362a783cb030a11dc008803f000a15d429684310fc61fb43ac88090efa137c60785951876004c260800f001a03cc07a843b0c3603940be80e327160914669417da54e12ba072c03f02fa039405b443b888210ea009c03f0aea10c43f187590a72004c2208db12412340c11c930c80271afc01f857508621f8c40487590fda154420c8505096e004c06b80950a751416282843b88a636c2009c539096e10ec0098db100b24824681453b815e14ea2cac46d08ed14ee30d84a70bf21792282c54f0a921ffa21dc4b708761d5a26fc3cb030a11dc008803f000a15d421887e31012153c27e84c1001a137c675850508da3132282c7ed0ee600fc29d44df8a9e06141e58477002200fc002857508621f8c40484fd0982003426f846d0b2a141236dc575048a16fa282c5370a0916562ba84310fda1dcc3438145185a14ee122807c89bf0f2c23b84fd0a6e137c282c4f917b9137e0028687023305146614011a69613b40028d991b5a366c2b9862d0a0a11b425d80110232332a008c4fd083a0a7c3fd87650ec21e6400884c0897714e42cd859919fa48246ca41199816001433f8683007a18b42b98c35048a046440787a70a7504662ef852d0bc220cc409882709fa025c29b84bb0982003408c80f509c216542a184df179916560be80e50eee02da282cdad2696366c31680050ae6302c276852d0a0a34f407e8ccb03e216542a485d50bb6178c6d48d210db621543ae823f0b7d1b6e39881d90ca21b8c19a8d791ac20e64157830f1ada09fa2cac4fd0c5a15cc20e829f0ff61d9442687610f32194425d84c10b2a165c2cc86db0dba046492845058652332a23bc3cb030a001438f872d0d5a11dc6cc8dad1b3e1a1428284fd2696366a282c53717b9140e282850322c11fe6904847288ef1cb40c2871f0d5a0f2c0028575007e10c43f687730ff211dc34386851ad2200c0a08c3f0472016461f803f00f9200e29c8d072412200a38bc29b19b511de38b8476900314e468392091b691fe600287f90b36166431947f9800a37a401f857508621f8c6e987e50eba1fb43b9872d0e3e1ab423b868d1aea1fe426d8561100210e4401c14108e520063d480050c663704355845700a6313411c8cc48ff337a429c85370f37378427e8bd909de2f3a38bc03f0aea14dc2a5859b0b3218cc2188bdd17c61fa428c8b1c8c6714e468a92091b8111de23b8dd3269614dc6f084fd17b9136e29c8537251d11de01f85750e4e1c7c29b84310fc61fa4426847717ba2f8c28c851b0ca22fac546862b0c5e18b438483dd1482351a23bc575083214e429b8427230a03fc269862b0ace156432886d70dbe1b8c23b81f1065220b46aa8d451a72178c68c84d9855e184a23bc5750832334c6738cbf198e07dc41685e30c260abc65d43cb830a0f2c01f80331b42118c62043cb9be64d2c6eb862d000a12e42b98dc9012e1074057871f0a721cb429b8477094e37bc2ed845f0d5a378c3428bd517ba263425b84d70f360f2c009447788ee12546d044778c664d2c6eb862d097215cc6e48097083a14dc21887e30fda1df441685e308ee34a466f84d905362c9a26cc537050e184415780bd17be0f3c6c24477a696375c20e85390ff211dc5e044b98a72166c2cc84799a1248246db43cb8e2e36da0c2c0af000a2e2426c84db030a3684253803f0aea4d1c6eb80970392074429b84310fc61fbc40484b908f6324c2f18d4d1a522ec41cc8cdf035e361423c83cb150d12e6319858b000a15d49a38dd7083a14e43fc897f178225ec23b880101ee12e46a6882d0c7a164c32e86070add200640493471bae1c7c3968757097e1c5c31a8db71a9a016c02f912725aa3104684846d06a21ad23fcc4b70eae1c5c6db84d700b6378c2368c408e2f14e49048d0908ae0164620463383e2337a29dc29b20ad13fe01f80bd0efa4a4a0c2c0af094e136c04b934709fe13f46cd8575007e10c43f6877d0a7602f40bc81850a3a360437f8a8e8a0317ac30944ff89b6025c9a385011b3615d401f84310fda1df427f80bd0a770a6c66b4501815e129c26d81c903a214dc280853b035e35e40c28a868a7714dc29c8bcf13022f0c2c58097083a1bfc665865d007a158431e8d3d14c6) (ReplayFast.packedGroup 6 0x3082167c71f0392019412783511a560e342b0831108260d4439a81d9059d1e6639a81d9067e0ce419983270f3234546c88d751ab2019412784bb86a234ac2b084ba8f330c9c199833908c633f46bc8d611a7a093c31e87988f6709b48eb47998e620764032835104360c441cc870e8b2f33ac1938d5888831fcc3d2405780ae03920bec5b308e5039629c817c80af015c3fa80550b66039431984b908820cfc00644b9806e15dc6d7829d107e1e9c25b44418a721102072c5b301ca015c3fa82450c06001c3cc84b9001a14e42cb92090f37125c23945978b66096c688854b8c4e2bb225cc1450b2e1e6a072c0e5064e0362072c3330f3618f43d986a90a720ce4072854b241212e22a5c63d236e15dc02b87f500aa34446d7926b0a951ece02b879582161aae0eb81c902a112e607280570fea00dc12285771a0212e41a892470abe0c443cc80a1071e0e646d88d25100a0a248d387ac8b2f0134196831b01ca03640d0854d81fa044a2a5cd0100ae1fd401b82450aee12dc6138287052a1e64676809f07320a0c18a855f00421aaa29dc3510719039629c880280af115c2318d95199e15dc2d9823f00ae00342708dbc80af115c66784631b2a01140728d7d0aee340402b856108621fb419983270f4e1e6c06c880506a20c441cc8d2481cb115c2d98d0101ca333c29d83390c0514ee190832d01b21e543cd44bb86220b3e1cc82ce830b068494f40e588ae333c319833f1a02015c2b085b30c060ca419a80d90f360d44571405780ce333c07280d9030a1e6c0338d010b66015c19680070c0635f48bd879881cb019c072879b0636333a072c067199e0c9c2d980e38282180a02ac5b30b26166c2cc80550fea019c07186030976036407281410f3512ee2c9859b0b3201543fa806701c606144bd879a830b019c40740e38b36166402a87f50b2634040c28057864e0ccc06c88070f35015602b859b0b32015406c85450b6606141938007001a1e6407184970976138614e931e81cb0c6c0c2405580aa13b403a81d7039203940ab44c180420c4a072c05509da01d40eb81c901ca042c0a844b98e6207646808d7d06a20c4c188802107321c3c11140e58b32166c2a285b3000e180c0068799030a03f4071803701ca18cc89383511a0212e43d29057054e1eca25cc5930ee21fda072c5b3030a00dc071859b0b32001c3cc80550a8a152c2a6868501ca219c25d829d20ae1e8c4268595097103962a2854b0fda1fa43f287a7109a1d7429d905680ab16642cd85b31002215441885990b360154423863281b314e43ff40558b32166c4008855028a039442084bb0072204c2cb85450a9614b49a387fb01e210c43f187ed10121e243b984bf098204340af805500af09140c24055810201f40ef805700aa036427048558b32166c0eb85390e5a16cc3cd88550c6626043018185063625ec9048365130b449c678498180ea042c8f648418b32166c22688410f3625ec199818492f716642cd85b3000e180c3cc818506360cb46a0917b1af9215619a81849083210422685990b36211c31986a90b1e196c31e8d41064e0612423c33f030921062d98831828a180a409c539181a4824602480f9a02201e12780651a55200e6be920919f112e625084b88fff35049048cf08ff714e468292091b651fde355805300f91fd629c8c392412308a3d9c539241245e467c479b8a72358c9048cf48f3314e48e64761849e47a2371c22d048a308a0c2c53903091b7604f82808db7162c9c146bfa69605146b3831b065a351c8bd8d80801b001c006849d0cfd128e251831b065a34e2251cd5d064234d2006c00709460032341c7730fe919fe89c8c688c07001c6288603093a32aa30dc3510621028629b80a10901180e640800718a200142f28497193117962bb804508621fb43d3823f2701154618983ac89bf374427e8ddc801b44e424a8c68800f001c243800d1902137c0068007000a2ecc65d848519be15442418cca8aa3177414b80950ae2106401f855119d64d2c66b842f08661f8c3f687e7071e20243be915d176202f43018cbf0a3a324a2f0c51d0bbf147c5ec45958dbe19422a8c419108e457c21744df801a339a26ec0250225038e29c859b0b321102006c007090e001c5d9800500121e848ae87a50fd60a6c01e8577090610c46d48d210bba45aa003c005001a001c2bb803d093200243d287eb01c6124c2188da8896b05e405e40e3800a15dc01e829b00121e7c3ae823f0c4e12d407185bc896b176c04b84de81eb14dc9784009807a15dc14d915a800f003407a84dd0932001401f934b0aa2001c2498d9a800f124c2b8803f0012000c00385391b3212ec2ed8627054645ac42187ef105a11ec25a8bd28aa3124c6d444dd801a137424c8ce6893f127c66544dd81ea003400284dd0c4e17e40578ceb054610ec15d8b2a89bb003407a82a319a600142b8934b09ba124c2ed841d000a15c42188d9b097618b4313916b1086262441644dd8bb6025c29b87ed0fce1df426e453b8ca217ec2e1450594861f9226fc5370f4a1e843bd84dda2ba02f4301817916f912de2bb917288ef15dc82b44419b7a4824688443b834a14dc5cb43cb8bd60a0a0c2c59b0b3205f665b9209199d05ee31e8d0a81eb003464e8493193200fc002857508621f9c8ae84991956176c8ee400d800a)))) (q (q (q (ReplayFast.packedGroup 6 0x120c6e241898312017400885b30972042c003849318e512e600884930b66180c05b8011031210a4355879919bd062602b805d002216cc25c84d70a2e14e40e481d1097a2a140d5810b000e062427e848318d912f626b85390312146c5e844b980ba00449a380b70b6631bc00384630f29062629c853709ae2f3a02ec497002302dc02b841b00aa16cc25c857500ba001c301800d269600440c48c7119b6379c6ea8d4903e2011431a91c30baa176c0508dc4831300442d9805d0c064d2c00384b90aea015c0c48c5f18de315431a80f709ae01146304189802216cc02e8603269602dc02b800d097215d420d843900aa11cc2448189097a07c402284310fc61fb43f287a70eba050426986bf0486359c6b28d351ae2176c9a644d38e3e07241129057082a0a1c67984a2897b106c65f8cd719ce334c0fb84d70c6a03dc2ed8552887b202425f42cf89ae4ca20c4c72703a20ea41d6817d8342027c156929e802316cc02e8603016e003400384b90952449c5d8835102fa00442ba805518aa318c02282430d1a4a42008c057016e12e42d9805d000e00343018bb10952449c1a8934b02fa15d402a8539091200446618d671ae2359402284d70bb610c43f187e90eb21fbc40b8443238e13c4005868b08f613f42848d6b0312068c542401180ae16cc05b84b900ba180c006934b0952449c1a88bb102fa1cb438f86b50a721a34167801119ad0b3e346857500aa0114121929082fb15d466d8de71ad2011412184310fda1e9c82b832d052a360c1cc8d2680bb017405b817d030735241938cda82fb12a40be8065097202dc02b8575008610c43f2875d0fc640f429b863d19b607c419983391ad2360c12782cf06a234ac33e821b06260c442af9335057a00941cc848103fe349c4148dc481af0df40a9405d82fa02dc08581d70392054c0479347095212e402180570aea10c43f6878909a605f43f2875d0fd2205c3f188090eb2106c02a85390a5a1afc0c184d701e2471c21e844309e212f425f8a8512f2035c33e805d0c6a146c1678c070a0d1afe02a8539239e18c657384ef15d5134e0bc810d01da03c407784d30c62351a269c5390a6e18ec269417d816e015c21c817c8c6318f468b44b9816e015c21c85b308e612e43cc8cca897302dc6cf80570b66180c665934b1b36135c02b84390b6611cc6cf871f0a721cb42d981410d6a35843468243011e2bd205bc5b3016e117c25c8da9001a117c05b84b91b52162c66583391af21bfc19983271ac234f4354853b8c7a195a25cc0b708be332c02a846d097230d2255cf951511124622f8cca816f124425580b70b6614ec0038c55065a319229dc3330a430cbc6634491895602dc248853b08da148229dc03900ae15d49c345218b66306460f8333000d12462558243092202dc2ba85b318aa001c01d80f108621fb43c4810d0a6e05e45cb8630895712ac290853b0b66051430180430aea10c43f68789092203c405b86a9236a16cc0a28603021a08fc318cc550302337a29dc5b30a42051430186a909560894254871f0392104c29d84e08a43330c11f84ab816e15d425580450a42318c21887ed0f4e0022290c4ab008a02dc2ba84a90b661aa40a2860308621fb43d383270a42002462f82cf1831148625580450aea015c21887ed0f4e01543f2875d0b7a415c02d82f3271512ae05b8c551986015c2ba85b3000e00ec21887ed0ee605349a88c1e892302dc2ba93470b6631bc003803b08621fb43d3800919ad060e11f8cd6816f060c2488043268e02dc2ba84310fca1d7402a8daf093a3772248c5b30c064d2c35f8cd6830716cc25581830c0600340a28ce71ae20c6c1968d5522f636320c1c4ab0306127411f8ce68307010c02b857508621f943ae87e9103612a402a85bf0cfa1484248858b0c62138431e86570dae1bf40c183330672362c6ae82cf1861148602b80550aea010c21887e50eba16fc33e84a919ce0ccc1938d8b1ae235541678c488307334c66f818309fa1482318c58b236e1bfc15985670c2512ae2d984ab028a180c021857508621fb43c480f1015e18c41d7810d008615d421887e50eba189c27680550a6e16e45f08bdb0e8a487a318c5b3028a180c021857508621f943ae86a90e3e072420984e10aea12a402a8351071a08948a9418399be060c66344e189c232fc19c8d3889c30c9c1918cc6895712ac124823f198512ae02b8575095610ac3f6877308da307c01c9350895715d427044a98b6612a468384ab0c0632dc3188d15066a051467a463183ae1cb40a28cf506ca0c6c4c244ab8952341c02b863119fa15d425584310fda1dcc65b833319ea053461186e326a118c6254845f1a0d141e08691c70d16057c0f18767103e1502255c045196d12a63f98d0300ae14e429b84a918b2126c68484ab1a0a135c27e8bce895714e429b85b3084e46149a5934719e212ac30144a98fee33f42ba80570b661fcc6818c0500aa14e42968537000e00ec21887e30eb220242548d05084e46149a38cf109570cac68a44a981e2135c5e88bcf1782110c25f85090a0e12ac254805d0c6228d45e981e70e9245823fbc7f7092e31623fbc4ed03ae07242d9800702161fd623181508fe712143f945538aa612fa3f9c5b3091231640038d09176633b42418cfd0aea010c21884890fda31643be8181051a) (ReplayFast.packedGroup 6 0x3d9e7b486271ecd41f6109807299271c7439585d120f9244e4898c92a2b7109c21184e2a2a707f421386470add244e38e923d13d120761bd92a504222072488c911122615ba3f9c7f31a41454638e872b024613dc356863b09cd02ee1b880baa27f0cf47fa513986563e9a873d0b3047e3eea810cf17044e3c32651cca3047e089c8104c9d8c76196a59bcc9d166d27a64f48b2aa0fb0e2c27c86b4a0e305ac0d54fa3811e097a7cdc0e103b53dc632787451ee13e660f189c89f2b148c2894f8f8c9e2bc27b8c53d1eb7208c410885f10ae1a4c38991d29e4b028c1404f078d7a0e4a762d28b26253af611f82271c993ab61258231047a3e22617cec5185d39f61b4825e825b04b41b34a6d847a3c320c7c3cf031d1bb6327873b0a3e10bc1e786ec94cb29b45324e619d520ca474f4e27a3f615026fdc37f0d5d37de7cd828d1d7d29b653682eb139933ce64e82ed19e537963a28b008fe7092c11e87f28f331e643f9c7f31bca3ffa690cd731a4137b658082eb14a13796195833f1f55304e71d83291cc1213e3a1884e8ed7072c1b3475b8ed61d6a58fc2ef14752a9e3a6921b0fc12a763a4854293ff1d2429e47f38f323c32302c7f30c0927de4ff89ef13ee304c58f42d7954e0b5c54e8b1f05ba2c3a636cc6d1b7d378e01b91749bbf040c0ed4ddb878a32226e9c5490bfd3746096836498b7316c3ce4cfb99f61e826cec59d1b3933d60818cf49b9f07841e4885a954f0b5c54e8aa698af00f49b48c5720ad373671383271cc5372e83e83271ee1370e0af92a3258d35ce6b98e29064e39926d9cdb31c4936ee8a8847a9b73010482b4db59e6e11bc70a4db3864e39826d8c4f10cb1309e714846f1ee5295e1be83108f570e2432c418f8a3e10bc8ca818e817f1eac17680be8f5726fc1798a5685ab0b543d58aa713ee0b7c5874c2190d23084613478d8e7e1e326d7c71d247936961b78a0e9b173e741958f009b1309241178f8899e727941798b0093ff33cc17882f305b627fa6c2c06d044135be1258231201534b6123822f1c55349609a81da985f34946964c119dfa3e3c1958f9a8c0b3f8c783832b1f45065e04e81968a0f141c1ea860485ab0b5417982db05da2752434cc2f10d20bc46084d6d8a461c1216bc2d705e20b6c1768ab099e305d41d642d799e22b8416b8ab69ad701c410f4d699c5608cc71d4d67a33602026b1ce3704623e126abcf0d0c4e3c3a6a8c2f305e2289a6a2c2f305da2772697cff10c4e3fca696cf99051a3af2695c7bd0f85349e57682eb14753496151828f1d5934866b98e3e9a1b101459d86949a13193c6e785429a07193c5f442d59a06278c16a8a069a070b641758ab699eb0e6c18a4cf3a49a28b416b8a0699e30ba416a8b4c985f30bc43489e299db0c0440d498590022612671c73b0c9e1a4a651cff104663e12613cb1f184e2a9a590cca3162a0dac5904cc586563eb254bcf8d1df60cac7bb49e9953e274e17c89f0832f065c06747ab93a60b8417c89e8841b1eac10649d393a60b9c54b4c7783d231da655c7e319531d642214ca7806a38ca651c36f06ea2c4264ed2b713f12a7654e82e505ee2a5a54eca9d05c22c2a599c7451665324e4f882fb163532268fb918b0fc131de3a692690fc131b68ed807a98c3016c9c54c51965e193c5964c45804a033a4f7cc4505ce0b944f74c4596160bec4f444cd899a150a61dc211148d27063bd8d3e817f0be44e040bb8cca1a52001c0bf000602ea617c2ef05d62b82613c2f513ed308661089ef05ee274a610c2f905f62a7260ace0b0a85213e314869510be213a609c2e3161d304617989da981f0b143114c0d82020c4a605cdb90861302633e8658980f166c2de4c058bb621f2260c351098234aa5f9c0590fc61fb43f287a90ee61d746624bf1a6324a725f7d1c924e12fb629992d292f719c44bd45958af216525eac5711b5d2f3611f933c979314649774bc38b064c7a5e0c1e325fd1e361de878c8aa7078c2a941898a3606225dbc03d184d2e5e2ba9218971315ec89f4b7d8a364bd25b5c0df2601200e1ec925c825304a440144b7806e12da107c239041d291e0908dca948701146544a358ce24c5a519c3c1260d284e29292e4885f078c9314419883210ba414c1f510511f863a687e092b70ac496f44a989523432460ca131182256c1da88d691830edc1e488c09427251c4b583c1118926464c882d705ba236a4c8c8e905aa241a4c6c3e907de05a41d649898aea214a4c2d2f70476092471d49818afe10c24bdc56d0ad644d4017844709d1219e07c811290ab19e495d48478b3e168439b48418a3e47fa418c1ed2605206e332834e9027027c04d870e901f0ccc19b8e3e900f1b2c0b584c30a4a14422f6c5ed090104ae399872b0a7204ac274806b80d6076a401c21706c9200603a824725ed1ffe3ff8f2706423c2a3ffc33906463e9a3fbc59b04191fce3f98329064e3d6a3f9cf25067e41c23ccc79920fe0cfc794479986520c9c7b94795a1ce0ca483246bf844e02d22ead1e7223208822a9c51b0a7d02de27780b68a1338dc72f83211cf90d1618083448a0f027c14144f18ea6377a269c1ed082106260af8188897b078c0c544b983ce4c120c4c1e3031902de3a292ec80bb0cfc1958cbe802302dc008934700ba06246388dd5092616cc0038de3176e)) (q (ReplayFast.packedGroup 6 0x4de29c0c12326ff07ac0a844d386fe134a9bec1750da60ea29bdc389081d4de60b7802ea47f05d491f53718a461432367c6cb0d9e15ba9b4c5a10ce215ba3f8c8170fe14d9e07f802e945f108421a8a2ea6cb1d442074c0f89ee278a0fac1f5181d2a9e0f48aa6a6c70ff433787369d8f07fc2fd8fc09bef37dc14d82891d8d446688c8222a6b74d6c19f83291e454d7633a84e8a6b73c141958fa0a6b349bc18846439326193c4c7463f8c8618fc39b53538ce21cdc32184eaa69f1a9c944534d8b4a088299ec6390c6e1cda99ac6a7236919a633586690add4cb61c1922ea64f19bc61d434f86060d3a8acc749234d361e3a7870495c33a741958eae956f456482749e38cda13a2040c4c90a2901fe040800100fd0b961728ab713c60b8c5704bbd9ab62ef22d5c5ab0e6d2ac67c78aee93b7361c25349d5a37606aa172c9db05f60b944ea49db95620b9c4ed53178222043c1ff920703b6059c92953078b6e1e6283ed319005e481c03282d0a017089c11d900a8107020c83e5303884a108425353018702448a97fc3bd078e2e1a947c613094d3546090814e8523162c14886128f8735443e182fb05de2caa6a8ca2714760bc44f847c3963635445d541b78aaa157c30941b5836e06d43e147db8fb61f5c3e287cb251e0d3a97bc12106cd00460088004a5eb08f45db4c6d80b6189c2b8824b18d94bce2ed829d19dd4b8e21192e2a5e30edc54a52ef806a10c22d4c5ef0b514b962c192e4a56f17e495b52d7807226025dbc57d176d374633c8dd09ad716bc6b54a35824e28d2509c6cf14254a961ee92d68a0714c428151c5a54a4712926d2a524994b8e2d3856e8a7f1d1429f52dfa2be10aa807d00f045a3f0a8d6cba914fe146c5d351a180ca4b8a812c0a90a1605da75ed0df202e08b47e84eada21a3fec1169024909f19942db884e95a7057c0ae8ad2981f178c8d688288b5316a46074e7180be46826b4cead1d7a35a2726c57f1ffd38ee02c805b1efd35be2bb910e846b08d46b78e3b1c5608dc7174d6f9ade090c1148e4c9adf4b7c73842359ade093411a82411f114b962bd85751ff943de2bb857d0b0643da971c5a9043d4b7e1168e42a5a718b43178e5ca59f4b3c7408e31045a3912967d2cf1f9a08e47bd52cf8456091480a52c9a266055a6b3c8530072359a963c2a9244d4aee0208e18a56f15ec8cf52b39ca20a5471752a7985e244a25ec15f0a3612f262bc29318ad4a96211842108e54a8e13683db056d4a8605782b4a28b10bc8a29256a53b162c29d52959cea039c76e4d098e8a3422949c08f2495305632780b78e8a13bc60a80b6a4cf072c0e980ad22651f4e3e982b88f871f0c40d4bb58e3a48f46ad8bb48fa71ccc39885ef050a499c05181da8f930fcc332836f060221dc3e487d32523206c947c1b9072949a615c839905752d4693482fb16a14a2e047825696772cec671528183f60ad28f8d1111959361e9b082b8977f0f94392871d0a522efa3e1cd870f8528be8f8856e941f28bc5074a8387760ef4541527f8f1220fa3c8c3cf0f2146c6327873b03ca0dd49918b3b25d9356e6ad91b1175549a65a882e316c946c61718b569b4b07a42a14b49969228c25dac71d247a2ef25adc3e116b528be51782fb17692efe308870a96b718448d844cd8e8a198c27784cc96730b944e14a2f96722db250cca191b4a28ba50cc37514311b6641786d90d1d29be1738a6e96a32efc1738b50941f283c5ad8a1696730b9c59c51178c9e28fa5ddc8ab05ca22625dac2e3167d2d6e17289fa9693282c1728a5294532d245148a0296972d2c88b4b4996920b9c1718bb496972eec17d8b4a96932d2417d8b5aa22f49a45254bbd9402289c1728a3a945328a41728a4497772eec1718b5c969f4b8c5a78bbd05c62d8a5a7d117169d49c69a9807c96970b9c5a55269940a0b945154f6986023da2762c51f1d89377e39987310202377a7b6cf6d1fee0c9c83c474b8e961012933c0a724b933166628f0ea48f18f41894b8ba48e2e2c1dd8a80a4c70ca47954d0d8e8e343292fc59917a945fe01b917e98c315ec630525d8bde0a12928cbbf15020f045c547bd8f7a1f6253ec3b1078a0f1c53e524f8afa378a926d1c50b4e11ca0c3c1e1078a473493f8186a48f0f141d88a7aa43f027404d81da963f2c7c6938912a437005400b80e08737040c1cd830ea433132428851ff814e076a8fdc4f525712c7e48991fb05e22c7a8fdc9130e3a48f46a8871d247a2eaa0c7c1e3031d47de27a918e90ff13bc08d887ea3db07341d647918d7614740af8790a2e7193c3a2917290ff146c0af887e96df2dbc95f51dd803e037c92451db83c6057454e9145072144ae979912aa3af475c45582ef12c9475e17882f3113137b66f6896705de22b26f6c2f105e6226a475c8eb12ce0ba447b48eb85da0bc44754d4591160bcc47b4a6583f607e40fe92c8817f02fc5324cf399e637b2693cd451a4d473e07e9344a39b07841e28404a38713d48df51b3898619228d3c1e70a85392611e8e489a570d1469593149bb70dd46ed46238ac2159c311479183161e448e95195a5aa0d8a8c5c657208d2c2e58483b1161546160e08412a2eb1cec0f19174a2f707e40fe8360a2eb0f3c28f864f22e73d6c29f516b90d61ba28b0c59f0ba53da651983c102ba4a82489c9131655) (ReplayFast.packedGroup 6 0x1c643244d9d8e9e1ad2644c51b1911365e9288d9714f60f245d04d97876a4bc26c9c26f057129ce4e682e314e535de29191429abf09c415b4c73824e31ca6a6c23f211534ee35a874f0cb934a6395871d0d69348e87b92e51fb215c47eb4bfd8ca619542b74b9d87be47425c0cbfd17022ffc2de8b9c9a3f07ac98b815299bf28ec57682f51755336617c82fb15b92e361e78b8c99ab2ae417389e4999b1d446914cc9a4d60022659c3e124c1302636b8c089917322c119823f1f15322e7fe8227204d0a86150916698e719b42734c6d8712308213fc5eb04fd319e15792dc98b73c341918faa98af315c7be82331fad315e11f82272031313e627823f044e407a627cfe704663e02585c567161528b61198eba90c3074c16844c790c228b42634b4d92ca0be444c4a2d85be0b7451644c7940e0bd45a644458846111409384e7098e15ba620cc331ef208cc7df4c33847e402a5b6c2bb013e0ada13fc3cb04fe028c1684b459d7606047864095807e025405c87750efa40f43f682690a8e10c259fc24904763fc258bc1230cda13dc27346798b4a04846c2412d8cf204b2588c41b1fb52c3e0f78d50961709c443c4b09877a0c0495f92fd25590836019820c960f08848ec80690e1d29de2c7865c94630ca419d833f1e4127be4f783270672418a4f7cf4906423cb24f6c21105a127ae27c81ba938319bc996487f870a4c3a42ec15d0782063242dc51d1b85206e3a9937a8f9f47c48aa47c98aae159c32e47c58f8a279c17d8ae48f8b0bdc17c8a308f8329f45418a768f7718ec32e4783834a4d023bbc3e108250e4e29c9272869702bc5e041b98602208c40f87c50f960e541c981b904c20d2c10382cc872305741c8476380924d9a0eac0b5046230720e3c1c703aa05423afc74510fd18961f093648b9b06dc8cc45c78aaa158432e45bd877a0582269c75309a509f613e80a323fd15962e385cd0add12d61558eb088374d6c83783271ead0d362c1857721350a8e2ba8e4c84cf157c2ab85d2843b158c2ad85d2841715942ae85d2840b49ec0d441bb811e05520dac0b5096a106c619823100b20a8c10e8d3b036a369c0dd8d1f0bba0d341028287199215f401b90570f3a40f43d482670602082a25ac2a3043a34ec0dd834d036a369c1fd83fd07fe368c3138b4506022cfa20dc5bd03760d341fd83ff096a095420d8aae896b3324151821d1a760c6c6af441b83760a8c10e8d3b069a0ff41ff830115590a8e0dd8205036a4a6a0ddccc90376319c15180e7186616f425a83ff07f64d846cb81b51b4e176c1028287016a2edc23c879d0c4e1ea46d18d9d08350a8e15185bd816a089c66444b5816a0ff41fc84b505ba0b841048b6c896b0ffc1fd93611b2e06d46d381bb18ce176c102828705460b9c23c8cc8817b00ec0bf80bc88f315f42338bb6854706ec63383ff07f64d846cb8205050e06d46d38cc9176e00f4145c9c10f4906ee6648c8b037635da102c3fb036a369c1028cf718ce11e414582e307fe09fc2b383fd04fa009418b8d3b054627b418089ea85170fe40da8da7040a33dc63382a307fa2c441fd8b1707fe09fc2b3827d004a0c5c145447987fe06d46d3820519ee319c15183fd160e0fec13f856704fa009418b8d3b06022c22102c1b51b4e347c1a6828f04090a2e1808d3a840b0ffc58641b587f60ffc1fc81b5040a32cc68f834d05162c2a102ccc9036a0fec1ff82051a3e17ac1428025199a0fec1fe830e840b33241d78261056a06ee0578cd4836b02d46bb84791a3e0d340da8c3300b208c410282870566319c66c81bb199106d66bb8479069a347c1ff83f9096a06d4664828913de2c3a0dac479016a0a1c1598c6719924e4401e81b4896b35dc6d18205050e0acc6338cc9007a00243d2877b0c22319c9c883fb07f212d41f542059aee33246278dab040a0fec1fe92bd26dd11e61578cb2836b06d402f841b88ba364a0dacd1f016a0d3411381b4869b02d415f8d1e832b01244338195229d0d0e0f98e70837b06f466f420d81ce31b20dec1bd041a125c6d0420d841a31042c18343047a4c7a106c583008a0d0c237820d263906f60de820d08f211bc62041bd8b7a36840de84831b9106f623c8c410b7a36840de8577083506f6639809708f231042de8da1007a0d0c0f890570c4a06f41a6441b88d200120dec7a508a236dc20d8625037a1d8c02f84690021189623480068b7b31cc01e83430b064c7223ccc73007a0d0c11e80e70b7a372404b80b908f21dda2decbb31a52315c2c1857d1b42122c6f744798a72016402d8478868716f424e83428b7b0a6c639434d867e37ca1a1c29d1bdd06f607880ef0379083611f8004837b35345798dd6837702540dac1b50a8e15141068268836b415c0da879d0a9240f413441b598b6415a0b0c36f0602199435e873b0c9e1f043dd885d10d60d141a186910dce01042b881b50f9e28cc1ca8393037605842ee82950f921894086875f0f0506d632786bd0e760c041b787c110d61b9c374866510ba1a442b887bb068a338c27683430082042c3ed81b510b61f141a6881b045a166c08a81bd022e1f2431285bd15f62ea41c291648b7b147c086927f0b7906d61b7830103691f063e087cb25214ad628f81e3256938067018e0d065238029c3c63b237d4e0e0278112a6f30124089417382e6))) (q (q (ReplayFast.packedGroup 6 0x7bc7ec40b392be062445280b324b622840ad80d312ee2524278828f0b7a25d20adc0b324b6228428b815b051f15ac0168315126e06360f7837d0242369c1b1415b851e496c212842707ea06340ad815f02ba253c4ae89490a2a13c435c8959079e1cec33291d310d620bc30b8956851f14bc29a8970831b496c0ef828f105621942788767022a046c3e3818d09e20f040b0842f13591f1e211842712ba25644a6836f0cca338c27684e48ecf0fd40df87c70fa2252c46189bd06de33b2147c3f524b6077c3cb811b051e063225cc72b05990a3e2788d0d129a16f44cd418d9a1a2672059c8a103be15ac2ad85690ac6108c21380b31212247429a80d3031a207448083f5122210bc40f828f0ece045408d923d121a1c6c275428f884a109c0af815d121e48fc482418d914243dc059c8a10a2e0bcc0598425084e26e41e8818d134648fc4ab89a90d7a31041479144831b077c0af818d2326208425c89a8914b05e44af81890052007445280cf11e6254c58b837d0ea215ac0168023005215a42b183130442232c9248283038a30bc381841292a722843a8923d21ed23ce3a8916e914b32cc4af488787c2184415d484187ae49820c4c18911410dfe4438509114906264af837f03111e2e3c589ad0e9226d23c5c7430e8a26a239ec55b0ad2184c48588ed131624dc4c9836d1d8d1c2614182cc86ff1c241ef887f019a20c438e81ed07be10340118563223e0b441be82208313257c014801d0e7a02bc067925b10820624479878b12a615ac011855b0ac61d443088b5b0c4a0f8420987250e1a0714168822106fe196a4a9c8fd05f226e23c5d0710f1523ce89082ad22a91e2e0ef878b10ba239c17c89568f17464c410842f11e60be44d44189a4b602bc4a9878b031232cc4ae4189885e20848c98189075e21fa0c4cbc103122dba3c5c81d02ba1e341dd89a50a360624910878b0f964afc49f49a5884a109c65989a5247a1c642864953903a077c92d80af12a624ec65989b120c621743c587cb11870c0451948418052007439e80cf1a8a496c40e88bf1186210465985bd11b122e617c88b8908313c446a473d8e7a21046a2c8b905f22342420cd45260617e439e90db11fa459492d88e711ee0f0435e884111e545962ad85690c25436e6a293030ab615a4309925b21b545562128427255e14340e687250e1d436e17c90daa243109421392af0a1a070438c84129f533fec7d4831f1f79351639e93030c22351487bc8dd1b6f0be448b4d4585d635125b7c94f02b64aba39ec421084a129c39e855b0ad22dba39ec73d24b636dc870c8d121b7255c4dc878d135136de30893028e7b207421084250e7a129c6db861111b225140ef84f1070a26f41b789b1011e343412f899d0b6613326dbc55b0ad24c0c5b7c613162f1d4491e48cb8ea20f5c8c291e08e7b156c2b48421084a1b5c9478421084a109c25385f920c61cf4957850d0382073438c872508260abc387473da4b61cf440e88cb03be36dc4cf895312760f045b78b169b6f15044108857162e253c1e78bc89197233446188cb03ce36da831d25b20c541c6838851d0a3e267a838c8cd0a32232a831c81d20c6233446188bf0a3216f446588d5255e070497c50638a3a147c4cf895312764abc2de81c125f226b280fc8c70a3e261a7d3cef701ce3a5a6f6c12309c934362118427024613d42724b1787824c4a43ac425084e1b1c9b8450982d64aba177c8c7130e0ba643a82e902d6260c0b4894b1142079c177895f235e264c1de850885df0ba44508875260605ac4c1816912962c5c177861113252c5e0f483b70a110bbe177890a90eb2284066870993160bcc48546eb81a625b2364d121242114262108425094e17e45e444d3926e32b44bf42e9a5060ba44c984d3079a033448544d3930e15ac2ad82e90cba264c95789830a32436c32184d321b20334485829d1f95134e39f85190d7617e43758fcb10ea0cd43ef87e11036257a174c56b0ab60ba432d870d09a61b24973901f0e120ac43a88ded1215134e2ad856b05d2196c4c7802d0846109c4a5831503d606b48238145028204c4272898712fe198c277850909a624dc180907720b6256e19d8fa689a70da41be838112be23b41d881e91a1a09147e442e9a55e260c2b5802d05d224dc18992a512961b04180842710362c5c4af897f06d60ec44c386670fb61f82174c74f0ad600b433784d312be480c18a86c925ce1c2c80f82b112b6242c61d82e911d9407e0f591d48aa72e8c88881032285062e0ae81e30e8a13bc2a98823103e208442f87cb232646040c5831d06564bb280cc383250d402e0f592e89fb30df420a4fab83d641c27cdcfdb213e0ccc7ab4f819e8e3f3c19f90e09efb3cb419d89ee9e5b3cb478883251dfd3cb6191833d1f5d3c9e7e682331ef5134631f84d09e430f649094def9bde2bea786cfff044e40a2760cc33029a328a738c37d1c4539368a781aa9be7297453485bd14b536260f1851b1c4d310628f81e3245530ce6198d89188128b66f98227145937ce760823f1d552c469ad8b109b87370c47a4def93c217a61738ab48bcf179c2f487369baf487c7cd4dc98e3a0b326e1c8e905f622226dbc3bd179136ae7b58f0b06523c9a679c60f0c1615ba59bccf3166d369e38d84149b470bdc5134da1a39215bc2f5870e8c93) (ReplayFast.packedGroup 6 0x207c332882f0c2e18641a189208d9326d4364892d05ce22c2364c9b501660bec458418b8776146c0c546959dfa3c641948f1c8d1f0f5404c4629878e0dd43f045338a6614c44ca45e38846109c49a8cad12dd16d63a887768ad30884168456383d606a40e581528a8f20542164417871627aa174c98b05d2151c20b455b85760ae41e982848a8f0ba41a188a885d30ba427788a105f60b9c059818909e224b2174c4ed05d225fa23dc2fb05ce11ea25ec78f097911ee05989268843057c6c444038d761d0437442e98846109c6f6428f83a21cda141c0450b06325c53142698cde0d8205ec0b3124902660b483a480530cec19c8f6a804713c40c4401d803a0264011802907ca242a014c56b0ab6197405d8423084e02f409a84e51216264c4c3897f07be0f6445081891296079c8d89321131e0e0c49b4023803a0ebc04c856b0ab6008c32e88c7132602f41b488a103be261c80f917318ee263c1c481888047007404c8875075e008c05e89831216231c1b483e1031232244c34023803a02ec2b5802d0ab600a421084250dfe1c0432d84a7259a0f6c18a92030176008c2b1808f08de088465188ec817b15ac0168421084a02f419a831b20ee440c877831519720e3c1cc87e3051e410a05ec56b005a10842128269212e0c5465c838f07321f8c81e80bc84d3455c82740bda14e1eb481a401d8132108400e90c119721f9c8ae80bd084a433421090c10ad6156c32e86d71712242c30890d2817b02ec86a8335067e421c0a08f40803b02f404c833906760cb42b5802d0ab600743ff8f351ed6196c1c18312803b00b400e8112817b026405d842504d202f41968339214e05047ae42698176109c1968339215605047b140bd813202f4196833b067202ec2b5855b0a5219747b58141216d02f628480bd09fa0ba44cf40bd81760cb419c90b102823d9204cc0290ad210942138fe51fd602647cb82691f9202f41408283016648fc1e383c5121e247445e84fd0a523fba05ec26908f63f242138feb084a3f942108fd30b6a3adc2a380bd1f76100c98781888a8f1dd43be87ef0fda10c42a3829f0d2a3fba05ec4251fca025c05d80bd02823c2a2dac0991f2e09a423d8fc9084a3f942108fd30ad6156c1588ff30af6176c218887d0fce1b5c370915d1fea17fc32b8d2f0d4e18a47dd447b9f9210847e980bb00863c2c0a0813b1f7610342da426981323e5c2108fd3005209a401f80431d6e3c2c156818484d302647cb84251fca10847e980bb08de09a4157868e84d33fcc6978df4813310947f280990bc611ec3d88269057a02ec15f8f85011e481223dc4251fca178c04c84271fd610847e987eb0eca11ec27e8fef08561a562bd84991fe51a3e447891705f60b9c05988fe88cf00dc2be846720ad18a61d784030312103e3a9840e8b6b100c0c4428fa07a1eb205dc0bb044a0a3c059920506ff358c1138e48851f02ec14782f711590a3e05d82f505f20b7c059892a83ff160c82b41b9a2e210c205dc423084211cc1bf85d10b66109c3c581b9135222b44da91a703ce208c42f81ff017624fc656899906ea13320ffc8ad0166062449582d9122e0a3c43f41b986fe108c21084730ba21e2c2d981ff223a06e420bc8a905ce24a20dcc1b905ce4564179892d104623fc42f84170cc2198c8ad8926882f1a5434783690c4a193c49741b98a5e227445888910c2e0fdc16d888f082e16d44ff81b9196622d22dac823103e209442f88510c521a5436c83690c4a22d220bc6610cc6456c45141ff81660bec17888b11152223c0f48a9d1046217c05d81ff11290dfe44588f705ce237c1a1c2fb01650c0e39187190d610a3e1ef83e107a6438210ec7230e0d07fe2b5802d0702084494b8e2304da0c520dcc5170a3e14641bf4189913602cc48f82e712cd056e1be818d07321032059c95f031202cc0ad828f1142145c212842703fe087492d83df173a46bc41883690e321c743a98d33037221fc47e41b9837216f443f88e6837326d44d68959173646741de81b8843b07fc0f6856b068e00b4189821d11ba46bc97c891d123216f448283d50d91087645082f3131507fe01183470ac60894110855b0ad600b418988a1060607fc6db83df173a20c43a9821d1ad205048d78657060b28c44f74303868e156c2b5802d06260c0c0d181a70a52197479690470712190c7e8430386060f7c24c82ba860715ac294855b0cba008c1a38563044a088401683130ad2105c2108423084a184c39e821d0c86348c8008fe91fc63ebc7ff8fdb1d7e3e344c585db060a0c0c2da803f012e0d0a39ec52907121cf2147c8a111a20a3c45c476782821e62147c3850ad60d1c01683130a2e00a42b4801d051e236446593650c4a1c0c14188bd019e30ba147c8cd084e07bc20a92f9081a1c6c46a83af06de3dc427684ef237e23220adc0b312be062445085170ab600a42b4815b051e1d9c40e81a707aa0f7c14187c70c2630ba40ec81d0f8e0df42b5855b128a0f3440d83850cae250c471864f03fe3f4240ec1ed24b6104c3a98865103a0df449f486586fa24ea40ed19d1042215c1be89451262250c35e83bd23a51f1e1be89008ecf156c2b48b9d0c2615ac01680290ad247440d383d505060c54617818d12010a3e2b5802d117e0a3c92d831503190a3e46882f31179056e3a891af117e)) (q (ReplayFast.packedGroup 6 0x2640c491d6813306240fe81fb01320d2c48d817505ba0f241d28169117505d60ba83a7071615b42ae8657057e0e5a1d3c4b102e90d2e04c8175069608241db434b8ada15741a5842711ae0f1415f83970716195a1cbc28d03f207ec1cb434ba50203341d342bf86960a340fc81fb057d0e9e1b483c707660d2c0fd82b7051a07e41d382bf86523e4c15f8f7a874f373c3ec88570e8217e41d386e687670f1c1c5828d0ada15740fc81fb0cae0ecc46943a783fa07ec35c86bd074e225c17d8954813305d404c847b07160ed223dc209076b06244b5828d0ada15740fc81fb12d2195c1d9c64f072f405c15f903a86970a340fe81f903f640ac15f9004841317446ec40998312241c1048189120e25ac04c83cf11890b76263890682eb062414681751321082621388c082eb05d40c48209084e2312104c189076905d60ba81890412140c1a5815d05ba251a1a5c18902ea05e446082090a0607e41a587d110e60b744a389630d7a28cc39f81e30a3e1ba41958f690c9e24cc4e0896885bb0a340fd874103c20b7494082b711ca23c405785f924690d2e3c7818902ea05e446082090a0607ec1a5896325422f021a5c78f0a060a3416e9281069623c20bac175041323ec146818905ba25aa0bac1fd03f60e940b4818902ea08241e388c484130f3c0bac189051a0ecc1cb820902ea236a1d9c3b3051a24cc16e88e0872f07e47bd81fd200a0ecc0c4850302ea0db419483272012405c789838d0d4e0e5a0bac1fd03f60e940b4817511d223bc45b874103c211ea281c99105190ece0fe81f903f60e9c1d287230ed506260c4838507660ede2b681fd0aba462a1d9c387081d06260c483b303f2206c1058d6887670a3444482e711e906262b681fd0aba206c1f8820b0cae0edc47d88f90c9e0ecc823814103110ede2ae856d0cae07f482383b7028226ec98389b6876f0a340fe81f9208e05047be8ebd0c9e28c41db894087e307f40fc8e70876f08247bd43b383fa07ec1de83cf11ca1a3c45b428d876607f40fd81f912460b2c0e693190e4a0eb44a8872b14ca24e40e288a707e2258c1db89a705f20a3447883e125f226bc2de89aa87e30ecc45382fb134d0ede0fc81fb26320b2c38e927c87670ecc1db83f1169a23a2275c123181d0fc61d989230a0623d41f8850909d60bac48a44eb924607e40fd82cb09d620c40e288cf08260f843c689b68a07140c1f8450983f207ec6e4450392460ecc0fc81fb05e60be498c82cb12261c740e2925b1062104c28188e487e30edc1d9888911320fc444682ed115512be787831d1f590fc649181f903f6496c98c82cb112e1c740e2841310620f84442878d11650ede1d98401076b370c17a82f711550ece1da83b305f6227a1dac92303f24c6439583b5076e22640f384b106d2023c649825b12d216cc22a84cd257225821dbc4af12450ed60fc846d08d6096a1d9c92311564c6438e83b3247a25921d9c92309d60e3c98c897308020fc41db83b5076626dc5df88ce8a070f8445b878d11f512c60fc928a895f36bc98c43f181a6079c0fc81fb26320b2c39586150e4a07340e98a65127a0fc41b4928a87e31d341f887e1154e31dc3ee851709da1f5425884af087211d42748513132e2684333811b0a0513ae0fe81f903f64c64165872523da2552269d00d217608b47e044c7876e240a1d9c91512ca0ecc4aa428d85e6244a144c1fb05123acc1468f9285130a2414d8ec288f707ec15b82b50bf202bc42d4427819a4a0204cc1fd03f60f6404c442583f6184415b4423841630ca1cbc141259d06260fe89ef1fa105d60ba818886f327944ef84ef13c10dc62d2825323d10d0e34c86a10e6d0bbe2cd8577045a16fa174d2d31cca18d474842e583c607840ef8a2a831307f40fd86d30759058e26382e48177337c66c8da313b900b67278e2b06523902011d2b31ce50076011802d05d2100405d84f9011e23ac00e40bb805a0ba405d4161893606a2011c023005902ee27c80ba817b174412f40b38cde0d92016c0b3017a14a40bc80b3005a252c1ee82ee817b02cc43a80bd1306231c28d8986817b02cc43a86c905d2058c0b080bd1306228446389870dd61d7c49b83431bb606221a1c1ef06fa1d441eb841082c700b44a541619a1a25fa08ac03926bd02ce4b680bd1326109c212802d129648fc4c186bb0a621b2439d834305d2261c28c8115103e20ac3ef882f0c3a249431480b2817b0fc41fb80bc822b1d1429e402d805a231c4c381610a12045436489830a32058c2de893682c3145c2928d0d02c614cc36481150e761af41f982e90686261c49b896d06e21f74419861d124a02cc1db816082c71b2408a873b0d7a0fcc1748423084e32b42998343130e260c0b1896d06e21f443ee88330c3a249405983b70fc20de41cb836911da098494b4371904e14f208ac115132505861b887e0805b04544c98179203e0f04364873b0d7a04541c782e90ad600b41a18643062a1ba40b08871126e217c3498375031a062208ac87502290d0e3648423084e0d0a08ac98b1306261c3c5811511410d0e331866509a504560b186c10a620fcc36482e922b2207c08a86630685045608a86c8868720bc30b896c822b14c423d82e922b220ac40f81e70846109c1a186d9105e198427581150f2e034c2f146d98c2e178a1a1c2e922b2) (q (ReplayFast.packedGroup 6 0xbc4393871f0392074437f861108260ea41dc8c3119f24c346bc47d7844a1f5c23781d7039211ac0ab47db8b0e4a242b085d28faf0bb42c386a70cb60bb42b0918c830f075c22f81c9030e1fd23d8c08f0cc70f0c29b86628dcf14e4202c63115dd061e231804f08be0bb42c793470786075c29c81c90a6e055c0898025080a1b9c32d856709021ec40c3874d95121c5e54284ef1519061e22f82ed268e101429b83c3009e075c0e48157022600942c786e70cb6159c24087b10a36057c5f1846105da0da408583c30a6e001400880070d161b8c0c38aeb070a46b2373c2ed07861a9c1c5800500221b8c530851b15d51b8e10386e30472307a202c3c305da117c0eb81c902ae0da4085853717b22a1c0f186c10d4e001c24b84048d8314dc29c8bcf17b2192c05b8bdc8cc72984575851b15d1178617d89ca85db1c7c393851705e20bb438242f18786178454742ed87861c7c29b85e1151e18443318a8b14d60bc48d682ed247a2982331c71f0786178454786110a6e198c28d8b2717b60bc48d682ed247a2ba2331c3c30bc22a3c5f0861116520bcc51c45e1878614dc2f08e091511178629b85e0829f075c0e48471029d17ee042802e899718ac316862f0996351a202d34b18de14e429b8bcf08be31c426b844b18d50f0e1e1871f050e1f0c91e8d2687c71c5c63843c38786145c38f853903920744396853707c62f645938bcf019a4b0c1ef83e503562e3c5d38bdf03d24c845b9840517ba0e0c9018bb1266510160f484ef0cc61b9a1f1c3c3075e145c29c81c903a21cb43ed87ff07c62cbc5eb80cd25860f7c0d58b95175e1b040f4874d080a2dec2fd837315e230ec5de45fb975e14e45eb874d0d8207a42028b7b03ae1cb43f087d70f96460417f836306ce480c2fd881589de2faa1f1c3c307ca0f8c58d89f105f62caa3ffcb2907ca2f923edc3c30a322ca41ef878f975228e417d8be08dcb351c26b8d408bf7042c10383510bf600440038c550ccf31f41948c5e8bf7051466d878f09bf1a9c32c43c38a2e07240e88537035e03343ed84df07860f365978519164d0f0e0e88517039206bc0d680cd0fb6137c2fd871f079a14641e18413175d0f3629b83cd17bd17ee9a585371b02122424e8d7f1b1a13f45ef8b270bf62f6a26fc1d10a2e07240d780cd0a6e137c59486e50912199c6bf46e58fb60f345f244df8fb6145c0e481d1035a4d2c0d780cd1b021ffc244849d09be1b9459a82a719ad1ffe29b8b31079a2fea3edc517039207440d787270e3e1274385466789fa2f62202c66706d60c043ed84048fb3334c27e8cd68f8f37841948d468f1f1e3c6f4411999b6046464047b19b8a13f46ea47ad8652330a3c7c3291a910a0e66d8d9f1a9237541418dc48b2f378419f8cd6802701740098cae80bb01742cb405780b2016c02b47678ae615dc675473d870619bc4e086b50b4a48b410f81552246220a32bc2b9185e2ca2258ccc5067e498a211c0a7028e3492093c73d024e13921f8c5870d4e14ea1bdceb11dba0ca476442db867e3c7a16cc6c71ad9082e25b803704131e3c3d2417584120b644558657115e108c0ba888904160fc20bac42305b2195c45788ab004e0a340ba82db06f6223444983e107a622cc2de889688470b6432b84b103f2108c44443f183fa07e42db87671ad10b6616c828d02ea0b9c1f8893c85b3195c013828d02ea0b9c16c89b3122a0f841e989b70b7a255232bc4f102e90826013828d0ada15740ba865705ce0b6416f8915041223d232bc175004e0a342b6855d11560b6c170888d111208261f08657070e08223cbd14309011e3e3b8807c8f1711ec0a847778b0e1972035c06f00d51dd62e585c508491dae33481aa8ecb081c8f385a500211d8e7e8832b1f3d1d7e14e8bc285170a6c073803705164bd23a0c5870c761a9c32d473d89c6215433883128dd71c7c38e8207016a076c88d812108f6204c11145c3a612123c91f45c18e561c7435745458b8615142e045ab806a01f22d3c5a70b551b9e1ba8b3b2645007600e8d1e8db300746d046cf803a2ff2364c01d19e51b0e00e92b08d7f007458546b9803a1d8a2b2c01d0ac91a8600e86ce8d3300749b44173803a05ca102c01d04091a3e00e907c8cd3007493d4661803a19a2321c01d262d187600e92408c2f00749644615803a499a2f1c01d17e1166e00e8bee8adf0074929456b803a4622299c01d239114c600e928c8a5300744374509803a21e2283c01d234906ce00e81b28a07007436144c7803a44f2092c01d024911ee00e9132884f007489a402f803a00ba212c01d0add0ed61da8b18877f2b8475f43b7858a0ae495343b585360a7477c43b3a2860faa147c1cf051d0a260f18288869f0ebc7be415b83de056a08bc117069d020e06f808283ff01140ff43a78e9a36920eac6bf03a90e5e3638f948547160c151434b86fa2c3a040c16f01010b8e00e82bd051a481a16ec73b1eb50afe0f18e2685131cfc7624189855a141a067c3f517d902661d88a82804f009c04c91af019d05d6146817505c60b9c4b2417597760a32067c1fb019e475c146888d05ce2452067c2b70c220262013c09924c2009c14680cf120e0b8c44640cf884a0262013c02703fa07ec04c91eb051a0b6444b4027850e0a34013801b019e05d444282e7119d05d61df82888133) (ReplayFast.packedGroup 6 0x2840de843b034a053c6ba81451bd20bfc9a587c70a6e05043ec829d18fa14ac05081bd08761c0c6fe80a1037a0aac24fc4931b590aae20c8adf0fc620cc319429d814206f421d849f1bfa02840de829d047a128435741f7814206f421d814f03ee1eb46ba41f7800e02840de843b05fe07dc1948667014206f424f843b0555127e05084a503790aae00280551bfa0a740a087d9096e49ac5ea41f7a69607dc66b863505e202840de843b19d600143b382ab0633050460f42ab84960aaa178c14f02310aae05081bd2696335c20f80550d0a16fc41a883d105a1fac1dc92d7093e339a14bc29709b6331a14bcc95029e357405081bd028a360c13586a7198e4d0c0a08d8d186215f414e8037047a415c37387a504a21dc455f8cf884d7325405081bd000e00446638c65094235e40a08adf186105ee05081bd236a196c31e8d38829f05ec135814f000a08dc008414f86d20aac0a782970fe90aae135858702f608941b480a1037a1cd439381d70e3e07443968319087645ec1b183650c7a2ec496a8765084a0eac35282790e790a5e276826b06d2075c0e4872d052e081c1b284a2852f09ac1b481d7039200442c3815304d605ec1128369014206f439a872703ae1c7c0e8872d063210ec8bd836306ca18f496a8bb10eca109439e8279075509ae14b82ab04d601241b4817b06e60ddc396871f01fa050c35882f08823335c26b80e485e302840de871f0392044c0d28411175909ae14b82ab01fa05ec1bb80a1037a0bc46758331198e069405081bd0a6e14ac08986d70062013c13542f1866a0904626426b99d6332c178885882f702840de826b02f60a5c15580fd0d6a33ac0728331198e06943b481430226307c018804f00b64c2c665476982f60a5c35a8ceb04d603949a58cd706d2075c38f853903921cb443786b109ae1a249958af48d6b05ec14b82ab01fa0cd41968d91014206f40d280f5268a044c6fe8c7d009e0aa4357cbc31b590aae42588511ab105ee135836903ae1cb4008858702f61a940a79195063105ee1b481d7039205ec085815282f709ac00883690e5a075c35a83650b4a45ec2c383630c7a109405081bd268e1c9c29c81c903a21abc66d8cd71902039421d80fd176205ec26b8cc7268a0eac6738c5504ea0aac550825302ad1abe29c83690e5a075c35a836524120d8c31e832d0ed21abc05081bd268e14e43808d831afa360426b8ae68ed30da439681d70d6a0d8c13580110b0e174496a46b586d2075c0e484a38632054a135c369014206f41358521052e1c0425183330636180c64685871521128e1358c81052e02840de83690a421c0439681d7040e0d94251831d197e18f4357c71f0e5a19643bb86b489470da429080a1037a0a5c3808537236a1a94295860302f2069c199831d18aa32fc01d863d0cba33a4188858f19ce0e6466587cd19750a5e14b8ceb066e320214bc333066a32ba135c3690e5a075c103836503e602840de871f0a6e4d2c18c884b094609ac357845908ca0a5c19a832d1bc235646e08dad1b22107c07e92bd0b3a160c0d280f506260e642958dfd0c5634c436b85dd052a45b214bc319109602840de8ceb197e332c19880fd257a331c9a2838f073203d462a8cbb0866339a135c0a1037a128c1b4872d03ae081c1b28319109614dc0a1826b19d632fc19880fd257a331c9a28399034a03d462a8cbb0a56339c1ed83d7052e2c82135c3690e5a075c1038365014206f419a832d1ab231346c880fd257a016401b80f5268a0e3c1cc807d1bfa31f46988769207a09aa251c3690e5a075c1038365063221bc1b4872d03ae081c1b2831910964d2c251887119ae33ac34481d70392055c22e8ccf0cc61fc48e3487186d202840de81d703920cd41968d591b2203f40d281130092055a251c3690e5a075c10383650632212c05081bd0216001c251833518fa473c6ac44a38216001c05081bd18aa473c65f431986d202840de91270876128c65f8319198d21be6f4833519b5219635b822090b70a5462345218a42216c648832d1929216e19983391ab9148666185211901209629c882490a30cd465f484b863e0c6c675483390120b3a412c5a30891207626b866326aa4ca23ffc29d047a119a3faccdb0666328226dc4db1b220c846ac47d9989a0ca461447d799360c9c6a047b1846616fa385cddd0cc636f236ec41307191b0661f8c23187a198e26b91308caf0a545e1462f9b3e341c61f859784562f0a26cc5eb0dfe136226dc329067634e21e1c5370a72004c99b8597193d0bb6316862f05da335a1dcc5db0bba334c5d98cba85e318ac31684db19ad0bb65798cbe85071e2442540a185060284176801105e2492c33142f18dc60012141c2ed0142004400282330f6107961198004814311ac05041878b921092050c0a10fae198c0eb81c9265502863eb866305da161c0c382f10a2e1cc439381d90e3e1a9c12882d10cb6159c1dc870b03ca11ac05041e58a2e2ecc36e82ad094d02863eb83690cc60bb42c386a725aa196c2b383b90a6e0f0c1c291ad05061c9c178871f0a2e1c2c0c393470a7207441d683e7050e0ae489480a103ca1b043ec8bc31b3613f46cc42838e4e0bc438f85170e160ebc0c382ed268e0a0c5d980a118ee195a36ec51717661b7425343b985da161c35387d70cc6094496a8255030e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f943ac87730eba198c66781a700ce15540dc41a78dc6307c02b85aa830703bc0718cbe82f7038c00680a1037a1c04077858f0cba18f465f40e381c6060c00680a1037a1c0421d81d1190e03bc2c7865d0c7a0c646a440e3830605ec008800501c6024c02081f1014206f49a381a7091a19fc1078c351b36366402b841f01e2025c3ad8116841f05ec0718093000a00440c181a70cfe08b414d8bc2834f08b42bb81a7041e3064977919b022d083e116820b261a3122105c2a91785069e61a8c691b522edc8be8116830705ec0088005045a038c00681d1014206f464393470306069c6348d9b1b3e082c2aa858b00ce36a46ca8bb70882198a105c18301de069c69e80e318d2003405081bd02f60014008822d0aee0154380853b0cfa33242df41a7801a074405081bd190e05ec0028011045a15dc02a870108764d1c07791b50b1e114433e865d0b7e18f441a8d471a921f5c3ac8662830705ec0088005045a038c00680a1037a0744643818307c62f0a0c1c17b00220014116857701c6024c020800d014206f4380934708622f0c3f187ed0fca1d643d3875d05de19f40c1929d0a761554033870b055231bc3318c6a830705ec0088005045a038c00680ef18be2edc1498d551a32162c26c417b801a02840de933503a1038e00680a1037a1c0429b81a70a55024e00680a1037a1c0421d81d101de180c1f88c8c801b07440bd820b0306003419c80e2801b0034049820b002200140c1822d1b1a0aac3af8d78801b082c04980a1037a1bf400684e10c7a33a20dcc53b0cfa1ec20c1c1d1012605ec0778cbf0c7a082c0c181f7002202840de8d0b0556053466d845719ae333c6738ccb0cc615ec02181b88417024c2c381d102f61a9c07792d509c20504646417b8126074407780a1037a05ec6188c1f18520ce431e8c1b01fa4d1460c934f000d05ee13c820b0126004400281d101de02840de826b02f6001c30181451a92473c638417b8126074407783391b061aa40bd858f022e083c6bc426b800a024c008823900ae07440778cbf0306336c01a86a925aa163c03e8ccb041f1dcc3f68988841709e404981d10416060c0858318841709e40028093002208e402a81d101de15dc18c810b04d6003410585bf106a20fc3d487a7041e12dc1a382a71021082e11c805703a203bc29c86310702449c10582a71aa909e604981d101de1a9c2c3827925aa32fa13cc23d0126161c0e886a701de02840de82790532042c96a8297268635541538bc285330a6418cc4ed0d550a66049858703a21a9c077817b25aa0ce46a48145191909e6049858703a21a9c07780a1037a4b542498d3c8127074405081bd012633ac6c88339195e0a640a08c4d04f22f0c24f4279812608f467540938126331c19f8c9503a2050413c42f180ca03ca13cc093014206f413c84931af109e60498c3125ae1fb43b98cc7006e14e408b8cf9241235f408cc23d26a1045e01b8059045601f2049c2790c5a074419d833d19020aac665857f0126001417881410d0a307c00692d719ce1fa43708b1c81270cec1558ccb067a32040778cbf03a204643f18759022e32dc12885a506a247a4049411983a24b5c18c411786760cf41788279012611743318cce81e709446c740938676307c13c833b0556332c01c833d190203bc65f80fd180618b40fb81d1029e02840de85390a5a4d1462a811925ae1f8c3f687e90eb220243b988170646039465b841100b6471c1a8897916e212fc21f8bd1012601e433280f3022e034c0f3932e8647198c251427983ee335c6f0833b1b0107de259934726960f0a0e8c14f03a235d40fb8d5d0676330a0fbc14f03a235d40778d35014206f4661833f192203f40d281f7270635820fbc14f04f235c438f81c9082a07dc68e80a1037a07446ba8cc3067e32440d2832318c60ae4219838f07cd0c8e0a78cc301de34d40e88d75067e324407e80a1268a06f213cc14f014206f40e88d7519860cfc07a8c9083ef053c0e88d7519860cfc64880ef1a6a0e6452085610e5a075c95e83651766359405081bd034a03f40fb87310e3e072420a83e7055a0abc6318d71051630b4024806504a6178c91641f7829e07446ba80ef1a6a02840de8cc3067e324400380fd268a318a0e8c14f01de34d405081bd03ae1cb431e81d1000a00441038365224e0c442908cc30e020e641168d1d1522163c2c58d610cae35c20e8c14f01de34d40e885870c7a02840de865d0e0214820e8c587029e03bc69a863d03fa02840de87350e4e075c38f81c903a21cb421d912717620d941d592d50cba1d9435286cf04f2055c129873c81df053c077832506460c846758cc30306161c35381f7196e0a7612891f883ef07dc17f872d03ae081c1b386a7075e1c7c0e486dc83ef0e1410381d90e620b445de4183814206f40028603000e004462a84a11996050460f86e3261903be17f81f709c207dc193814f198607dc19380ef02160bfc05081bd0a6e0a740028013190e4d1c38080110306335c40e84a5183e1b8c01a80590b561dbc3c2810d02f214aa252c457199d0a7608582ff01420a740de41f785fe053c05081bd052e07dc6488603053b4cd400941f7829e0a7466180a1037a10ec0fb829d19d60bc49a58cd70282307c1558ccb25ae1f8c40482cf0947115466742ab8142124c0de429d8652) (ReplayFast.packedGroup 6 0x3f043178f388d2f118c25345d58baa349a347c0b1044119d60f181df13c1049e8c181268a5b00542964393872619d42124689a0da0c9c7aa44119b56104489c8ff48d0f28fc51e8a110b7a2872341ca370a3228fa2e0c6cf0b8119fe91c83ad0ccf1b44212465783de057a132c3ff04ca465a03fc0e700fd190e35091b28c7f19dc3398424851b0af414683ff04ee0e7c23d805685e7196417983b48c6705cc289462f864e4152301c69b0d4601720f8c1eb03e109fe13f82cc8bab023c2ea45f181ce3ada2f3c28705220bcc6fb45d584be16fe1c284d085e716fc51e82f317cd16fe88b82f31a050f2e1cf80a7079516ae12584bc8b4f028c070456b8ad6169c86f868921a1169e343868d21a916760f581a88b2f04cc09f80568ad7423c8458685210d14e604986128a6f147c5454531844219a409280568a5b0084347433d9e020cf47e1452183d620da283d08f067e3cba186c30d0849138611f823d1d01024e330809289b71bcc0cd44d989a221fc69344d1850e1f0a265c045047e166425e44c78336109225ec575181512ee1c093488473028c11c44b39972431a0a4c351269104de09b814900ad12a619b8fd0894b1dc403f44a3802a01346a88222894319a402b449f81fa00ba248c58f0f7512363a785030e09116e23d916288b3159c188445182e6144208bc6f1022d10f621e8780889f05dc02b444d807a34fa220c5db1b7502a605480a5029d10fe19f90d4887717c424044338d42144a211c4d701e218b49ab8662883f017438283fb07d510466d5833f064e41da1f8c17102da00ba1f1c23d0ebd0f263ae8544878700cc99c43b9838a49121a1c3fd0242015a1a0c3830cde13e43a78d9d0d6217142e585d10d9e024c30f873c86470c143b18f02863309dc0b892590e1d0bc61cc911085df0b8c16942ed80da01a402b42ab820e191c68b429b82be064402b429989d2278c9324297814e015a149c66f1bf509f635e83c1256907b60f6816907aa06a213cc38b02a909ae162925c80d7115c23684e8800b00140354265800a169a11cc0050845083e002834283ef00149ac41f3800a375a0f8c0051c99079600285e683b7001426841d9800a402a00ec0050039075e0028d3683a3001413e4195800a06520e4c00526a506f600286428373001490f41a7800a18fa0cdc0052679060e002911882f700149b1415f800a219a0a7c005229d046600285d4822f001442340f9800a49ba07ac00525d103ce002856a81df001429840e5800a468a071c00511010366002819a816300148f340a1800a1a72049c0050a0d0246002869680f700142634067800a450202fc00501f10176002873680af00140ed405580ca094c914401387922a9a008c79f0eba36fa006c5590ba5001e2b0865a800b07440038145000e11b40098c81002233ac0068007183e016c01a80050ee61fb44c08490800b01f4125846b0009004e0098007067e11ac3014013855600446578041001a001c009858300aa11c402e84310fda1dcc08c40558022004c0028caf172e1f8c3f687730f4e0154626846d000d01560068011195e01041e180f103e2107c05081bd00b6091403d84b70eae02c424d8c7c801b001c0088539001a017c904845908b612a4002860300ba08ac02a8767008211340098bf31311003600883c3083e001c0068ceb05da333c0728c8108b2116c0788005183e1d9c11c8057006a019c3f18989089a332a033c1f30eae024402a81f30f5220b43ab87f70772099415e8ce718ce32ea02fc01119360cfc6e0405d8022313419f8c1a802700446d6833f1931001e00680a1037a075c0e4801302a20694085805d03ee00440e885370a561b5c02f8067012603f49a28113002a038c07780d9199e001c62a40ef9b82001c63e40d981b218b461e8adf0ff5038e6348d95000f209400340d98b0232e43f4884d0ca21a14002882501e630e456f8d008127004c00880ef197e1f6469e8adf01b1019e00680a1037a069408580ef009e128408980fd18be3504227800680bf02840de81d70392004c0a8805d03ee019c249805e80cf003405081bd034a042c0fb83af01de053c29c853719ae0d0426b87bf179e2f4425e8a8480bf10e4239800d014206f40eb81c902a20694085805f087214dc05081bd0a561b5c008800d075e03bc29c8d590fb234f437284cb0b024b5c5e78bd1150a1fa40af884d1b121d14328405f8a6e003405081bd03ae07240a881a50a561b5c07a81d101fa4d14089801501e6017c03382a91832316456f8c6880cf31246d48adf1a21017e008805f189236a42cb8d1080bf290c033805f1832165c63440679a2a308c6828cfd00b64b5c26b887d0fc61524654405f80be30d46cd81170d06198a02fccb904161f8c11587590d810176009800d03a203bc05081bd1a92336c0338ca1034a03f407a93450226379c6388015009e0aa400380f30c5d004e049805d0022074407180131902180c22e82f11936321402f859d055632640228cab2395038e0a081d0812707440a0805d194200441e1860309ae117464d405d88de023c008871f0e5a1ab402e86e700cf00446f4833f19b50176008805d001a074439a81d9044a079425480650975004600681d1014206f49a38c870e02024c071817b03060fc4002801100aa335c66d8ccb008615d421887e30fda)) (q (ReplayFast.packedGroup 6 0x1a0e3418a38916700e40228e2e916339d419f8e14915f3e8418f8fda915b22b419a831f1c5922b6732831b1c7d22ae8248fb30652427a454c4970571229e0658050914b33ec82b48a3a1062f0c7d848a18eea0c4a0e4c12307260724395938725c51cee39d889f822e2a7a44ec04f02bd226e560836b15b922660378472912f07bc30b4895824621549ae822081b307ec026809f19ee11ec06c475b834e1d6a449caa906de2a62446cac506de2bf23b1c1c524011cee39d8c208ebf0ddc1b68b148e7726140f78157023e461c2e9d34d0b5b1d8c3af8d2c873f18fc1b242418e760e7c12182408a8f169458344f3833a0bb225ac54709e511c62c385d2854b11c444682a51f8111c64468471096909061208e9289c7452c89784e309ca16b46c24891892a39ca447c1030755141e2838fb0911b3b547d882a92119222e189918318e505fe755817f1df5222619390588d2b1a546088327067e40ba309c5670c25221675383271da12206138863e90fb3b2c1948eec90f343ec194906c90eb43d41949068869f0d3c19d832120dd0d3e7ed83251f410c8e1a783228cff1efc7e6419fa1920cfc79e4199833e066402b42a1a2ba0a8228ac1730a2905b60b6867e8dcf1cac373441b9786106a3bac1010ee921c61138f1690df1e6411f8233152d21a6113901c90cf3cdc7df832720a51f166cb87c1079e1f12412c2b9104a0aea42dc3e1057521667848fe906563e92428c1172299212e377865c908f491c31e85d5820604042ea8310889f0fe420383d3089d20de08b823b178520ce30882b905760f6c9b0482d8c46066a21dc43b0bda05ea412c26d07d517ce93483148bdf17cc2f786028393488c0e44813808a204a40ecf27047e089c80a46a587fa1a9218bc3a127320c5a059c057058602ca40bc67724591aae01f86aa902700f40208ea48d5b1c8c38c86ac801b1584006481195ba31dc57547fba3b62b6a3fbc51f15f1184e2ac86128f9b1f5c3e647f5967e439a3f8c2e715591fa63f482e105f2282a3f4ca5305be2d923ecca6715fa2c148a28ad88faf1f5c17082f914111f5e5b182df14a11f3666a8b008f8f4b442f1473d8bb61cf23dfc7bf06720c8479447bfa0be0c9c7a247bb9fce41cc1938f5e8f5f20a43d7923289470154251434187fa0d0236cc1750db108160138204837b07ac0de46af85861aba3d8c5af232d1c7e2be885a8d874c6436146bf8aae1afa2cdc11719dd15460ba859a8a1305d428442fd822e0bf2117c22f0aa10e76322839c8d971d0c38f43cb83c6451a18cc0dd0631020e08f8082811b0abc1e540818d960202043c08d010e1c560ba802e8163081c05844798e861c5216ec64f05b91076154847883eb10740fa47ad83d627523d4c33906763cea13ac16d04e91e1678a8327200d1e062708e3104963f32142c2b924d20a1230ed17b0c3909d6013827507551dd608180568eaf34fc93a9168845f08bc05a45518eae02d20b8c02502e215423b7c12325721cbc0e443a9958a2bfc57e85bd15a90c365b08b3d16be16f45a1427584ea0c341d4409981322e323b4c42709cd1d6e3ad91be8ecf029c142444580561112336c66d1b390f0684b8bc31f750e4e1c9805c85130f0414447659bbe0c3a3b1c75f1c5e08c47bc475f844e08f411d8e428eb71c8c1c94757844e33021cec39d06211cc63988e4b044e38e20e7c16b039d0a3e736823d1f7507960cd9288839f073c147816903c909363ab824d1f9a0904740424d848609347184757a1163ec41228e668e6b2cb439a8b288e7b15ec96f85fe8e773eec85982451cd91cde98484cf0da502c605a80b08e6b13bc592472782e6143a375d2fb14c107260e4935d084914162ba850508551aae0218e9c8bcf08a481444c98992450a2eac3fb00ad16fe026815e80df01bc09184488b43155490a44d98e4e185a268c47b005e017c0a942a5854a3b6a238c2a705523b521cfcff1049a38da0cbc5a10cf506161c5825e822f0a1c26c85d5032e061443484f1022d061604785d5032e161426c8287030a134491e84f1070a1c743a885010e1e037435583b8830b17540cb858509b20a1c4fb839f07f248f40f784f1070a1d4412b86eb094604cc2f381b903090e7e280925507ae27da179c63f247507460e981c5077211c40a941979a4e17542e885bf032e134491e875105e5065e047828709b22c7c0cb8813030a055423585d4832f023c14389f7070a065c14389f707f2175426c81ef04ae30bc25186eb026607440ad839f0e151bae8f78d510e15128e0f783f9230e46e43854197850e27dc1c2828713ee05d42ea84d903de48f412b85a50946065c375809b030a0ee237cc70b04ad045e2e686f918420fe408b85cc8e6308f41188f868e5b25ec2228a348d9b1b443668774822f045c8cc4727809a0552298c5a505da14c238fc7450e762ffa2bfc57f0b064adc8004667875a1b34333470b8b4a060a381c2c504ad1ac6395871d0d61159636686d10ac91bf636683ac8dcf1c8c2fb863e8da71b4c67841e583ca1b52372c7230bed1b8e00284488357052c0a281aa85271d4c14946e1870a097a36ec02501c11b3e0cd865b0aaa19ea360c0b103051ad69b983128d5f4cfc0e28f250abe060a355c1850bcd1a9631f805c8d1f0ffc166870f00d21a3a296c01f0a591a766c58fc28c5f) (ReplayFast.packedGroup 6 0x279a333c9d713b216f44f3461996a22d222f0c5092472243a0b3ce8b0652396204cc699257101ce24e807308d6059a039c09909e201ca2d1c2f9143a1e3451c407382ce026430885e1229246642d18499050e07bc8fe847906fe1cc489485eb07be235488f912500e517ae46d876688f3101423c89dc8bc30e1404cc16708d602622cfc23d1785026604c80ba87470b340b140998c22059c26f81670ba20a1c0b3861104a20264157860b177a05d42c282bd07fe0b34165859f039a074c06f9231037a0fac333915311ae126439b85e08133059c2e882b50bd6026430c81eb09320e8a30cc09902ce07ac24c84550106235204ccbbd0c220ad4112828704da02641c088bf0d0d17c645e802e8bd337cc5334543a6ea07dc164876484cb3a2c0738eec82cf09941c2837d02ce101c20483e107f2150c6b4912f08e605143d587f307360e7408c454384ca0e141be838902ce0f841ef83d305660a1c2fc836907521b2c2a18473225e12645788911122a241c481454389da1f0445a4479916e2f0c2f88e3682cf1274132920f0e3a07bc43f837d0bd218640b384ed08f1059e239912f0932447c0d782d102ce4e1223cc2650bd21864308920f0e7221fc1be881b0bf20da434387c105f22e040f38be70a86208c42f847911da1a4c3328b768f832bbc1d481e70a86208c42f8ab10d2619945604619893249b22f4c26510fe0df440d86110f8217a42768473225e35a41d4925b1bdd17a643f837d103618442fc83690c32206c1be887f0bd21d9e17c8be08bd32bec1d4925b0bd11866526861924b61d9a3e0c26510fe0df440d86110bf20da448484ed08e644bc24c89131ad244bc48a87c1120e404c73f930d218524563768a60922718446b48af0922317e451f8d69137e1bb44f24909a41e1ce443f881b0c2217e448481e71222244c5f391751a12199453a491383ce0b9c17c891314ce2ae4144925b15b1244e8ba8d090cca296a488c1e70a86208c42f8611122230045c286651a061a4a488c1e70a86208c42f82f9160a2b2c3328ab10d252426484891103c6273c4df89c5139a16f417089c724b6270a488c543122624444e649138dda28f2488c9cf08f226fa484c9e714aa27445298479121123b655884791a0522fe45f88ec921f0b8c165490d858a178a45fc8bf01ce2f0c71849039206242e7448bc31c7124260f18542920f2c1457e851f14cd235601388d50f591fc63f88ac69207039c75c8ef510a23b9a427ca4d0ecf293c50a85bd14411d6e17c82df16b918665028a4b0c32213a36ec88302be1b7408946c1975a0bec5f343a3835e47543b343a18072010c70742658746058c1d082650b52096a1d1c26507420b1412d80ba874302ec132825b0c221d6c48384f9040e02d415787550cb205140a583810646240c1d083a30d81241e3ad826504b6081c05a8611055e09b410884f90eaa19640fb814506451d6e1c5826504b611cc35b86110eaa16bc10380b50bd607ec307875b0891241606080c7005d23de06080c711ed240e1a8937491ef07ac2b7878a84cb127413244bb8976096a354c3b114b918fe5c383bb14fd181631f88ea84cb181413286a91195181613282b511ee02ec12d8175050e2ef415e8211042a114c3648611090e18ac302839b073a190427c813902961d5407146058c0a1e6434a8b110b320a8c42881f510b124060738ebe91ff478c99d8561086523f627c838c91ef051413248ef8422096a341c015238909963418611056a09941c0825b11f248c4109870f11de4e0492648ef8e4a1cac8dd83eb075a460c8df924c84cb0ad4341861111de09941c648efa46246ec1c1834303d60fac47782cb02c523be1c68351075a1c9438788f68d0702ec1c0825b11f202ec12d8207016a18440ba838b02620af410a8213037a05d430786c90c16471424c88d70986196414385e18d06178404acfa7208a3bdc04a90f48d0723848d6868311de0bec545426582c611cc897860f059a1424165871d0e4a454413248fb85c61c3a47cd34908e523de6b5847291eb46fc39788d691e30f3c47847c1960a0f3c53340998f8229f404c48f1877a2972477c51f0a3a2fe45dc82fb14911b2e365873f0e923002468c8d11786239a476ceb317863b7a475d2f7071923a619c833b1ead213e50a89e1109e2932473cfc520b20ca486448e5a57a2b8c32292e68bc323843278bad17ce0bec51e43679516178453f4125824a0d9a471c2a30b0215dc87c48e1975e2fa417d8a3e91bf07dc311831091bb4bfc5d783b11729236e40a851f0e2d1bae3758aea91af048c273871b11ad23660b5850e88f316dc23c48d78e461cac1c948d5835e059c2b748d395c60c4c08e81508eb71d6c3644105820a4092468c3210676233e5e1906e864b38fc1928e2c919b1a1475d48cb8c221962464c8c911960c944ad48cba0ee0c847fa48c9a1aa416c1948fc8918f1c8c395872f072517562ea8312902b2f5c40a8be4918b2dd45e88b9116122f62460c219024206f48f242f38aaa157c2b08a4105e50dae460837506d62de2461c03900b24d7a460cb6906de2eb2403ca13100e109245fce7701ce3b7a45ec47b00e522ee31f922e852f028c14b4893803231123afc75f1125032606480c308f522e60dc929e82c305840d648b79d0e039c77248b593c226fc4f3828913b1))) (q (q (ReplayFast.packedGroup 6 0x2b41eb86f1011902b6037802909320df40568409080e1734243827f028206ac05f912d022e073a05fc06f075e17e41f69225017d09fe056806f0b9a06dc243849d09320ebc2fc81750c3a0214045876b07da489405f811713a62caa0e7ca9b15562a642de8aa8805301bc0149261052106ae3d484728053127424c80ad00de0df490781ef24c21c6c2e681b710ca00a40a081ce805306dc2e681b10c3a00a409a806b080a1d3439a881d07a22052056c49d00de3084056806f0ea2498420383d70de20df4046cb1f05aa0ffc347827f011a0462056c0ad01bf01bc61040ad80de2c7c1fc806f0c2611b423580ad0e32102420592cb06fa0514191871711421abc0e740ad835601bc24c8613036e11b4235920f015a01bc0db840707da0df406f81cf9ad2227a05fc117017e2a945558aa30cea2f220d5c06f05a902b61be80ac81bf088400a802101be0a3447d40ad89ea06ac33d81ce80df184403780ad0ba23e8c037838b015b0ad428483bf00de023c12f85c90b0a0e8c3b191b9055e4a2c2988207016a042c15983af02ea121c24c80ad086623845e5836709e615ba1b3c6bb0bf20d9c172879118822f8a298c207016a023c8dc8763247a07bc8c3825f0e3a1c3c3854509874601bc1df81ba874722f40374379a13e0ca4824407b80f6039c179ce951cbe0ca471b407b9de63b3c1948eb680df1844037846f00de0de42e282f30b0a0efc15a82b3055e05d430584870d9219841d1815523721d8c62580ad0a121a7c8de807b07d60b2c0f581110a611426358870f02c50e8e278837980de16141df82b5055e14240068737236e0de40b142f388d601be30882b500de0efc15782f309f213c43598d290b8e1b6c31e920323d20e8a23ccfc3084308fc85e42f385e602ea198c72b0e1d0bce037845708da0ad40458085077e0acc15783af02ea0f7c1e981ef082a1ce438d871923f60bcc24384990c2a18cc0a9810b066215340c64331875217a456984210fee0afa179c1ef082a1c7438c873902ea30cc24384990c2a18cc0a9810b012a178c07e818d0d0e1fd417c874d17b610845f04095a45a0bcc992406f8c221b2c1df82b5055e025427c87631a521c3c27c81550d6647048dc849508e635ac4e09127075a0fac0f581570b8e01ba04ac3bf056a2614365809518961d8c8dc82b3055e0a1c0ba860b0c1e125423c91fd0a42235c36483eb22a61bf204ac3bf056a0acc157828702ea25f422f860b0c1e1264558833102c62b2415e88bb012a230437546cb83de13c41df8625130a0de44be85a1092a1b2a1bcc5f9056a0f7c1df862507a613c40f791f706f20acc24c8ab10dd63e9a1bcc3791169228e042878a856b184415a440f8162088a15ac2b5077e103c04780bd0cb1103e1df840e8fe74c3c0b147c1914635347d842b58c221254039930f056a02ea207d30f01750ad60ba840f011e21fc1df82b504ae081c05a825f0c161fcc2d487c0856b127415a48bd877e1a52125c23f0496383a207c3bf117a103c05d48bd89f220c244cc2c30b4d223e70b8f45048a3c0a42fcfcb20ba0c6c8444859849a228a418c5d10d65132618d9082862f0cbc520904682db4b8419740a7814e0c5a015c02b02d905be0b784c88b4701a42d1482387aa49b23fcc3d719991abe0e686ae8d7f05d435f449f83fa127a298c1f90a611b3e38d86ce8e5b1564396429b809a0a6a32bc3f90cad16ae01c85aa84bb1fe412e47f38b0a061a2d8c5b10ab2478a3e0c75501f2411a3d4d12f1ad11b660db86130db11c5e189888f062118760e3861c8dc72c7c16689f68c3b46ec23993110dc5141e1c08d50895314cc387433da5a20864395861c840b021410243319f862f0c84f432f867a1c5c19784a91e050cbe198832f1e210cf628387a906791ebe04585fa8edf1c6c463476791e22b6c1dd8a688a1347e400685088e6f26148fc85ac8e63079c7cc471786660cb419a8f488d9722640ab469588da11ac12f443f8eea0c3a014c43f005244fc785443f9e8210fc7e44621858a48a2302c2fb14dd17ae36181628b634cec0b588fe8b470b0c10d450fa4720faa1dfc49500e503a6109890c80e703a42378072854718141c6410391c60a8c7ed85731fad03a63f980e90712232a074c0e90e3a1fcc399872b00e61cdc2878103077e05040a6838923f6483c1be83d311be104443784048a1f03a438e87f30e5601cc39b861106d218841df814d010a0e248fd920f06fa0abc11082cb039a496c38e88310e4a126424385130d0e168c57584050d961f021dfc08f00e5040e12791a081d301cc0a6861101d2232c351810307120e1c0cd8ce8870f0ffc0b141038e6e03a4465869b0d4601cc0ba824f070e16c43648731033503a6039860f0ece1cdc243849d0932182c0ba8611050e17e404787f307f213c41be8103075e0abc34c83d30ede07dc34387991622104434a8851080a20541df885905be0be407487af17922f82081c37d09e20fe40398175010a022c0a3876b011e1cdc3088369056a104c11c87390e3600bc8fd832323061dd4081850f0b4e496c16186871046168e65185eb102a3ab4462864f0e2e168c5f34823880a1f023f9c073011e02ea3b3c14100e51d96137890e8e6f115c03941a99ea60c9c8354195832a06a2398c3ff17791a6620487548d271fa455d8b0305ce) (ReplayFast.packedGroup 6 0x5d40458085018e07ac3b580a1026a02a406083e500de015407281610c061f4c0b2c2c70571058631c87c90a4a1b5208cc1190b8e47a208cc207016a44bc0f591bb08e6046431c8a7681cb07ac0ba808b010a04d40cc876a818f033405440c1815207ac27c91f3019a07ac0ba859d25d61ebc8dd40a98142105c636409d83d605d40d681b1237602740b280470bf5028620b84f902aa05d40f58153011611ec2788c2102c601bc0608d9280c713e406384f900c605541c484170175018e03181eb09f240641b8808b0142054c08e84f90d62105c27885ea814305d404580850cd207ac20b8389026a0e1c02b406389f211bc918405583d605d41fd816909f2015480c8063015205440ec8153191e03941c485cb0d9a171404580a102c20b8c01782390c4605c20b0cc2107b209d2054c05509f205840aa838904f202a4610416189f2018c02a80a903a605840f59019026a0dc435881a307aa07b416989f683db022c27c8055034602a41ea81d303d60a020d1c13502ea03242b1416180c6015427c80c78d4e11bc0aa406383d6015427c816102a6018c054c1eb02ea0f6479091f3018e11ea031c1eb09f2015480c81610d6647040a981d3034605540318d29015207b42b183dd0f92171c0f88281851a27da0f8c017011215a414041a382d2205a0b0c389071605841ec8c2082c307ac02a816902c106561c58c20829f4dfc08f81eb02ea23dc79040a982ea032202ac10f022201541c583890262076417182d700aa0f6404fc0cd00c30efc15d40558222043c27c816907f607ac0ba806101de007c0d1814f0e2602a404d809f1382480c337830b00aa17bc359858f0b16129a04fc3fb02d2068c0a7806103d613e4087811101de026c88f83d9104605d4054801f0e26027c93c819508d207c418185650d3107c61fd817502e226342b085670ab218f43588539094d068e04f81eb07f605a427c810f022203bc89183a507b21cec2e881958d6647048de8170813f07ac1fd816909f2043c08880ef00c2027c051827704e60d0c0f8881c81df05d4077861680c313e40d285a7074a01840d181a50222043c0b483fb03d605d41718277032a185a030c1a5074a068c088816907f607ac0ba806101ea065423d8273103b16a439d40618ec6028c03043a582d223941d245a78222043c27c816907f607ac4e0912306860bb417185a700aa47049734817908e0eb240ace7506523952056c0ad1d6d05fe0bf8f7a8fef2c7c36147cf822e08f48bf47bf80121ea63428bcc889b3ebc08b844d20fe08fc3d486272102125446747a99f5e113483f823f0aee045c3df87a9092a42023d4c7cf090641d42ed8faf089a41fc11f841d0f511f3e7d7844d20fe08fc2bb81170f7f4c7c83747a9892e3b4a226c7a91da611bc2268e648f531ea42378e648f533ebc11e8117092e233a3c8c1170b3d1de60a09046802315dc0088db88eef15dc3b6c2450917016c070444d9f5e045c11e88cf0eee42040738faf047a045c03f876d0ef2113424590748eef039c7d7823d022e00dc2be92f50f4a1dec05c800b22fd16ae3138571022e16ac2a48c748b772edc20e879f0a9216ea3bac1a1027a04c445c47698bba166a1e3c3cf078e297a3a6c2ed2699083e02e820f250a06ca2fac5f5094d1d26942865b036618ec3b447439ba235ac3e746c58d8a490a043cb6d010d087638d821c8b1b01bc15d436d86da226a0cfc8e9033d08ae02c822b01c115762be88a4807b00f468786ae80d71634014806a84bb405c7bd83292009076e27484e50e361c8c28981da80d716142ac855d0932121c12e81230e16115c0478085011601ac6f687230c6630840f791ab02a509762c685850e2e023c12e4717822e27a2389c12f037913062ac855509811c2e12f873a8e0f460c98492c48c5320ac3ef86288ae7196437785728dfb20c439d46fb8df61d246f246fb95f61d0c57e46f98d624582355c8130d551bc6167920b19711b6e7dd90970d9f045c5e1450f8a1e0fba365cfbd17864262198d14b09ce0cc49a446c9963e23ec16b46bb80ba0d4c0fb46af807a415a070c03724e1018603080e08a631254014435786ae14c2324c71b0c911a7e1ef82ba833f067c7e2450f855a143a033c19300cd1a6690b87770d3e20b2347c71d0e4a1c1a33fc399087d19ee5e181668cc31c4c348435f86be205c91d46518afa4b1c5db461d81fe4d122f7cd3b0d65131e2c786a30bde131a30ac6fb0d31183e878862721e5182e3088833094d0db61b9836d16d109fe13f86271ed916a637c825e896312c48409001064e3dd22bfc57f233d01c60fc8071005d15ce367805c800f155400345318b520172284ce31064b0c94190833b1cc913ce4448fc488b31efc62d867e886701cc15c440b8f32092411f869c87674c241d942b58ae60ad21e8ce631c7a0ca474d436786ce38d21d1cc131d310d9e72d83291d190d3e7fb910d065241e2142d26908b20a1215ac6850ca1029e02b8775014d0ace1598ff7044e408a159c23f04663e1a157c1cb07de0fac1d681fb04e611ea13fcff91ede0c9c83d41cf95ae2abc17389d882b3056471982271c8d049e42a812683572c7c4f689f681bf0d3c47340bf963e27dc1ff805c805301bc3e18385005102b64668ebe811b0fe41ff89f6805301bc63680df00de00a4204840706fa)) (q (ReplayFast.packedGroup 6 0x3e2048c03d0121017e01e805e80bb00f402e4057807a015a195c52b091e1452178c4ab16fa177c5ef42cd80b60452159c31b06663ca214ac31b051f0ccc791416f804a4a1432d816f09010a0e19a8032840b08140cac3890329098e00b84dc840b13e46ce405580aa206c10242338092153202ac4f102ea08cc02a834107dd08ce0ba834107d10816610932713ed05fe00b817e836309b415b40c19042464c40f87cb018221720c4c03d03d612820bfc0250ec9022601e815501121342081d1f90a7611e2009c51f002503c608b828f0781030667f9256813b29b4712400f8fae193c3f440039ad230cc007814100061e646b4800f186605040a6800320423b04786809d01e2115c06040f1844e3c3422b817f08463fb204ec33f1f1100a66b48c330282003c8108d691d8203c401482251ad230cc001814d0282115c05d84f1191621bc04e812705f244a2014c429005230ca078c0030852040c021842d0fda1df408b8a2d038e0acc08b84850932313c6458df505f234fa001c0030147089405d40039866000c65987aa813b045c244873d189d000e1128d6909e230cc1be80f10052322c0a6800f18ae192c0a08369022e2c7c16a8b3705a20b34051809d145a0efc20c87ed0efa062417c80031a7e06c462784850565062608b8b1316460fd4332853504090276278808b259a126c04e91af16a60622102cc8b022e0efc6f585d70bb22ccc13141b18a2e06c40c0887082ff21a47f040f188c635a2025c0f523b9003e619804b0466003c11f8eab0c4e12747c5404b9ad2118c6b48233001e08fc75581411df6045c62b80430912313c6fa80291f15003e07880af046608fc025817f001d012e6b481411865003e6b48249047e08cc05780f10506003c02541478b7a2a4a025c1171ef20aec0a38204801f0a0c07880af046608fc6b481170092012c77d817f1a46003c62b4205840a29aa078c0f1050708fc11982490a623de2078c3af015e08cc11f8249044a35a422b81171ef2322c7608cb11efe32d40a086270ae2166477d829518ae012c0788f8d0d0a16e441e8819238e0cac7c18f770c8e041c8c185f305e20df436440f19ad2045c1d78c8b1d8208cc11f8cb108ae3dfc65a862704923de40a08efb052a315c2c7803b0c4e045c1f2867d236a32741a48f871f06153c0c080f10b360a0c08643e58b3215c42dc883d107220648ae86010dae12448e38f828693163c01d91b5193a3e1c7c1818101e2135c21e810c852b00ec2cc8571083237ac28287e7038e175c2ec868b0d0a1a048ae882f22d618020e3c181001d06d603785cc81cb05e479e8497036a3d140bc8f3d1d4603942348e1681cb3c0c11e81791e7a0f940bc8f3d01ca3d1c78181ed09063cfa0dac0e51e8e189c2d981b5111e3c0c0728f47052a3cfc2ed81c7083a3a8a14ac17909063cf20e3c179092e3cf20dac17908c63cf20bcc1791e8a03947a385e51e0505e60bc846f1c2d05e63c88f02826b0a5463c40e5892a3cf40148f2f106e3c0a063c26d0bc102d6109890e807b00f423083ff07f2031c0b1403d807a023c072403d807a02d42d9820704b6039208cc06f057102361dd8a1a807b00f4046858d015e113a01fc073057500f6254803d08d611bc0e3403d89521c8409a83f90e5e1ca405f803d0a2e0fec1ff803f00e6276a01fc3fd07f20ffc5078119022e30940da8bc3016a32f41a48cc0807b133c09a8c25007a3174629832918f500f62678c25007a00fc66e8df10652352a01fc3fb07f21e0a01ec1b5007e133c08c8117026a0fec1ff83f90afe00f40d283e707d60ae436b93610d9e33946028cd0807b1ca41fd87330e421cbc1ff83f9083e1c1466e817907d200f415c93611b8d133e61281b50232045c05a82070e5e0fe45e18cbd099e1a9c4758255261a3072267c0b519820d241fe83ff07f2283a254c1b5022e12a46708119178512a66708ca5095237e462183271a9d12a6670833f1949113e09a87fc80f3016c03c9350888313bc29f407985ea01e21f2c4931e850f76388866087b31c9424792190bd90b762b382dc853704d414d41ed8afa07b21e3c1350ee904ae2b6812a81e704d407943bf88521aaa1d2c06911310e4e110856103f21554254821a83d307a4398438787be113a185c2250e6d02ce1ff80b285bb15b439642d7a6ee150a169c135117104ae2b0812a85033ac45e18ed684f30ea42778ac315ee16f4568427595de0b7457842638f261a4211cc04f226d061e2e78186845f0f1c57283c514d107c630685030725076619f90f8801f00ec21887ed0f1213fc007810c806700cc7ab8f11022e2f0c788823d047e309a019c461006607620f6c097176e11042ed82a9007a147432840338066125c75440339ee600cc24a8f748067189c2b880e70066045c3ab84831ec1076e02d87ce83b3118c71441d5863611320d8cb451fed04ae3388642800b00bc00284270256076a0d6c57b0229068e30f86c483331fc44eb4171807216aa0b4ca810c0a27220b0c6e509cd04d624b81b5023202bc3678262823307540a0822e81cb0ffc1fc8162818f4a4c05a40c1824e133a054c17511ed018e050806303d613e480c84170d4602a406083e50232031c918937f2702047c08e80e502ea0b2c168826f249a10dc01740e5882e02841c48162818f02841c48417070e) (q (ReplayFast.packedGroup 6 0x37604780bc8137403c85e4095a00608b48294065846e3e3200ec00f00ca07bc0ba81410092007404a81d1039a026c16182e3082a10342a680ff0e321d441d683ed0656046204dc065003a02540a0812f043608cc1af409582820694987401d80ca01240a18141025e07bc0ba80dd0312007410b8669012a026c1ea81ae81bb05040978065046603741af821a81bb08cc0328049028605040f78175057a037435c83f509c6073416182c9031a13c420a840d0a8e47a438c87510abe164c2e383ad0a220fb41788481050e01bc16a9109220a440482091070c5a15e40fa42d5880a3ea411f834e81bb08cc097806503de0a5c06e818d07250746024865681af07bc09080d682b714448a185c70d41040e08b843e801f07bc20a875109e2196400781ef082a1c74278930f03a2040c1e983bb07321c3c0e9846d02a5040e0e8815b07ae040a0adc1ef082a1c74296800f06220c3c2b08567004a056c1108708801f07bc20a87510242054c4be81d1001e040a0e8c1ef082a1d4498782d5173a0f4c0e8800f06ba1a4a0e8c15b05a906660cc87cd0d2616f40e7415ba61e2e741e981d0820707bc20a875109e2040c558815b04eb00cc226831d05b5056e987815b07a6227a0adc1ef082a1d440ba84f104ea0c3c1ad8025042d003e0f784150e3648ec917875109e2003c081c10303de105438d923b0e3a0c240ad808b11f5040e0f7812104ea054a007d22d0aaa003c3eb8377020507460f784150ea213c432c835b07ae0c441fd808503a21584110800286b717a41ad8af087af11bc205427583de10543a88739261e0ebc27884ed08da47bc1dc8d5107f60f5c13a85ad085a261213ac65915621bac1d48033089a14f418e827487af19645ce83bb85b6045c3af435d94c20d6e567878d15d50d4e582836f15950d061db8bb4862b389470c88511c1d0bbe04d829a85073ad475283271d9508c601b92ba81f303e42f9420f86660a0a053c213037901a603480a6840b3bc41028eb71c6e3f4c7f98fdd01ce3182102cbc31d0e43b445b850521c507f63028b38836708f41188efa811b0ebc0d9817b17160be417b808c836730840d8816282f705ec52f83bb159905ee1e286a881c7457c38f40bf86a60d6c12b4091817e2c7c31e8091251206cc05f80e30dee1bbc02e817b08e61c2c1a984910846449c1eb838d097648c4387417b80ba14bc05f80e30466023c0bd8c8307ae30820bdc35306ba054c0f78c20812302fc07186f70dde02440bd83e7224e320c1eb81bb1841024637780bf01221cac1024091963e02420d9c6ff036502fe37f81b307b61c042a986ff017e17d415c416fa1d62f0c7f740e38dfe05bc00c880b017e06cc0fe863d19ea1bdc3778121026e071490d80e3097205140a6805081c70d6c071413787d204dc02841fd8dfe18f4189801902df06cc05f863d0e02129c0fe855702de0c4c3838025090105be0d980bf0e02129c0b783db07320f5c184820f00ba0d6c17789f6841f1c0405f81b3094e05bc1ed8b1e82df1c0437b863d062a154c0b741fd8e0202fc0d984a70c7a1bdc37781fd06820c4c38380250bda083a1a0c63d068106ce31e81b30622163c1a0c1fd0682196a0d9c3990b1e1bbc0fe854300ba06cc24185f68a8718f41ed858f0e56196c230820484b3174494440bf8a5e09641ed88930c7a0c4c1eb86f70dde150c1ad80be8a870f6c1eb83990dc512e625c836484b314bc31e83151126096421dc3e10175096631e8311087609641a88fa284b30e0412c443b8a5e18f418a848911260ab41888bb103fa161c3738a4706a21a540dd416f804a120421d855702dd03260648152868b1ef41a2451d826206f20dfc51d037d14fe28e887680bb1bdc377805c8a7705140a1825e8a7302440f2453588c2118c12f452fa5b646bc3e1418982220622033c19d00cd149685c8fbd0652414214dc131027a0a6a1e1c117078514862ba84308a3b14d42978bc48a2b045c9c944cb8c4e132a10bc08b010a15bc22d40a780da085c0534281a256118422a82810a06039c28a8fb31f6a31847e045159786427484885058afa076a281ce69178638ba27fd21d26fd137600a801f1145136e74b8ffb0eee43f2267c17505c609bc26744d1a6d60ae2267c47b00ad131e5d78ba5174e2e1c5848b68811b02344e444ab89562d1c5ab82fb1401030628f80c089572d5c500811705f22c345598cb3070a21fc5aa8b59173a0f4c538878d168112a601784c508a1024e2e08092894317e40604499a3f61cd2248c3990845103e2be922720ad02c6058840f084a14cc2fb448f963e1c3c4fb42db8d3a0b6c0198479864e113216dc32905b5113e25b8f90887f039c436422986a20e720f8c1f10452090c81341f19ffa08dc7c5403d807a07c2002c03d000903be01e80ee852f00f414b443d807a15ca107c03d041d10b601e874c884700f435d4357807a0d5a033c03d00cd107e01e889c883b00f433f4419807a16fa1ffc03d0b510ff601e84c687f700f421f40a7807a029a1fcc03d0db9079601e81e4839300f40e443f5807a13421f4c03d0b2d04de01e813687cf00f430143e5807a136a1a4c03d0a41024e01e809285db00f417641f7807a07da0f9c03d03e5075e01e81d6837300f40dc41a7807a069a0cdc03d0335060e01e818282bf00f40af40f9807a) (ReplayFast.packedGroup 6 0x12400c801b130a01ec40585f30c8e0e6433980f905260124026804f072a18945ce91c3080a2984558867500ae030203dc0f9031a00c200dc395009a01cc0188019002e005403d8099003602cc0c680f980e602ea059c01500e60e5402682b90c4209b415d8031003229041ac80f9001a1d3c3a9882503260674059401b88d60e5402682b904da01cc018801b0032388c5d18a410ab20e7c37c88608133156c0b1407b8572159c13885f3043e09a413340738062012412b825f042211ac2518bbc80af045c1328bc3120238fa018c07b027a04c40888031070a0e54027804d0866012404c825b007e0ebc03983690032005c0858bbd04da085416183eb00ae05dc0cc81590a46129c08291c323ea192c4e58a3b144e287450882e5068a1d2a0acc04d009e012403d819701320e540398433022200c41c28bbd04da096c161803f07d604c409e8057042a066400b801902ee0ebc1038369021606d429184a7020a470c8fa864b02b22eb45c38d2b16d106660a2804f00921a0a04cc19700f60da40188225072a0124027804d003616cc128807303321afc1c28111028a173c22a82050132069e89481a7036b2f8417d8ba8834f07a436084cd17a60bec5d2419980f600c41c28bbc832f00c41c5807a82b30bec3f08b93068a2dda03dc07b002a0124018825f04ae169411182bd044a0e54026801900de0c2415c826d061e056450c84010c4a196417e87b7094a22b20acc3950062012412f804d00de0c2403d815910b60daa0acc3950062012412f801504ae1694111804d00de0ae4136830900f600641878049009a1964095c1d5115a039c48080bd863e3aba03dc031009202f2018c015009a012405d8031074200641ca82bb07a60c3c15c8261075e18941d58b9d02161bac27886fb0cb21f6403d85e90cce0574175836f157901ee1d482bf0bd100c6027839500e602ec1c480310092013c00a814500f621ec6b4407b809e01241ca80bb009a216c15d83d30062051400b80150032006c09887ab02560c3c15c82610d3e47f43ec840500f6199a095c59105760f4c187885b05720884001819904e210948e2840911ea04ac0d38165070d00c605d8389001a09e40cb84d501760e2422a8395009a0ae413082bb07a6216c34f810b00621bac3ec85e90cce077c5678af11ed22b02018c0bb072a013442d8145071200549a682bb07a60124027803106fe05640a28687096a0be40da4279828a115495c80bb07120e54026885b028a00549a682b904c20aec1e9869f0092013c13c837f22520be40da8be684f3081413c87d88757174c4c243a180de0e563e183950e2e0e1434a439589e21c5c91e87510cb2045c628811110fe0fb4024838504ae097c0f78b1f094646443b181570e6a1c3c0368ff5073207521bbc62d09ae12fa1b8c5550ac219ac2f7403b90263ad401d8f04841b0834292424184821f0a1afc6bd06020ef41ca435d89420f2a1adc57d0b75011e1e48844804f05540138563008e116a1a7c63d01221972195c58f19390c7626091f88627189432c41218242303212cc08501160fc2120c3850e2d08361b481d51f5103c60788e6d08c6083438b82250db508367dd820d212e0a1c0788e6d178611bc3fa420d81e2118c73640f1841a42cc230807501e1083612090b5041a112c0b89096841b090485a85b300ea4284239820d1db109062fc82590b6601d438585b300ea090414383c084b3125485a413386e20caa036c31306aa19e40e581c304a604841ff812303a61744036825905b6411c08b8b1f02661c3c55b817d05d627e44fa84ef13e50966036867906aa070c12981d30ba2089412c8659063a0a0458f83e4863b14bc18e406d8cf20d540e18253023a01b40e981f90612241418ec41906550c4e1aa867904a60c74090811d0626156418781d30386072c1ff82250a5e200c36c8281065603640d088e4863b19e41298355063a048408e83130ab20c3c0e981c303960ffc112832b222a0a0436c88410f850cae2358154863b048408e83130c8a0c3c8c181cb03860ffc112828704da1ecc1d583090b8645e40aa82f10a5611943654309844a01bc14042eb85aa4a540738ec906523ac216ac8151c5d08760c9819d00ad06d633e800d028204f40da82d511a506d60a0821d1bda2f4c0da8b7705ab461c05d41b58cfa1f6c0da88c909de2f820dac67d068e0e343ed8aed05d62fa40da82d50b7a0f1c1e98b9285d728ec65982eb1655087633e87db001a478c07f91ab23fa47ec42a91990e362ddc1c6821d22f20b6416acbe91a0616f41da8b9307a62caa10ec21d26fa2fa42de8b92855301141d0424b808601046534247867e393a11bc2bb0e2d08b619c833b0065075619a81d4806b00ec01a8e068437023c38b41f5879a2ca2060c9e1137e279c4ec80c1079507463da853e831306240fa8e151e0214d40e8418983123ce40378716831307d470a8f0104363a84154857d045a0624798422d88c2112c79b876d1e6507d678081f508c6115c2378f391e623ccc2658f368437125c798811703133c045e18189047e36d210bc6f7033507d60fa84951e6107d60378717044a045c5e18f0083a3045c2cf8f308367045c59541af8d36017432986550a65062611e82471e0104be097820f116104be717880f1c1d04660d98e0f044e384204ec24b0139))))) (q (q (q (ReplayFast.packedGroup 6 0x44ec2ae400b80ee002c1e141e58a921ffa0efc4690d65077612f8aee8397013c05541c3904a0fba0dec351264906ce00c849e834f045c115408780de021a0cdc30b050105be77486271dd505ae0f181f481eb12bc7e040db86660c6c795402f805e0a5c48740b788c211ac353858701b6458412a84df016e1c04112872b0a62115424d82050b1a045c24c40db8d4e196405b86a701b502de2c386a702ea14c423585b3016e1d040a0804b11061f6c32d8225070a18e4230845501ea045c102816f009a1144091c005021346b417d80c881eb05d494288f500960da40d340eb8032044a05bc4610d4e161c96a829d08d6115423780b72622054408e8c2b0cb2090407580c502fe182a05bc1ef0386077423784550d4e161c96a829d06d211ac325865b053218ec05b824102fe03ae8dd9231114e05d42f8847b021103763a286911c16150205bcb4b169e02dc51440db8dea0792069c24b1e09030e70c83271cb1022e2308e690116161c08b8e2f178606ec185408b844a045c281403d8b9e10ec2e78585007a155c15d82b726da0b0c2ac831709820a6c191403d8b0a4a8c0fc85570ab2061c3fc8162800b06cc01e80c31516022c5f4800524b62e4c3c68be0800b00145768a3b05be12aa045ccb3007b02ec002c1b3000a2eac01e8cb317d100f60028bab01862a2c43f8be107a61e345c94005800a03ac1b480dc800b00145e9803d17ce034c3ee882717c213bc0e5403d8716100451d808b0e9e023c64984f910621d8c0cd86550aa2356a002c005007a022e5f08be90186004c545403d871613dc2e8866c800b28ec0618a8b03be2f9c3a380d30fba209c3bf87d5000a07045f084f501b62f6c009854117d2145c3638513007a022a06dc0f517c100165f380d30fba030c54580db17c200140098be8800b2f9c3a3882717c213d43ea877f1476030c54581df01ea2f6c2a085170c2200f40458019000903d641380c3037a2a2a06dc12309ea023c0a840d38e8e030c8e68a8a818707c40698a3b17c2079c06185170e7e150441587df009607ac20080db17ce13e420b901906da4c8a06dca3b17c2079c06185170e7e18a42a040c38186034e5d580670365030e5f08401009607ac29780c317b63eac06687c281872fa42008a3b03ce4c1428c881f104220ac3e588570fbe045c59592c311ba2e4c99192ab080500165f08175094e034c5f4853703d6030c0b588d9098a0012069c1230d8e0e5c6a992a90c660704042844709b21e6c274874123e9022e51d8bc701a647f4091817508ea11f425680db087212ac27584e90e361dbc0fd808b033a11cc54584870b9e03d20fdcded098a142c09184e90e461c6c275847f23fa05d425482e3010a020c1a484731516121c07ac4710a3e0b645f4403d94762f1c06991fd024605d421b8435100e1a8454592a90952147c07a844717d211f401e41cb874e2f82075c37517cd00f62918d53098647f41cb81cb0d8e13a438d872b007a1c1429c9277094e11cc057807501d507d61ae828883e314bc5f441bb89e202ea0dbc05d07d5048602582388133012c3d6406b8a6201ac03781bb0e2d01ae0f7841511e601bc30981b70e321c6c206817500960fb404c8121075a01ac280412195c6048407e8365230e0d0c047808b0a51009e02581eb23e6009a0f4c5d103c301bc14886f3163e07920eac04b26f1028602580a0837b078428d8c7e836b0f4c91b816282d305a40fe8a72834b006405541a3a532220494b41a18e064a5a0cec04b26fd018e02580628333213c18682e71701064e31381b283234004237819108c643ea0c8c851221d04463598aee821f15f46b740f5886e060c51740c99472272c28d8a36815703f40258112814f38940738ea6814b037438b409b85b609d419a809a813f04f409882d280f7012c0f58175019101ce27792ed1c161102036c17509b9019e1ef80728097019c037806700f6012c033806f056e068415c404b80ce043c08881eb0096133c0c881930b19012e025816280cf012c38b4057a58248ba025c0ab070a015c4fb804b00af02ac02b809e809702ac098810f022207ac0ba82e30a3a029c025405782ea043c08880ab00ce0b8c0c981a1034a04c40a08145071601b40f5852f04b6041402b82ed074a15849ae856f23c6029446c85310cb20ae4617873503ea314488440ef89b64432055c08f00da097a053c175014d01b6047846b26021744087811103d605d4297865900da0e1443f8415232246e407781a507aa1c7418783ff11f609ec05581870b621922036cbbd08aa1744047846b260203d40cc928b06d601b207ac10f02220b8c0f581750a3a04c41288067053603d42c691dc833305d404181bc832f00bc10986c2802b005419e41358afa04d205ac0150169060e33882dc80770efc01d4179806e14520bbc0450461056630481a2807b181c01e413786621392082c4bb04bd03e60ea8378818307c426940b383f60ff204dc31f066e3bfa032c09b0166090c03240bd86f6075405e8ebe8167179c7ff409984b246e203dc0cd0d3d01ce066858c80af07ac980818280630ccc19681788037276456682fb15ad006600c8031070202ec00c837d006100661ca806f00360e5402680310092013c00c85610cee17cc1b083630b4a16bc0e581d3026e11ca00dc395009a0ae415d80730062) (ReplayFast.packedGroup 6 0x9b43b38aed00ae0ab415881bb1f02189c093809682d70cbc0b68019002a127a02bc71700de06b438b80dd04da06ec02b812788aa11ac09386eb159e2bc45308aeb080a05aa02bc71701ba06b413682610ece0bfc0dd8aef15da09ec12a845700ae2bfc13c84ed09de049c57b405795da1c5c06e81ad04da1d9c00b81bb15de0a0400d8ad514ba147c21786ed104e189c13a805706d2003a140c1bb15de06b4130871701ba09b432786fb0ece0bfc35e8f070f9621ac37586e884f71c5c06e826d04c227844df89e7228a276212ac1ad0e2e0374136826515da1d9c00b825500ae09ec1a583b903de107213dc71701ba06b4136840708120df40fb427994d21fec57f4273886e229a02bc0dd0032127c07e92bd03fa08641be805684ab025c01a862701ce3b8a0d6c717022e2bb403782b9092e126c37581ad039e11bc48541cf822e183c5e18254802f1c5c03780dd0e2e007c0bf8025002e178c06283b681bb03740e78aed05ce27720e7c0dd05c200120b1c1cf0fe5037613c80dd0eb6281206ec1bb0f9a058c13c81cf0e2e4c3c0338cb306d20df4349864f04e6281c4e189fb0b6e078c28f866501b909ce1398279839e06ec38b8aef156a058c576930f00ce32cc1b48a590d2610bc1e786ed0a3e209c31382758c9e218c43983dd23a5073e0e7871702c60f7c1f083d30d2609cc13a89c305c2273213ac1bb0f9a193c0b1827905c2288c2de8a1706fa288c3a18a4b04ea291213cc64f13fa16f44fd837d0e862814501827589de09f2139c2f90009073e38b81cf02c62bb41ef8272839f1c5c0b183e107a61a4c0e7878d1bdd09ce52c82e7137d077e36881de84d3052c031424b84962bb2132c7c50e2e0fac088c7810221096618783110042350a0fbc3fb058e07da125c9bf05f6297a088c06f15da025c3138035057604447e781790f4a1fac24b84b31f9d06b6576824b092e06b412acff90c4e3fda0d6c4551ff23f547ef805b0359092e24b81171786183c87984550afa122c872424583de0e14047918e80ef091425b926b00ed09264f892db139505de161855081a70aa40bb80d284870c8479141758a4e18645a785bd141d051e53a8a95028e29ea0b0c17502c100be0ba802e847305d444b419782ea065a0d1c175034502c60ba80b0811305d4044418782ea061a11bc17507e108d60ba8748824b05d4092423182ea1c9a111c175054508860ba88f4843f05d43b741c982ea0722106c1750d4908160ba878a82e705d40b941fd82ea11ea0f0c175084d077e0ba8424837f3f0c12290bc81eb0fcc0df40db8c5e036c07a416182c223d20dec0ff03a906be04b803508c603940d781bd1f623f143468575008610c43f2875d0492346c22b8fc6837b03940d78463037a0ccc84141bd90a2025a0d7c09708c614c486388511f9d00d60de8e77006a12547414035835e025c31381170ae206f473b81df1c0e124c2418e7f1cf2176c8b4884310921fbc3bd829f1cf604840728dff006a344a0dece31022e06bc0de8bc283bf077c24b8e7683bf38c40d78097047e045c24e8e8303fe1e848ae848925e639e2071c0450dbe038a0d7c1df03c238c405b8e85067e0394194804b009a06ba0efc4611cee077c71841e188c239dc7188e07040a07f4733823b04160cd474181e11d0907f61028e0708c239dc7188531016e3a0c742820b067e08940728329001a07f472b42058ba2163438b41fd81fa345c1138e4483f70ccc07241df906e399a0e0c32701c906f604b823f1c6106d62a48466835f153472b415b86e60dd457741118aee15c47e74097805202bc04b908b0a6243747e68111218a0aec38b8151844a082a088c483219e00a42318e81012e422c29890dd05163f32014cee1091200a424b90c4805300a408881af01c9044681c8097211614c486e804323521f8c81e90cf022e37d441482e117863f3204bc097022239f204bc097046e125c8628029056e1c5a04bc11106d2093424e8fcd092a43142c18e811dc2045c35787a50ef6121c8678097078504467e68463106e4312018c56b022100a624e90dd0af600a486f815b22be0542014c117035e3f345e1803108b2089401484e1211618f438b81bd04da186a0d7c1171f9a2f0c41b84e10282422a0adc1170936122424e90d7219e45dc86e415199723f32071c0e3235102862c7834e8127013c03181eb01421534901813b027e04f40f781c50382124c23083711a52120c2c78175110614d439d8221046a0544049815902c505462c781750242056c027854d05e208bc42f81b507d50286031813b027e04f40f581c1092605d435983030dfa16242e2806f091a013c090851105e21534106406389260284298838902a2051423080630d5a361c0258497009e14c41fc81c3032b14c415d824082a3065427c806d01420e2429881df09261184231815100c61ab46c380a9092e018421b82ae815302a404c406389f2118c050838b08c2112c0ca83890a6205d40318163035e1e6c41241af8a6206bc3cd8236832b0654050c4f90142118c0aa40a183f6013c050815e83f713e4231876283bf072c27c81de83f31c141ce870c83bf40640ef863d08c6234a0efc1df03eb0e2c1c480ba83bf077c0aa410f8b02043a0f8c285057209cc61b41bf82ba06fa0f3d10322123bcc0f68ff4813f012c04f40778ae2)) (q (ReplayFast.packedGroup 6 0x78c32781d917322d9c1b7807283b3193c2de827d09de2dfa0eaca51142e294c2de8a228347019c278809503de16d40a3808f0286022c1738a3f03c61e345128a1f141a0dbc60a4147811e050c0a382e7034328fc4e789c50b7a271a0a1c1ef0286141a0a2d2fd0721050e01c9186827f06840d1412b843e13a2087c5d1037503660879056817b443c3b690fe80cb018c71980438636396201cc08908d602f40ea8cb309e2196403584970afe0514987817d015e0f4c0a1804b022e042c29d8985002e019406c80f9075217a401c818f06a6010c21840bd83aa32cc2788659028a4c3c1e9813f082a00640259137028611ac29d898503ba005c0328667017a192409582ea83ab051434a814508d607540a1898483ab06ec0c2815b09da012c12083c51021072617a82fb15d9071e0ad8184837b0c9c72f4185944e0614002401f803e47e20c2c2f915b9057e0f3910a82773a5c0c08e0c81f322ac07c88ae81e31bdc2c781c881af026c1dc83fa8183193c326859480cb019c032409587a621fa032c0170319018e008802280871fb43f387a722ba010c62390bb096e3f02021c44f206d004603a800100ca0624021811717860cfc2378421008601d4000846d00ca045c5e1846f0006062419c84290f8208940358717047e219c00892690122320c1ac806301ae0faa021c117012a08940358fc100ea00040328189008611bc0898fbe812b01d4000806b1f8215ec032818908de00447df8eb1022e071c3138fbd090a1cf47db406588da01ac0328075000204ec7e081bd215a32e43f18809022e2f0c025804901e208cc0af9055059e4ca485184d508ba1ec4060406588da012c0788075000215ec032842b0fc6202422b8fb504663e7416781bd1f7101960358075000204ec025808f009206f405581d504c6057c07d8065012a06140dd8cb90fce457432c91b50dae12148f091df054a2e240ce9084830b01ac34b81d3250a1e5c32c409580ea023c008406580ea07540768049015606f4047801100ea000465c87e3101211b407880bd04160254857844d0de24ca485284d508ba1ec4032409580ea000465c87e3101211b40788329209a18b41bb84bf2096135422e87b10129044e31381131bd505960ec8f5282a71bdc21e4047808e166a095c0e702562b8c09741138a9212f2084c0dd00f705fc137839280c707ac025815280bb0f844be400780ba051405b81410f36017414d81c5009a0bbc0a2807b0b1e018c11a8007232d01ee02e804b222a03fc441809f022614c40268145016e122411881d30cb2001c659807b071a08940028109039d044e24d805d809604f408980630b1e196c31b8659083e013c29883f901120aec0b2805c822702dc0258141027a098c2988019011206140af8113057646d432c9285039a03fc2538d77090107764c281dc832f0c640cb425385760222125d269048b0d4412c42418496090454082f51399090617c82f71391085e1a0821684370c84226416b880a0bd4894408d864a00d203dc29b222a465c07f914a807b05ac823401180460044236807a80231224035802300220004214803d259a0a1c10d82ad261e02343e0421b800210a40358d2308561fb43d3821b1f6e42a481980451009086e000842900d6348c21587e3207a008c01e92cd050e086c071882884373e444289036807b031438b401188de008a000c02308de00f4011909b00d642743138fb3047e045c1a6909b08ae11b484880f10b3236fc0088835107e20ec41c81890eb21e9c426915d176e11dc76b80010886135426b90950c3a35ec84c909f0dbe17f415a41ed83a649da0a8c33f0311038e15e80dc807b118c011c0231cd2224471780231cd200f42308984807b008c734803d092e381201ec0231cd2038c73581ed0079038e01184831cd100f62498e6e8047008c0358e72804710a40a88e2f004600d41538bc30676086c73a4023848238bc1228e6f0bf210a40be8e510046038c73a803d130a140a122c42909360542120c429022e38bc7348bc3025e086e01e898482a338142fc8e2f02a239a40dd80dd0e2e0ae4136821b130a082a10dce2f007a39d419f8189001a290406c415182a239a20fbc69502a9074e0dd85d1035a06160c281ba835b023c0dd41ab882e06ea0cec63f02eb0ec41e28a7880e71d140394025804a0f620a7c21f0889022e27a8244807b02dc045401f8b0e00f200ac01f002902d601080b4823b064474d40d9915a0b52034c21300d102a60fa846f009602a423584fe81530e04235804b011214bc036c06b03d601b40ce91bb0152053c08e84d102ea09cc26740a5857207dc0f840898482022438b821b04bd022638b80a508d60224251928a811306ac0448717014a4c3c23588f3163e074c168825301b20552044c46b014a07bc9878b1f0e2e06ac0e9811f0e1e09dc1468019011106ae23580a50e2e07bc99540d980960fb2052c0d908d6029206cc21b08d61d8a052c717091e27dc58f82d104a6055406c81ab022e029403585cf1642066a035c06b00de1c5c298869480d701bc03587c2824f2db40d9405797863d4a014c6391095005e06e81bb0e2e06b41368057015e0ac41568aed0ece005c90b80290936189c37590d8802f1c5c0d68057055a03741368017037605ac093814114824af41be800d04c9049e38b80dd035a) (ReplayFast.packedGroup 6 0x1a6298809f056e049c09e806880eb045c00a8461000208b401a809701ca0cfc3bb844b2195009e00a84610002097c29882530043005401380a1092e0082013c1cb00290086044801508c2000412f825b05560d442989269061e040403a861b0c82139c076862b045207c415c82c508460b0c08b8225222603643d1884d0f4a1dc43c3838b004e185436b8005010e44a404a833f0896008204ac033056a029a043c01508c2000412f8531044a3d9c19f848302bd01d600a84610002097c12d808900ab0d441cd853103e2025415c403f8b1e01d201ec2690719009e1f581eb07f500860009113006603bc086813b03024d44777401b81a2035405c40158002008400a8027000e02dc00d87810672027200dc03d0e2e00f400a8531004e02dc003863d00aa008400081b106220d2c00d81850762044201ec02100aa00542988027016e00044778c8303620222013c01500aa00840138087007a00fc38b80918a620adc13692bd14820e0c006403f800208b411e8034807b00fc0438015004200f438b403f802a14c4010803e810f009c00a853100aa00841128251007e03f402b80190fed015e29882b704da0e0495e403f8afe045c00080d3045a067c82b803501ca1e943f592ee804f009c38b8021002a14c40138031007b012c07e9115007d00c6000822d0f02025c2a58f80804f045c02a802100020894477825b042604d495e83190365005602a802100020054235806b004e1cec5b682b704da00f45d88154804f008400a806b00aa000412b82130422009c8938132804f0cbc0b680fd024e006458f8196802b045c02a80210002097c02b8039261e01ac39d8127004e00548934027830a0004359815b0046009c126833b037d009e0188027237205ec3d9822e80ab015406e407583a64b5202ac117044a01542988021000201d4003857f012209445e1808706763a2c115901a810f045c5e18531000e15fc00080870069024602a80750072000412d814908e501d608b822500aa008403a80b7026901d600080d3022e089402a85310042096c691814920ae1e7c5e1875d00ea0ce418a8f4b1eaa497c7a94075800200d404b90c724be42fa02ac0550042474403592d913ed015606e80210002097c235806b04ae1694048863d0d6a02fc0948075024e0154944409180420cbc07e80ea810f08ac8084057800204ac0c4833910b10106087800c8043069402080910cb2010404380b700ae18f40008383248e0e744458021249a0f9a043c05700eb00040aa4057808202444be40418002021c020811700ae2f0c112812f06a20e6c43d800505da101c17b818480af022402080f500ea02d41c28056816b033421d801680af031400088a7055a14c424d857f00ae05e43d0915d0f4621343d287870002034c5de878f016a1c5406080ed067e043487d903f21ea147c38f40c180663d5478d8f5101821c7a043c0890082021c112812f06a209141e988fc81eb08f402b40878082045c298857f178611ac04380f506a2101c20483d305ad03d6020811700ea2f0c06685310afe0da427683af010e08a4155849b091214343c7800518ee46b40e740498002012203ac04100ea045c5e182250e2e08f407a8118825f08f408cc001044e091c08c4075808214c42bf8057025e069c03a825103760c72097c0410a6215fc02b81790f4a1dc411e800500fe05ba04ac2c303ad021e02b8117045601d680d833f1e29015e0008e19067e3a2a020c04100021b3c11e812e809308f411d80228083083c0a88f9a8003000402080570092001c03a8463028501d608b80951785015e23180010082045c04a8bc3019d012602080010ef20c8a020c04908c600040958147022e025403a8063016e010404b833900ad010608b80951786051c236806b000204ac03a8063008205740c980950c4e2bb40438107049e02dc6918f4f1e2a3d3460388350eb2198c22b8f4a82bb01ac08b809517863d52020c0b71a46000408b809500ea010419c8db90f4a1e7c3f5875d02ba189c5768c07049e1484808415d835e434a0a3c0490002045c04a8463026b2f0c0cf404783a60caa01dc33f08f10006231803b0282045c04a8bc308da057403a8063063600ec035809520da419c000817d205a1774023846f20d5011e3468627008d0006236815d00d611bc000403b82ba01ac08b8095028e059405b803b17861a240d481910326189c41f8839055a1e9c8ae8477026a4c6a01dc06b028e05740b280b71a46045c04a803b20ae1e7c3ae8bc30323348c04a86890352189c5768c07049e1e120b2c117012a106a0a3c15d00ea018c41b814682bb012408b80951786057404881ab0cb10576035800508de0572024c049015505760b286271eaa0cfc0c84001812a01d4000831b20da419c765906b0d1a189c1ad414780ea0a54000414380ea0004196831b20b104ae19681fa82370acc43340a3912a1afc0954095812a028a07ac5310495025611f846f000613c411280750e2e037411d809500c5033e067833909e5033e12180e4812b05041be8cb324b609643b085a10f31022e92d84aa80e712ac0f780dd09e2025404785b502860664047814303de16d4045809509e2019c0a381e303460754068807318022e845fb8b8502ba0c041b780ce80e7078c0398b9f17ea2e0c0ae835f023603d43e840738a3e))) (q (q (ReplayFast.packedGroup 6 0x1c021804f17860082021c00915da045c3138076807b002400a803d110e13c40c683d315de199c3d58015000200ec6b980e71cc100f600480ba8053125c0048029000e00e4090809315de00f444384830926112c6f68f8f0c62057a01ec2b900520024021826d027a04c414b809300960064412838d007a09ac161805f0f8d00f60048093000e0054475849323e900a6230800100860114249858f0052026401e88871b6100f615c827104de09b40048015104a074c37786f7071a088c135820c8053163c15c8271001200541348c1700ba088c01486f706ae00f2022c015013a1e62021c00901b9008600a8001016e15fc0b380e100b601d200dcc7922d2394a005c2bd11f100261128001022e002412f846100162f0c00d83210991006e00a9059065a4122005c0010012097c2308117044a006c0f48021001605f45e1800b08c200540008059008a010c0114059802a427418d906c808b118401b81170afa415c3ce87ef008a0c6c818849b09124264849923309f613f49989094808b045c01b857d20ae1e943b88461002a4d4422a906480171184022831b0d9e000452180151cb241b47658bb700161e92022c5870002043c0cd400b8ef61dc40058eca80430004004825f044a118408b8bc3012a005414790488037045c00a8bc301f100261128015000214c4004801b0062118405b82510042037c046857f04ba05e40228059041100c600a8459012e001c010401b8a62045c112801b0062001c03f806900ed01fe00a80010cf501a6298801b0062001c2bf8117044a00dc82b87a50fd6214c0348031000e006c0048531044a013424d8015022e15fc43a807f03b601d203fc03720ae1e848ae879d207a05f4244880d0bfe103c17386df21d220a481f40698a62006c0188007022e089403480779786005443c40698062089400d8007002a0004034816704163802034c225022e14c400d8031000e15fc5e180011486415c3d2877b0ee201a4005c0e7001501d622a879480d3005443e404f9786013600a906b065243e2018c01b0a62005400080310012045c1128015178606a2018c0b7162212c41f18d208037125c1c2808908c2006c027800104b6009e01a8bbc8037125c298800908c200c4013801a806300546e5402788c200fc00a828b09061eea00dc015110900261c28531022e089400a80090036009c00388d0804f045c00a8001060a033c01880d3008e07fc015879f0c4e1d74013401b892e006a023c321038100ae00a906106723caa013c545181201da00dc195001300042d9825b022e089400a80a10012006c00380270cf6027c062804d02fa012c2d98531000e164408b8015006e12dc3d287710fd626249a887950d6e16bc2248071091204f40f080fb0056053c0f9815907d5009e044801b0b6602840048019000211cc12d80350209006e0048531022e089404381170002034c23b879f0eba1e943f5801513121a2431381b517a9002624b801b0242013c00380010b66096c2bb8531022e089400a80270652011c70082e9023a3a440048627032603dc3ce87a10f3e0ae401a87b922ba1d748b48e8f26c20e3c1838347269236fc1b340478112006c08b80270652013c00380010b66096c01a8047000216cc2bb8531022e041405e4047896e1e7c3ae87a122ba15dc3138dd317a9009e04485310142006c0038047009e00042d9825b006a009a023c015089a000470082f30f7e398a01ac53105720b0c074813d00bd009e08b807f096d006e04484970142029c2c780010b66096c29882b900360854162826d02ee02cc31b91b5013206da00dc117044a000488984770f3e1d743d0915d0f3a1ee413080a1014e011c2d9825b0aee14c400d8327006a01a403a862722d218d407b8e1d26c20e3c1838347269236fc0134035822e0894000911308ee1e7c3ae85b3006a000408240358aee1db429880b51eb1006e25583f7022e0894000911308ee1e848ae87a50ef616cc12d8207002a02e403480351c06166c00d8bcd0bae1764160868b0d02074205cc117044a0004889847700ff1e943b885b3022e089400a8001020a1ddc03f8ecc816b189c0f28bd4814f15dc2988015000200ec25884111a4200cc3d481788143022411280a1022e00e40538c870002034c23b87a122ba1e943f585770a6202d415680b9064e10c400a86890ed23c6a05cc00101a615dc21880150d121da481640b5822e000401c80d308ee1e943f580b5064e02e4043cbc3010d02e62bb81170eda214c01c84531e9502d608b80010072034c23b87a50fd615dc05a8431010d02d608b80010072034c23b87a50ef62f0c00a82831e46040c83440a7802a106a050c039000216cc12d8531044a125c04e8c17042e07b204ec1170002444c23b87a122ba005401d84b10066189c1948e9f06b6193c300409586360c9c0c44087802a00040614075802a000470f83271cb901a600a80011b9900fe00a80011b6500d600a8001037a3882018c015000200d419c83211c25009e00a80011c360c9c72d4021802a0cec10d40158062008400a84610002009c4c288f30e2e2e7400b4027802a125c00a803f002a072c01880270e2e008420384090a6200041e9834b014900c6010801508c20004370402780d6005423081cb0061008605d8021002a1184000825f04b6009c034803f00e9) (ReplayFast.packedGroup 6 0x2bc02b8187011a060c00480530892021a005c0e3000604f41c6806f000e00040c2858d056e00e405b80911192002c096816a8017008c01f80f2800f000c0258001021e01fc001813d0262000400385cf04a2006401c8369014e024c056818707d6060c22a8083005e03ec07f8d770035001e071800700060e340c2801906d2029c0d281250e56019404c81cd0025001e07180030002007c1f5838d030a00641b4806f016a008c062823700261c52001c00301520002001c00108d6000405d8003016e0c8c128806f0b1a173c2e88369070248c48dd918300fe02bc05f806b00ca0884187868f004a02040054003800211ac00080b701760894128806f0b9e17441b48381246246ec001918300fe024c032805b04421c74156802b01660c3c0fc85230035000e23080d30afe348458884310fda1dcc03e8455010d0006007804b000213c40038017002200040f78625011e4c3c20a83d30e360074001922f15de22341a985e906de1e3455e4017801e0504003c001000e0e2412f800700020e2400b4007800e097c0038017801e00e400081ef0ec6461c0ab811f003208e4039807a800f00041c2800f00de0064003800106fa32cc4418657002e000c5768ab10041005e007803900de21ec2d188a8801f005c0168001011e003a016c017000200b49878017000201740aa402d802e00049878001002e0f4c0f78d5101ad005e00080670002005c013c38501c5005e0008385002d008601686270041005e000808b004e32cc3d58323007a005a013c00107c206ec32c808b00de0a1c1be8043019603140fe84970b2200d40a6808508ae028c0028687004e011617c8404806b0df40dd80d3000a1a1c17c80170069010e00083e103761964204840700de029425887990c4e001201ec24500050006000803d035a097c0dd403d83ea000600083691f46071a01ac7991622044c258402780ea001200dc78f002629fc5d38bad174a062c5c3400b8d0e001417d84c6800301bc00d80010176009c22f80cd0015009e1c0808f0a5e012c036401b80c6004401b80471002097c2a540018176023c12d8207070201bc03f8001056e02fc130801a8003000405d808f08be01bc03f81390296002c0dc838104b60ab424d84890196089402180450e2a009c00281cf024605cc906402792fa1d541f5850f0b22077c058400b80de14ec27a8381011e096c03080550682002c0a9897c80172c44258879902e23482000c0bb0702023c000802700de0adc12d8497001602fc13082070037067401e8175000a025c313801a804f02ec0008381011e096c03782ad0936122406280cb092e07f43cd9209001601c40138007027a017c07f859100b20582013d231237604dc08384c5000a004c8d6827e800302ec1c0808f04b601bc03082b904c20004239800b007600ac01380190069009e1d7820723760144038803d00270ebc3c7800518ee2a9c17d8517019244a426283b2800302ec047825b0002006401340018176023c12d80610702004c1ed806f057209841d78207000200f653f8b69175a2e1c18081452629004e037807f016500060378013075e0ae4143878f00fe001463b8aa7007a0bec00080c9225228f412481810d8e03c404f4013816601dc0508013013900d601a84aa817f06c42554091812212aa02bc0570955028e05184aa80e70af403940bd827e12aa03dc07b095502e615e8162816b070c255402f805e12aa059c825095502be6af84aa800300046ab40ad818e12aa053c17f0955028615e8168813f0004056409d857a186204cc7c70955025615e84a281271afc2554083810612aa043c0011c7501fe15e8bbc80ef0af45a54075800234ba035c551095501a65b584aa80cb0b44255405b859612aa02cc2c90955013e0008f8c809b00047da404980023eca023c0011f7d011610984aa80870854255403f858612aa01ec271095500ee13784aa806f00047e0403380023e2a018c0011ef500b60009000805709b425540298cbe12aa011c219095500860008ffe803700047e740158002008c7da82cd1f65002600080df022a1422000c06b0012006c02480210072000400c87170052031411c81850392045c0158bc308c20054032924f00b100ae004801b0092008401c801903761c5c08b80010056348c01480c5047206140e480090002056c6f180228057125c014c0090036008401c801901ba1c5c00082b904de08e405d402180360004004804902aa00542358aed0236189c06d401b80121c5c00a80010042006c0148007047a023200dc021022e002400a80010052042c0038203040203740dd823d044e08fc1e8802d07460d5400f846104ce059c21887e722ba00ac06280cd055a00c41e9818d015e08f400481bb0406045c000848900360be40d08a3f031e213a018c23d0406002400a8001030a0fac17b86d30902006a015c01905720b0c10e8657104900a60108029016e08f411f803e80530054000823d1ae5008601082bb00122bb408b80150052001c5e1849701bd00a600a8305008e02dc015862700610086004802108760ab40668029022e005401980070afe01fc01b90570f4a1dc401d8bc326a201d201dc1171786010c026403380661eac0198009002a00041f5897d237648c41d687250e1e0372019c009002a00ec0dd8ab1006500860148117007a)) (q (ReplayFast.packedGroup 3 0x22cc2bd885308aa1fb402680150ee6089403c818480070004237800309e2000c00080b7000e00e400c80ab00121634464829b009644540e280ff08260e1438d8005237e0114894400980060f4c1f0837d070a001434382f915de2b0457885bd159d001e0038001016e0c8c0018385001a038c0458a56800f00042358003080e00042308007018a229c102400780021184001806f00a20ae4203802700760812001c00108de0004087806f0006001c00080b708c2002c1288009044a06942bf808d01be214c6b388c30fce0b9c01980310542013a004c00100161724128822500de000c0038b6d003200e423080b70afe) (q (ReplayFast.packedGroup 2 0xe40028001008200248c38ae28013001c00c8039000602e400281ef031a1d8c8dc8239082a01a40844007800607dc0018001008200140f7834b0772175404d4005800600140088001021e023c0e340058002000c087806f000a071c2e7800700fe02f2003c0010006043c037836b000b118403180370092) (ReplayFast.packedGroup 1 0x89000211bc00380010006043c1898004800f00240018257000e001400480190072000c000923d012a00a411c4009800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30804 : (runProg 6 (evenMask 217) (s30804,get4 s30804 0) p30804).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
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
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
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
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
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
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6169 := (m.poolC false [17, 18] [30] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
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
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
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
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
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
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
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
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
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
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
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
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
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
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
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
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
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
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h42 h76 h82 h88 h90 h100 h102 h104 h106
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s30804 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3680,(R Z7292 u82 82),(R u1 Z3 1)⟩,⟨(R u26 Z878 26),(R (R (R Z4806 u42 42) u72 72) u106 106),(R u26 Z878 26),(R u26 Z878 26)⟩,⟨Z1606,(R Z5872 u120 120),Z1606,Z1606⟩,⟨(R Z2777 u38 38),(R Z6714 u82 82),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R (R Z167 u12 12) u36 36),Z3885,Z7632,(R (R Z167 u12 12) u36 36)⟩,⟨Z1072,(R Z5145 u120 120),Z1072,Z1072⟩,⟨(R Z1923 u103 103),(R Z6104 u82 82),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨Z3079,Z6836,Z3079,Z3079⟩⟩,⟨⟨(R u65 Z446 65),Z4264,Z7808,(R u65 Z446 65)⟩,⟨(R u26 Z1236 26),(R Z5310 u120 120),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2302,Z6260,Z2302,Z2302⟩,⟨Z3222,(R Z7041 u82 82),Z3222,Z3222⟩⟩,⟨⟨Z689,(R (R Z4653 u42 42) u106 106),Z689,Z689⟩,⟨(R u76 Z1428 76),(R (R Z5647 u112 112) u120 120),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u49 Z2550 49),Z6512,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3412,(R Z7180 u82 82),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3759,Z7389,(R u65 Z25 65)⟩,⟨Z967,(R (R Z4845 u72 72) u112 112),Z967,Z967⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5966,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 Z2850 127),Z6743,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4024 u42 42) u72 72) u106 106),Z7655,(R u65 Z227 65)⟩,⟨(R u24 Z1091 24),Z5202,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R u102 Z1968 102),Z6152,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z3109,Z6889,Z3109,Z3109⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4340 u103 103),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u26 Z1293 26),Z5371,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R (R Z2373 u38 38) u42 42),Z6312,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u127 Z3252 127),Z7096,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z714,(R Z4698 u120 120),Z714,Z714⟩,⟨Z1490,(R Z5706 u120 120),Z1490,Z1490⟩,⟨(R u113 Z2622 113),Z6556,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3491,(R Z7217 u82 82),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3808,Z7479,(R u1 Z43 1)⟩,⟨Z984,(R Z4889 u72 72),Z984,Z984⟩,⟨(R Z1788 u36 36),Z6016,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2953 113),Z6766,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z281,Z4142,Z7692,Z281⟩,⟨Z1155,(R (R Z5240 u42 42) u106 106),Z1155,Z1155⟩,⟨(R Z2108 u42 42),(R Z6186 u82 82),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3140 63),Z6929,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u76 Z605 76),Z4462,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u26 Z1309 26),(R (R Z5447 u42 42) u106 106),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R Z2478 u40 40),Z6416,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3268 63),Z7123,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4752 u72 72),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1510,(R (R (R Z5817 u42 42) u103 103) u106 106),Z1510,Z1510⟩,⟨(R Z2672 u36 36),Z6600,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3572,(R Z7236 u82 82),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3861,Z7586,(R u65 Z115 65)⟩,⟨Z1023,(R (R Z5066 u42 42) u106 106),Z1023,Z1023⟩,⟨(R u104 (R u100 Z1856 100) 104),Z6054,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨Z3018,Z6815,Z3018,Z3018⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4202,Z7732,(R (R Z349 u72 72) u103 103)⟩,⟨(R u24 Z1189 24),(R Z5265 u120 120),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2214,(R Z6222 u82 82),Z2214,Z2214⟩,⟨Z3195,Z6989,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z630 15),Z4530,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1389,(R Z5505 u112 112),Z1389,Z1389⟩,⟨(R u113 Z2531 113),Z6456,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3324,Z7151,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4780 u72 72) u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1541,(R (R (R (R Z5847 u42 42) u106 106) u112 112) u120 120),Z1541,Z1541⟩,⟨(R u49 Z2717 49),Z6672,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3620,(R Z7262 u82 82),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3697,Z7332,(R u1 Z7 1)⟩,⟨Z922,(R Z4811 u72 72),Z922,Z922⟩,⟨Z1645,Z5910,Z1645,Z1645⟩,⟨Z2788,Z6721,Z2788,Z2788⟩⟩,⟨⟨(R u76 Z181 76),(R Z3982 u72 72),Z7639,(R u76 Z181 76)⟩,⟨(R u24 Z1077 24),(R (R (R Z5174 u42 42) u106 106) u112 112),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6112,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z3087,Z6844,Z3087,Z3087⟩⟩,⟨⟨Z455,(R Z4284 u103 103),Z7845,Z455⟩,⟨Z1273,Z5315,Z1273,Z1273⟩,⟨Z2313,Z6280,Z2313,Z2313⟩,⟨Z3226,(R Z7045 u82 82),Z3226,Z3226⟩⟩,⟨⟨Z693,(R (R (R Z4661 u42 42) u106 106) u120 120),Z693,Z693⟩,⟨(R u76 Z1439 76),Z5657,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u113 Z2570 113),Z6524,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3420,(R Z7185 u82 82),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3763,Z7396,(R u65 Z30 65)⟩,⟨Z972,(R Z4853 u72 72),Z972,Z972⟩,⟨Z1712,Z5980,Z1712,Z1712⟩,⟨(R Z2880 u40 40),Z6747,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4036 u72 72) u112 112),Z7664,(R u65 Z238 65)⟩,⟨Z1095,Z5206,Z1095,Z1095⟩,⟨Z1989,Z6162,Z1989,Z1989⟩,⟨Z3113,Z6900,Z3113,Z3113⟩⟩,⟨⟨(R u79 Z555 79),(R Z4356 u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u26 Z1297 26),(R (R (R Z5399 u42 42) u106 106) u112 112),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u102 Z2394 102),Z6336,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3256 127),Z7104,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z718,(R (R Z4712 u112 112) u120 120),Z718,Z718⟩,⟨Z1496,(R (R (R Z5734 u42 42) u106 106) u112 112),Z1496,Z1496⟩,⟨(R u113 Z2633 113),Z6564,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3498,(R Z7223 u82 82),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3816,Z7568,(R u65 Z63 65)⟩,⟨(R u24 Z988 24),(R (R Z4894 u72 72) u112 112),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R Z1817 u103 103),Z6024,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2961,Z6774,Z2961,Z2961⟩⟩,⟨⟨(R u102 Z291 102),Z4168,Z7696,(R u102 Z291 102)⟩,⟨Z1174,Z5245,Z1174,Z1174⟩,⟨Z2128,(R Z6194 u82 82),Z2128,Z2128⟩,⟨(R u127 Z3154 127),Z6959,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u76 Z609 76),(R Z4484 u103 103),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1343,Z5458,Z1343,Z1343⟩,⟨(R u49 Z2514 49),Z6432,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3272 63),Z7127,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4757 u72 72),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1516,(R (R (R Z5822 u42 42) u103 103) u106 106),Z1516,Z1516⟩,⟨(R u100 Z2683 100),Z6616,(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3579,(R Z7243 u82 82),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3868,Z7593,(R u65 Z126 65)⟩,⟨Z1046,Z5072,Z1046,Z1046⟩,⟨(R u100 Z1860 100),Z6064,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u127 Z3045 127),Z6819,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u24 Z367 24),Z4210,Z7747,(R u24 Z367 24)⟩,⟨(R u24 Z1193 24),(R (R Z5293 u42 42) u106 106),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2240,(R Z6230 u82 82),Z2240,Z2240⟩,⟨Z3200,Z6998,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z647 79),Z4546,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1394,(R (R Z5601 u42 42) u106 106),Z1394,Z1394⟩,⟨(R u113 Z2535 113),Z6476,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3351,Z7165,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z768 15),(R Z4784 u72 72),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1548 u90 90),(R (R (R Z5851 u42 42) u106 106) u120 120),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u113 Z2731 113),Z6688,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3637,(R Z7271 u82 82),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3719,Z7343,(R u1 Z15 1)⟩,⟨Z948,(R (R (R Z4831 u42 42) u72 72) u106 106),Z948,Z948⟩,⟨Z1655,Z5930,Z1655,Z1655⟩,⟨(R u102 Z2799 102),Z6732,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨Z194,(R Z3992 u72 72),Z7643,Z194⟩,⟨Z1081,(R Z5180 u120 120),Z1081,Z1081⟩,⟨(R u102 Z1960 102),Z6124,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z3093,Z6873,Z3093,Z3093⟩⟩,⟨⟨(R u76 Z496 76),(R Z4298 u112 112),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R Z1283 u90 90),Z5341,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2344,Z6288,Z2344,Z2344⟩,⟨(R u63 Z3232 63),(R Z7052 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z702,(R (R Z4669 u42 42) u106 106),Z702,Z702⟩,⟨Z1468,(R (R (R Z5689 u42 42) u106 106) u112 112),Z1468,Z1468⟩,⟨(R Z2593 u82 82),Z6532,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3458,(R Z7190 u82 82),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z35,Z3773,Z7424,Z35⟩,⟨(R u24 Z976 24),(R Z4858 u72 72),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R (R Z1736 u36 36) u42 42),Z5988,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u49 Z2926 49),(R Z6753 u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z250,(R Z4044 u72 72),Z7678,Z250⟩,⟨Z1112,Z5211,Z1112,Z1112⟩,⟨(R Z2002 u40 40),(R Z6169 u82 82),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3120,(R Z6905 u82 82),Z3120,Z3120⟩⟩,⟨⟨(R u76 Z594 76),Z4424,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u26 Z1301 26),(R Z5408 u112 112),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6348,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3260 127),Z7108,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z722,(R Z4720 u112 112),Z722,Z722⟩,⟨(R u26 Z1501 26),Z5738,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨Z2645,Z6572,Z2645,Z2645⟩,⟨Z3524,(R Z7227 u82 82),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3829,Z7574,(R Z87 u82 82)⟩,⟨Z1005,(R (R Z4901 u72 72) u120 120),Z1005,Z1005⟩,⟨(R u100 Z1848 100),Z6032,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2986 u42 42),Z6781,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4180 u120 120),Z7724,(R u15 Z308 15)⟩,⟨(R Z1180 u88 88),Z5252,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2134 u106 106),(R Z6202 u82 82),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3165 127),Z6968,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u76 Z613 76),(R Z4498 u112 112),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1369,Z5463,Z1369,Z1369⟩,⟨(R u49 Z2520 49),Z6440,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3294 127),Z7133,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4767 u72 72),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1520,(R (R (R Z5839 u42 42) u106 106) u112 112),Z1520,Z1520⟩,⟨(R u100 Z2693 100),Z6624,(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3595,(R Z7247 u82 82),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3876,Z7604,(R u65 Z130 65)⟩,⟨Z1053,(R (R Z5095 u42 42) u106 106),Z1053,Z1053⟩,⟨(R u100 Z1864 100),Z6084,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u127 Z3056 127),Z6826,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4238 u112 112),Z7763,(R u1 Z415 1)⟩,⟨(R u24 Z1197 24),(R (R Z5297 u42 42) u106 106),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨(R (R (R Z2264 u12 12) u36 36) u42 42),Z6244,(R (R (R Z2264 u12 12) u36 36) u42 42),(R (R (R Z2264 u12 12) u36 36) u42 42)⟩,⟨Z3212,Z7029,Z3212,Z3212⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4636 u103 103) u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1401,(R (R Z5632 u42 42) u106 106),Z1401,Z1401⟩,⟨(R u49 Z2542 49),Z6488,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3357,Z7170,Z3357,Z3357⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z4792 u42 42) u72 72) u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5857 u112 112) u120 120),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2743 113),Z6698,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3647,(R Z7284 u82 82),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3730,Z7359,(R u65 Z21 65)⟩,⟨Z960,(R Z4836 u72 72),Z960,Z960⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5956,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 Z2815 63),Z6738,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4006 u72 72),Z7648,(R u1 Z213 1)⟩,⟨(R u24 Z1087 24),Z5195,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z6132,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨Z3100,Z6882,Z3100,Z3100⟩⟩,⟨⟨(R u15 Z525 15),Z4308,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u26 Z1289 26),(R (R Z5356 u42 42) u106 106),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2351,Z6300,Z2351,Z2351⟩,⟨(R u127 Z3248 127),Z7069,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z707,(R Z4684 u120 120),Z707,Z707⟩,⟨Z1478,(R Z5695 u120 120),Z1478,Z1478⟩,⟨(R u49 Z2597 49),Z6540,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3465,(R Z7200 u82 82),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3795,Z7441,(R u1 Z39 1)⟩,⟨Z980,(R (R (R (R Z4885 u42 42) u72 72) u106 106) u112 112),Z980,Z980⟩,⟨Z1765,Z5996,Z1765,Z1765⟩,⟨(R u113 Z2943 113),(R Z6760 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z270 u38 38),Z4124,Z7684,(R Z270 u38 38)⟩,⟨(R (R Z1125 u82 82) u88 88),Z5220,(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2102,(R Z6174 u82 82),Z2102,Z2102⟩,⟨Z3124,(R Z6913 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u76 Z601 76),(R Z4454 u112 112),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u26 Z1305 26),Z5432,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6408,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3264,Z7116,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z731 15),(R Z4728 u120 120),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u26 Z1505 26),(R Z5743 u112 112),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R Z2668 u36 36),Z6590,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3553,(R Z7232 u82 82),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3848,Z7578,(R u1 Z91 1)⟩,⟨(R (R Z1018 u82 82) u88 88),Z5058,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u100 Z1852 100),Z6040,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R (R Z3014 u90 90) u106 106),Z6808,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z318 15),Z4188,Z7728,(R u15 Z318 15)⟩,⟨(R u24 Z1185 24),Z5256,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2192,(R Z6214 u82 82),Z2192,Z2192⟩,⟨Z3182,Z6977,Z3182,Z3182⟩⟩,⟨⟨(R u76 Z617 76),Z4508,(R u76 Z617 76),(R u76 Z617 76)⟩,⟨Z1381,(R (R Z5493 u42 42) u106 106),Z1381,Z1381⟩,⟨(R u113 Z2527 113),Z6448,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3318,Z7143,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z755 79),(R Z4772 u72 72),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1534,(R (R (R Z5843 u42 42) u106 106) u112 112),Z1534,Z1534⟩,⟨(R u49 Z2705 49),Z6662,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3615,(R Z7255 u82 82),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3881,Z7627,(R (R Z163 u12 12) u36 36)⟩,⟨Z1064,(R (R Z5131 u42 42) u106 106),Z1064,Z1064⟩,⟨(R Z1893 u38 38),Z6094,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z3063 127),Z6831,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4246,Z7767,(R u65 Z434 65)⟩,⟨(R u24 Z1201 24),Z5306,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R u100 (R u76 Z2288 76) 100),Z6252,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨Z3218,Z7036,Z3218,Z3218⟩⟩,⟨⟨Z671,(R (R Z4649 u42 42) u106 106),Z671,Z671⟩,⟨Z1412,(R (R Z5636 u42 42) u106 106),Z1412,Z1412⟩,⟨(R u49 Z2546 49),Z6496,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3375,(R Z7176 u82 82),Z3375,Z3375⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4797 u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5863 u112 112) u120 120),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2753,Z6706,Z2753,Z2753⟩,⟨Z3665,(R Z7288 u82 82),Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3684,Z7320,(R u1 Z4 1)⟩,⟨(R u26 Z879 26),(R Z4807 u72 72),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u24 Z1617 24),(R Z5886 u82 82),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R Z2778 u38 38),Z6718,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u76 Z175 76),Z3886,Z7633,(R u76 Z175 76)⟩,⟨Z1074,Z5147,Z1074,Z1074⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6106,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z3082,Z6837,Z3082,Z3082⟩⟩,⟨⟨(R u65 Z449 65),Z4266,Z7811,(R u65 Z449 65)⟩,⟨(R u26 Z1238 26),(R Z5311 u120 120),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2303,Z6264,Z2303,Z2303⟩,⟨Z3223,(R Z7042 u82 82),Z3223,Z3223⟩⟩,⟨⟨Z690,(R (R Z4656 u42 42) u106 106),Z690,Z690⟩,⟨(R u76 Z1430 76),(R Z5650 u120 120),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u49 Z2551 49),Z6516,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3415,(R Z7182 u82 82),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3760,Z7392,(R u65 Z27 65)⟩,⟨Z969,(R (R Z4846 u72 72) u120 120),Z969,Z969⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5968,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2855 u103 103) u120 120),Z6744,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4028 u72 72),Z7658,(R u65 Z232 65)⟩,⟨(R u24 Z1092 24),Z5203,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R u102 Z1969 102),Z6156,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z3110,Z6890,Z3110,Z3110⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z4342 u42 42) u106 106),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u26 Z1294 26),(R (R Z5394 u103 103) u120 120),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u102 Z2382 102),Z6314,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3253 127),Z7097,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z715,(R Z4700 u120 120),Z715,Z715⟩,⟨Z1491,(R Z5726 u103 103),Z1491,Z1491⟩,⟨(R u113 Z2623 113),Z6558,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3493,(R Z7218 u82 82),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3810,Z7482,(R u1 Z44 1)⟩,⟨Z985,(R (R Z4890 u72 72) u112 112),Z985,Z985⟩,⟨(R Z1789 u36 36),Z6018,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2955 113),Z6767,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u102 Z282 102),Z4144,Z7693,(R u102 Z282 102)⟩,⟨Z1167,Z5241,Z1167,Z1167⟩,⟨Z2121,(R Z6188 u82 82),Z2121,Z2121⟩,⟨(R u127 Z3151 127),Z6935,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u76 Z606 76),Z4464,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u26 Z1310 26),(R Z5450 u112 112),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R Z2479 u40 40),Z6418,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3269 63),Z7124,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4753 u72 72),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u26 Z1511 26),(R (R (R Z5818 u42 42) u103 103) u106 106),(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R Z2673 u36 36),Z6608,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3574,(R Z7237 u82 82),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3863,Z7587,(R u65 Z116 65)⟩,⟨Z1025,Z5067,Z1025,Z1025⟩,⟨(R u104 (R u100 Z1857 100) 104),Z6056,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u63 Z3024 63),Z6816,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z354,Z4204,Z7736,Z354⟩,⟨(R u24 Z1190 24),Z5266,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2236,(R Z6224 u82 82),Z2236,Z2236⟩,⟨Z3196,Z6990,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z634 15),(R Z4538 u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1390,(R Z5506 u120 120),Z1390,Z1390⟩,⟨(R u113 Z2532 113),Z6460,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3325,Z7158,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4781 u72 72) u120 120),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1542,(R (R (R Z5848 u42 42) u106 106) u112 112),Z1542,Z1542⟩,⟨(R u49 Z2719 49),Z6676,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3632,(R Z7264 u82 82),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3701,Z7340,(R u1 Z8 1)⟩,⟨Z938,(R Z4812 u72 72),Z938,Z938⟩,⟨Z1651,Z5914,Z1651,Z1651⟩,⟨(R u102 Z2789 102),Z6727,(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),(R Z3984 u72 72),Z7640,(R u100 (R u76 Z182 76) 100)⟩,⟨(R u24 Z1078 24),(R (R (R Z5175 u42 42) u106 106) u120 120),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R u102 Z1956 102),Z6118,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z3088,Z6847,Z3088,Z3088⟩⟩,⟨⟨Z459,(R (R Z4288 u42 42) u106 106),Z7848,Z459⟩,⟨Z1274,Z5316,Z1274,Z1274⟩,⟨Z2339,Z6282,Z2339,Z2339⟩,⟨Z3227,(R Z7048 u82 82),Z3227,Z3227⟩⟩,⟨⟨Z694,(R (R (R Z4664 u42 42) u106 106) u120 120),Z694,Z694⟩,⟨(R u76 Z1440 76),(R Z5660 u120 120),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R u113 Z2572 113),Z6526,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3451,(R Z7186 u82 82),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3764,Z7412,(R u65 Z31 65)⟩,⟨Z973,(R (R Z4855 u72 72) u112 112),Z973,Z973⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z5982,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨Z2912,(R Z6748 u82 82),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4038 u72 72) u120 120),Z7673,(R u65 Z239 65)⟩,⟨Z1096,Z5207,Z1096,Z1096⟩,⟨Z1990,Z6164,Z1990,Z1990⟩,⟨Z3115,(R Z6901 u82 82),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z556 79),(R Z4360 u120 120),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u26 Z1298 26),(R (R (R Z5400 u42 42) u106 106) u120 120),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R (R Z2397 u106 106) u112 112),Z6338,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u127 Z3257 127),Z7105,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z719,(R Z4714 u112 112),Z719,Z719⟩,⟨Z1497,(R (R (R Z5735 u42 42) u106 106) u120 120),Z1497,Z1497⟩,⟨(R u113 Z2634 113),Z6566,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3500,(R Z7224 u82 82),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3817,Z7569,(R u65 Z65 65)⟩,⟨(R u24 Z989 24),(R (R (R Z4898 u72 72) u112 112) u120 120),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z6026,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨Z2965,Z6775,Z2965,Z2965⟩⟩,⟨⟨(R u102 Z292 102),Z4172,Z7704,(R u102 Z292 102)⟩,⟨(R Z1176 u88 88),Z5246,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2130 u106 106),(R Z6196 u82 82),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3162 127),Z6961,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u76 Z610 76),(R (R Z4488 u42 42) u106 106),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1362,(R Z5460 u112 112),Z1362,Z1362⟩,⟨(R u49 Z2515 49),Z6434,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3273 63),Z7128,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z4761 u42 42) u72 72) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u26 Z1517 26),(R (R Z5824 u103 103) u112 112),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u100 Z2687 100),Z6618,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3589,(R Z7244 u82 82),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3873,Z7594,(R u65 Z127 65)⟩,⟨Z1048,(R (R Z5081 u42 42) u106 106),Z1048,Z1048⟩,⟨(R u104 (R u100 Z1861 100) 104),Z6068,(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨(R u127 Z3049 127),Z6821,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z375 u40 40),Z4212,Z7759,(R Z375 u40 40)⟩,⟨(R u24 Z1194 24),(R (R (R Z5294 u42 42) u106 106) u112 112),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2241,(R Z6232 u82 82),Z2241,Z2241⟩,⟨Z3201,Z6999,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z648 79),Z4550,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u26 Z1395 26),Z5602,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u113 Z2537 113),Z6480,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3352,Z7166,Z3352,Z3352⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4786 u72 72),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1549 u90 90),(R (R Z5852 u42 42) u106 106),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2733 113),Z6690,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3639,(R Z7278 u82 82),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3722,Z7349,(R u1 Z18 1)⟩,⟨Z949,(R Z4832 u72 72),Z949,Z949⟩,⟨(R Z1656 u88 88),Z5934,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R Z2801 u120 120),Z6735,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R u1 Z199 1),(R Z3998 u72 72),Z7644,(R u1 Z199 1)⟩,⟨Z1082,(R Z5190 u120 120),Z1082,Z1082⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6126,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z3094,Z6875,Z3094,Z3094⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4300 u112 112),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R Z1285 u90 90),(R Z5349 u120 120),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2345,Z6290,Z2345,Z2345⟩,⟨(R u63 Z3237 63),Z7057,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z703,(R (R Z4672 u42 42) u106 106),Z703,Z703⟩,⟨Z1469,(R (R (R Z5690 u42 42) u106 106) u120 120),Z1469,Z1469⟩,⟨Z2594,Z6534,Z2594,Z2594⟩,⟨Z3460,(R Z7191 u82 82),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3774,Z7426,(R u1 Z36 1)⟩,⟨(R u24 Z977 24),(R (R Z4877 u72 72) u103 103),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R (R Z1737 u38 38) u42 42),Z5990,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u49 Z2929 49),(R Z6754 u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z261,(R Z4046 u72 72),Z7679,Z261⟩,⟨Z1122,(R (R Z5215 u42 42) u106 106),Z1122,Z1122⟩,⟨Z2083,(R Z6170 u82 82),Z2083,Z2083⟩,⟨Z3121,(R Z6906 u82 82),Z3121,Z3121⟩⟩,⟨⟨(R u76 Z595 76),Z4426,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u26 Z1302 26),(R (R Z5412 u112 112) u120 120),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6402,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3261 127),Z7109,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z723,(R Z4722 u120 120),Z723,Z723⟩,⟨Z1502,(R Z5739 u112 112),Z1502,Z1502⟩,⟨Z2647,Z6580,Z2647,Z2647⟩,⟨Z3525,(R Z7228 u82 82),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z88,Z3830,Z7575,Z88⟩,⟨Z1006,(R (R Z4902 u72 72) u120 120),Z1006,Z1006⟩,⟨(R u104 (R u100 Z1849 100) 104),(R Z6034 u82 82),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨Z2992,Z6785,Z2992,Z2992⟩⟩,⟨⟨(R u15 Z309 15),Z4182,Z7725,(R u15 Z309 15)⟩,⟨Z1181,Z5253,Z1181,Z1181⟩,⟨Z2135,(R Z6204 u82 82),Z2135,Z2135⟩,⟨(R u127 Z3166 127),Z6970,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u76 Z614 76),(R Z4500 u112 112),(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1371,(R (R Z5489 u42 42) u106 106),Z1371,Z1371⟩,⟨(R u49 Z2524 49),Z6442,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3297 127),Z7134,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4768 u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1528,(R (R (R Z5840 u42 42) u106 106) u120 120),Z1528,Z1528⟩,⟨(R Z2695 u120 120),Z6628,(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3596,(R Z7252 u82 82),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z139,Z3878,Z7609,Z139⟩,⟨Z1057,(R Z5099 u120 120),Z1057,Z1057⟩,⟨(R u100 Z1868 100),Z6088,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u127 Z3057 127),Z6827,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4240 u112 112),Z7764,(R u1 Z421 1)⟩,⟨(R u24 Z1198 24),(R Z5300 u120 120),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R (R (R Z2266 u12 12) u36 36) u42 42),Z6246,(R (R (R Z2266 u12 12) u36 36) u42 42),(R (R (R Z2266 u12 12) u36 36) u42 42)⟩,⟨Z3214,Z7030,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4638 u103 103) u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u26 Z1405 26),(R (R Z5633 u42 42) u106 106),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u49 Z2543 49),Z6490,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3359,Z7171,Z3359,Z3359⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4793 u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5858 u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2744 113),Z6700,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3649,(R Z7285 u82 82),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3746,Z7361,(R u65 Z22 65)⟩,⟨Z964,(R Z4838 u72 72),Z964,Z964⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5960,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 Z2820 63),Z6739,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4008 u72 72),Z7649,(R u65 Z221 65)⟩,⟨(R u24 Z1088 24),Z5196,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6136,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z3101,Z6883,Z3101,Z3101⟩⟩,⟨⟨(R u15 Z531 15),Z4310,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u26 Z1290 26),(R (R Z5366 u42 42) u106 106),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2352,Z6302,Z2352,Z2352⟩,⟨(R u127 Z3249 127),Z7072,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z708,Z4688,Z708,Z708⟩,⟨Z1479,Z5700,Z1479,Z1479⟩,⟨(R u49 Z2598 49),Z6548,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3467,(R Z7201 u82 82),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3797,Z7443,(R u1 Z40 1)⟩,⟨(R u24 Z981 24),(R (R (R (R Z4886 u42 42) u72 72) u106 106) u120 120),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z1783,Z6000,Z1783,Z1783⟩,⟨(R u113 Z2946 113),(R Z6761 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z271 u38 38),Z4126,Z7685,(R Z271 u38 38)⟩,⟨(R (R Z1128 u82 82) u88 88),Z5221,(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨(R Z2104 u42 42),(R Z6176 u82 82),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3127 63),(R Z6914 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u76 Z602 76),(R Z4456 u112 112),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u26 Z1306 26),(R (R Z5436 u42 42) u106 106),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2467,Z6410,Z2467,Z2467⟩,⟨(R u63 Z3265 63),Z7117,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4730,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u26 Z1506 26),(R (R Z5747 u112 112) u120 120),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2669,Z6592,Z2669,Z2669⟩,⟨Z3563,(R Z7233 u82 82),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3854,Z7583,(R u1 Z92 1)⟩,⟨(R (R Z1019 u82 82) u88 88),Z5060,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u100 Z1853 100),Z6042,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R (R Z3015 u90 90) u106 106),Z6809,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z320 15),Z4190,Z7729,(R u15 Z320 15)⟩,⟨(R u24 Z1186 24),Z5257,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2193,(R Z6216 u82 82),Z2193,Z2193⟩,⟨Z3183,Z6980,Z3183,Z3183⟩⟩,⟨⟨Z618,Z4510,Z618,Z618⟩,⟨Z1382,(R Z5496 u120 120),Z1382,Z1382⟩,⟨(R u113 Z2528 113),Z6450,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3319,Z7144,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z757 79),(R Z4773 u72 72),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1535,(R (R (R Z5844 u42 42) u106 106) u120 120),Z1535,Z1535⟩,⟨(R u49 Z2706 49),Z6664,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3616,(R Z7256 u82 82),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3882,Z7628,(R Z164 u36 36)⟩,⟨Z1065,(R Z5135 u120 120),Z1065,Z1065⟩,⟨(R Z1896 u38 38),Z6098,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z3068,Z6833,Z3068,Z3068⟩⟩,⟨⟨(R u65 Z437 65),Z4250,Z7768,(R u65 Z437 65)⟩,⟨(R u24 Z1202 24),(R (R Z5307 u112 112) u120 120),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2295,Z6254,Z2295,Z2295⟩,⟨Z3219,(R Z7037 u82 82),Z3219,Z3219⟩⟩,⟨⟨Z680,(R (R Z4650 u42 42) u106 106),Z680,Z680⟩,⟨Z1425,(R (R Z5637 u42 42) u106 106),Z1425,Z1425⟩,⟨(R u49 Z2547 49),Z6498,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3378,(R Z7177 u82 82),Z3378,Z3378⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4800 u72 72),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5865 u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2768,Z6708,Z2768,Z2768⟩,⟨Z3666,(R Z7289 u82 82),Z3666,Z3666⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3686,Z7321,(R u1 Z5 1)⟩,⟨Z887,(R (R Z4809 u72 72) u112 112),Z887,Z887⟩,⟨Z1629,Z5890,Z1629,Z1629⟩,⟨(R Z2779 u38 38),Z6719,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),(R Z3978 u72 72),Z7635,(R u100 (R u76 Z176 76) 100)⟩,⟨Z1075,(R (R Z5172 u42 42) u106 106),Z1075,Z1075⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6108,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z3085,Z6838,Z3085,Z3085⟩⟩,⟨⟨(R u65 Z450 65),Z4268,Z7833,(R u65 Z450 65)⟩,⟨(R u26 Z1239 26),Z5312,(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2304,Z6272,Z2304,Z2304⟩,⟨Z3224,(R Z7043 u82 82),Z3224,Z3224⟩⟩,⟨⟨Z691,(R (R (R Z4657 u42 42) u106 106) u112 112),Z691,Z691⟩,⟨(R u76 Z1437 76),(R Z5651 u120 120),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R u113 Z2568 113),Z6520,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3417,(R Z7183 u82 82),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3761,Z7394,(R u65 Z28 65)⟩,⟨Z970,(R Z4847 u72 72),Z970,Z970⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5970,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2860,Z6745,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z233 65),(R Z4032 u72 72),Z7659,(R u65 Z233 65)⟩,⟨Z1093,(R Z5204 u112 112),Z1093,Z1093⟩,⟨(R u102 Z1970 102),Z6158,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z3111,Z6891,Z3111,Z3111⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4344 u42 42) u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u26 Z1295 26),(R (R Z5397 u42 42) u106 106),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u102 Z2383 102),Z6316,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3254 127),Z7098,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z716,Z4708,Z716,Z716⟩,⟨Z1494,(R (R Z5732 u42 42) u106 106),Z1494,Z1494⟩,⟨(R u113 Z2624 113),Z6560,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3495,(R Z7219 u82 82),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3811,Z7485,(R u1 Z45 1)⟩,⟨Z986,(R (R Z4891 u72 72) u120 120),Z986,Z986⟩,⟨(R u100 Z1799 100),Z6020,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2956 113),Z6768,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u102 Z283 102),Z4146,Z7694,(R u102 Z283 102)⟩,⟨Z1168,(R Z5243 u112 112),Z1168,Z1168⟩,⟨Z2122,(R Z6190 u82 82),Z2122,Z2122⟩,⟨(R u127 Z3152 127),Z6944,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u76 Z607 76),Z4468,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u26 Z1311 26),(R Z5451 u120 120),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u49 Z2509 49),Z6420,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3270 63),Z7125,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4755 u72 72),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u26 Z1512 26),(R (R (R (R Z5819 u42 42) u103 103) u106 106) u112 112),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u100 Z2681 100),Z6612,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3575,(R Z7238 u82 82),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3864,Z7588,(R u65 Z117 65)⟩,⟨Z1039,(R Z5070 u120 120),Z1039,Z1039⟩,⟨(R u100 Z1858 100),Z6060,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u63 Z3025 63),Z6817,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z364,Z4206,Z7737,Z364⟩,⟨(R u24 Z1191 24),Z5267,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2237,(R Z6226 u82 82),Z2237,Z2237⟩,⟨Z3197,Z6996,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z645 79),(R Z4542 u120 120),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1392,(R Z5507 u120 120),Z1392,Z1392⟩,⟨(R u113 Z2533 113),Z6464,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3326,Z7163,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z766 15),(R Z4782 u72 72),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1546,(R (R (R Z5849 u42 42) u106 106) u112 112),Z1546,Z1546⟩,⟨Z2724,Z6680,Z2724,Z2724⟩,⟨Z3633,(R Z7267 u82 82),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3703,Z7341,(R u1 Z9 1)⟩,⟨Z940,(R Z4826 u72 72),Z940,Z940⟩,⟨(R Z1653 u88 88),Z5918,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u102 Z2796 102),Z6730,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u100 Z183 100),(R Z3986 u72 72),Z7641,(R u100 Z183 100)⟩,⟨(R u24 Z1079 24),(R (R Z5176 u42 42) u106 106),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u102 Z1958 102),Z6120,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z3091,Z6855,Z3091,Z3091⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4292,Z7850,(R (R Z481 u12 12) u42 42)⟩,⟨Z1280,(R (R Z5320 u42 42) u106 106),Z1280,Z1280⟩,⟨Z2342,Z6284,Z2342,Z2342⟩,⟨Z3228,(R Z7050 u82 82),Z3228,Z3228⟩⟩,⟨⟨Z695,(R (R Z4665 u42 42) u106 106),Z695,Z695⟩,⟨(R Z1442 u90 90),Z5662,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u113 Z2573 113),Z6528,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3452,(R Z7187 u82 82),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3765,Z7413,(R u65 Z32 65)⟩,⟨Z974,(R (R Z4856 u72 72) u120 120),Z974,Z974⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z5984,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2920 49),(R Z6751 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z244,(R (R Z4040 u72 72) u120 120),Z7676,Z244⟩,⟨Z1110,Z5209,Z1110,Z1110⟩,⟨(R Z1999 u40 40),Z6166,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z3118,(R Z6902 u82 82),Z3118,Z3118⟩⟩,⟨⟨(R u79 Z557 79),Z4364,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u26 Z1299 26),(R (R Z5401 u42 42) u106 106),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2401,Z6340,Z2401,Z2401⟩,⟨(R u127 Z3258 127),Z7106,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z720,(R Z4716 u112 112),Z720,Z720⟩,⟨Z1499,(R (R Z5736 u42 42) u106 106),Z1499,Z1499⟩,⟨(R u113 Z2635 113),Z6568,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3517,(R Z7225 u82 82),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3823,Z7572,(R u65 Z66 65)⟩,⟨Z990,(R (R Z4899 u72 72) u112 112),Z990,Z990⟩,⟨(R u100 Z1846 100),Z6028,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u26 Z2972 26),Z6776,(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R u102 Z293 102),(R Z4176 u112 112),Z7707,(R u102 Z293 102)⟩,⟨(R Z1177 u88 88),Z5247,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2131 u106 106),(R Z6198 u82 82),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3163 127),Z6962,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u76 Z611 76),Z4492,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1363,(R Z5461 u120 120),Z1363,Z1363⟩,⟨(R u49 Z2516 49),Z6436,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u63 Z3274 63),Z7131,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4765 u72 72) u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u26 Z1518 26),(R (R Z5828 u103 103) u112 112),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨Z2688,Z6620,Z2688,Z2688⟩,⟨Z3591,(R Z7245 u82 82),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3874,Z7595,(R u65 Z128 65)⟩,⟨Z1051,(R Z5085 u120 120),Z1051,Z1051⟩,⟨(R u104 (R u100 Z1862 100) 104),Z6072,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R u127 Z3050 127),Z6824,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z406,(R (R Z4228 u42 42) u106 106),Z7761,Z406⟩,⟨(R u24 Z1195 24),(R (R (R Z5295 u42 42) u106 106) u120 120),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2242,Z6236,Z2242,Z2242⟩,⟨Z3203,Z7000,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4624 u42 42) u103 103) u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u26 Z1396 26),(R Z5605 u120 120),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u113 Z2538 113),Z6482,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3353,Z7167,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z787 79),(R Z4787 u72 72),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1551 u90 90),(R Z5853 u112 112),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2738 113),Z6692,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3641,(R Z7280 u82 82),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3726,Z7350,(R u65 Z19 65)⟩,⟨Z950,(R (R Z4834 u72 72) u112 112),Z950,Z950⟩,⟨(R Z1657 u88 88),Z5942,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2806,Z6736,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z200 1),(R Z4000 u72 72),Z7646,(R u1 Z200 1)⟩,⟨Z1083,(R Z5191 u120 120),Z1083,Z1083⟩,⟨(R u104 (R u102 Z1962 102) 104),Z6128,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨Z3096,Z6877,Z3096,Z3096⟩⟩,⟨⟨Z512,(R Z4302 u120 120),Z512,Z512⟩,⟨(R Z1286 u90 90),Z5350,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2347,Z6292,Z2347,Z2347⟩,⟨(R u63 Z3241 63),Z7058,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z704,Z4676,Z704,Z704⟩,⟨Z1470,(R (R Z5692 u42 42) u106 106),Z1470,Z1470⟩,⟨(R u49 Z2595 49),Z6536,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3462,(R Z7194 u82 82),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3793,Z7429,(R u1 Z37 1)⟩,⟨Z978,(R (R (R Z4883 u42 42) u72 72) u106 106),Z978,Z978⟩,⟨(R u102 (R u100 Z1750 100) 102),Z5992,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u49 Z2932 49),(R Z6755 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z268,(R Z4048 u72 72),Z7680,Z268⟩,⟨(R (R Z1123 u82 82) u88 88),(R Z5218 u112 112),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2095,(R Z6171 u82 82),Z2095,Z2095⟩,⟨Z3122,(R Z6907 u82 82),Z3122,Z3122⟩⟩,⟨⟨(R u76 Z599 76),(R Z4440 u103 103),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u26 Z1303 26),(R Z5414 u112 112),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6404,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3262 127),Z7113,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4724 u120 120),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1503,(R Z5740 u120 120),Z1503,Z1503⟩,⟨Z2654,Z6584,Z2654,Z2654⟩,⟨Z3543,(R Z7229 u82 82),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3843,Z7576,(R u1 Z89 1)⟩,⟨Z1016,(R Z4903 u72 72),Z1016,Z1016⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z6036 u82 82),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨Z3002,Z6806,Z3002,Z3002⟩⟩,⟨⟨(R u15 Z314 15),Z4184,Z7726,(R u15 Z314 15)⟩,⟨(R u24 Z1183 24),(R Z5254 u112 112),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2189,(R Z6210 u82 82),Z2189,Z2189⟩,⟨Z3175,Z6971,Z3175,Z3175⟩⟩,⟨⟨(R u76 Z615 76),(R Z4502 u120 120),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1375,(R (R (R Z5490 u42 42) u106 106) u112 112),Z1375,Z1375⟩,⟨(R u113 Z2525 113),Z6444,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R (R Z3316 u112 112) u120 120),Z7135,(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4769 u72 72),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1529,(R (R Z5841 u42 42) u106 106),Z1529,Z1529⟩,⟨Z2700,Z6656,Z2700,Z2700⟩,⟨Z3613,(R Z7253 u82 82),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z141,Z3879,Z7611,Z141⟩,⟨Z1058,(R Z5124 u120 120),Z1058,Z1058⟩,⟨Z1871,Z6090,Z1871,Z1871⟩,⟨(R u127 Z3061 127),Z6828,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4242 u120 120),Z7765,(R u1 Z424 1)⟩,⟨(R u24 Z1199 24),Z5301,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R u100 (R u76 Z2277 76) 100),Z6248,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,⟨Z3215,Z7031,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z660 79),(R Z4644 u103 103),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u26 Z1407 26),(R (R (R Z5634 u42 42) u106 106) u112 112),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u49 Z2544 49),Z6492,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3372,Z7172,Z3372,Z3372⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4795 u72 72) u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5860 u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2745 113),Z6702,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3651,(R Z7286 u82 82),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,Z7367,(R u65 Z23 65)⟩,⟨Z965,(R (R (R Z4842 u42 42) u72 72) u106 106),Z965,Z965⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5962 u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 Z2826 63),Z6740,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4020 u72 72) u103 103),Z7650,(R u65 Z225 65)⟩,⟨(R u24 Z1089 24),Z5197,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z6140,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z3106,(R Z6884 u82 82),Z3106,Z3106⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4312,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u26 Z1291 26),Z5367,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2358,Z6304,Z2358,Z2358⟩,⟨(R u127 Z3250 127),Z7081,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z709,Z4692,Z709,Z709⟩,⟨Z1480,(R (R Z5702 u112 112) u120 120),Z1480,Z1480⟩,⟨(R u49 Z2610 49),Z6550,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3488,(R Z7215 u82 82),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3799,Z7445,(R u1 Z41 1)⟩,⟨(R u24 Z982 24),(R (R (R Z4887 u42 42) u72 72) u106 106),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R Z1786 u36 36),Z6008,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2947 113),(R Z6762 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z272 u38 38),Z4128,Z7686,(R Z272 u38 38)⟩,⟨Z1129,Z5235,Z1129,Z1129⟩,⟨(R Z2105 u42 42),(R Z6182 u82 82),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3128 63),(R Z6915 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u76 Z603 76),(R Z4458 u120 120),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u26 Z1307 26),(R Z5439 u112 112),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R Z2475 u40 40),Z6412,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u63 Z3266 63),Z7118,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z737 15),Z4732,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u26 Z1507 26),(R Z5750 u120 120),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R Z2670 u36 36),Z6596,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3564,(R Z7234 u82 82),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3858,Z7584,(R u1 Z103 1)⟩,⟨(R Z1021 u88 88),Z5061,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u100 Z1854 100),Z6050,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R (R Z3016 u90 90) u106 106),Z6812,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z340 79),Z4192,Z7730,(R u79 Z340 79)⟩,⟨(R u24 Z1187 24),(R (R Z5261 u42 42) u106 106),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2203,(R Z6218 u82 82),Z2203,Z2203⟩,⟨Z3189,Z6981,Z3189,Z3189⟩⟩,⟨⟨(R u15 Z621 15),Z4512,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1383,(R (R Z5503 u112 112) u120 120),Z1383,Z1383⟩,⟨(R u113 Z2529 113),Z6452,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3320,Z7147,Z3320,Z3320⟩⟩,⟨⟨Z758,(R (R (R Z4777 u42 42) u72 72) u106 106),Z758,Z758⟩,⟨Z1536,(R (R Z5845 u42 42) u106 106),Z1536,Z1536⟩,⟨(R u49 Z2707 49),Z6668,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3618,(R Z7260 u82 82),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3883,Z7630,(R (R Z165 u12 12) u36 36)⟩,⟨Z1070,Z5137,Z1070,Z1070⟩,⟨(R u102 Z1905 102),Z6100,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z3071,Z6834,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z440 65),Z4252,Z7793,(R u65 Z440 65)⟩,⟨(R u24 Z1203 24),(R Z5308 u112 112),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2300,Z6256,Z2300,Z2300⟩,⟨Z3220,(R Z7038 u82 82),Z3220,Z3220⟩⟩,⟨⟨Z686,(R (R Z4651 u42 42) u106 106),Z686,Z686⟩,⟨(R u76 Z1426 76),(R Z5639 u112 112),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u49 Z2548 49),Z6500,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3380,(R Z7178 u82 82),Z3380,Z3380⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4801 u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5869 u112 112) u120 120),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2775,Z6712,Z2775,Z2775⟩,⟨Z3668,(R Z7290 u82 82),Z3668,Z3668⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3688,Z7322,(R u1 Z6 1)⟩,⟨Z917,(R (R Z4810 u72 72) u120 120),Z917,Z917⟩,⟨Z1644,Z5902,Z1644,Z1644⟩,⟨(R u102 Z2787 102),Z6720,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u100 Z177 100),(R Z3980 u72 72),Z7638,(R u100 Z177 100)⟩,⟨Z1076,(R (R Z5173 u42 42) u106 106),Z1076,Z1076⟩,⟨(R u104 (R u102 Z1953 102) 104),Z6110,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨Z3086,Z6843,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z452 65),Z4270,Z7844,(R u65 Z452 65)⟩,⟨Z1261,Z5314,Z1261,Z1261⟩,⟨Z2312,Z6276,Z2312,Z2312⟩,⟨Z3225,(R Z7044 u82 82),Z3225,Z3225⟩⟩,⟨⟨Z692,(R (R (R Z4660 u42 42) u106 106) u112 112),Z692,Z692⟩,⟨Z1438,(R (R Z5656 u42 42) u106 106),Z1438,Z1438⟩,⟨(R u113 Z2569 113),Z6522,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3418,(R Z7184 u82 82),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3762,Z7395,(R u65 Z29 65)⟩,⟨(R u24 Z971 24),(R (R (R Z4852 u42 42) u72 72) u106 106),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5978,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u24 Z2872 24),Z6746,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4034 u72 72) u112 112),Z7662,(R u65 Z237 65)⟩,⟨Z1094,(R Z5205 u120 120),Z1094,Z1094⟩,⟨(R u102 Z1975 102),Z6160,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z3112,Z6898,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z551 79),Z4348,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u26 Z1296 26),(R (R Z5398 u42 42) u106 106),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2384,Z6332,Z2384,Z2384⟩,⟨(R u127 Z3255 127),Z7102,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z717,(R (R Z4710 u112 112) u120 120),Z717,Z717⟩,⟨Z1495,(R (R Z5733 u42 42) u106 106),Z1495,Z1495⟩,⟨(R u113 Z2632 113),Z6562,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3496,(R Z7222 u82 82),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3813,Z7567,(R u65 Z62 65)⟩,⟨(R u24 Z987 24),(R Z4892 u72 72),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R u100 Z1800 100),Z6022,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2958 113),Z6769,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z290,(R (R Z4164 u42 42) u106 106),Z7695,Z290⟩,⟨Z1171,(R Z5244 u120 120),Z1171,Z1171⟩,⟨Z2125,(R Z6192 u82 82),Z2125,Z2125⟩,⟨(R u127 Z3153 127),Z6945,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u76 Z608 76),Z4470,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1341,(R (R Z5457 u42 42) u106 106),Z1341,Z1341⟩,⟨(R u49 Z2510 49),Z6428,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3271 63),Z7126,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4756 u72 72),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u26 Z1513 26),(R (R (R (R Z5820 u42 42) u103 103) u106 106) u120 120),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨Z2682,Z6614,Z2682,Z2682⟩,⟨Z3578,(R Z7239 u82 82),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3866,Z7592,(R u65 Z118 65)⟩,⟨Z1045,Z5071,Z1045,Z1045⟩,⟨(R u100 Z1859 100),Z6062,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u63 Z3037 63),Z6818,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u24 Z365 24),Z4208,Z7740,(R u24 Z365 24)⟩,⟨(R u24 Z1192 24),(R (R Z5292 u42 42) u106 106),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2238,(R Z6228 u82 82),Z2238,Z2238⟩,⟨Z3199,Z6997,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z646 79),(R Z4544 u120 120),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1393,(R Z5595 u120 120),Z1393,Z1393⟩,⟨(R u113 Z2534 113),Z6472,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3327,Z7164,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z767 15),(R Z4783 u72 72),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1547 u90 90),(R (R (R Z5850 u42 42) u106 106) u120 120),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u113 Z2727 113),Z6684,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3635,(R Z7269 u82 82),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3706,Z7342,(R u1 Z12 1)⟩,⟨Z941,(R Z4827 u72 72),Z941,Z941⟩,⟨(R Z1654 u88 88),Z5922,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u102 Z2798 102),(R Z6731 u82 82),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),(R Z3988 u72 72),Z7642,(R u100 (R u76 Z187 76) 100)⟩,⟨(R u24 Z1080 24),(R (R Z5177 u42 42) u106 106),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R u102 Z1959 102),Z6122,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z3092,Z6862,Z3092,Z3092⟩⟩,⟨⟨(R u76 Z486 76),Z4296,Z7852,(R u76 Z486 76)⟩,⟨(R Z1282 u90 90),(R Z5324 u120 120),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2343,Z6286,Z2343,Z2343⟩,⟨Z3229,(R Z7051 u82 82),Z3229,Z3229⟩⟩,⟨⟨Z697,(R (R Z4668 u42 42) u106 106),Z697,Z697⟩,⟨Z1447,(R (R Z5688 u42 42) u106 106),Z1447,Z1447⟩,⟨(R u113 Z2575 113),Z6530,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3456,(R Z7189 u82 82),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3771,Z7422,(R u65 Z34 65)⟩,⟨(R u24 Z975 24),(R Z4857 u72 72),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5986,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2921 49),(R Z6752 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z247,(R Z4042 u72 72),Z7677,Z247⟩,⟨Z1111,Z5210,Z1111,Z1111⟩,⟨(R Z2001 u40 40),Z6168,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3119,(R Z6904 u82 82),Z3119,Z3119⟩⟩,⟨⟨(R u76 Z593 76),Z4368,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u26 Z1300 26),(R (R Z5402 u42 42) u106 106),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6342,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3259 127),Z7107,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z721,(R Z4718 u112 112),Z721,Z721⟩,⟨Z1500,(R (R Z5737 u42 42) u106 106),Z1500,Z1500⟩,⟨(R u113 Z2636 113),Z6570,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3519,(R Z7226 u82 82),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3828,Z7573,(R u65 Z70 65)⟩,⟨Z1004,(R (R Z4900 u72 72) u112 112),Z1004,Z1004⟩,⟨(R u100 Z1847 100),Z6030,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u26 Z2978 26),Z6778,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4178 u120 120),Z7709,(R Z294 u72 72)⟩,⟨(R Z1179 u88 88),(R (R Z5251 u42 42) u106 106),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2133 u106 106),(R Z6200 u82 82),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3164 127),Z6966,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u76 Z612 76),Z4496,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1364,Z5462,Z1364,Z1364⟩,⟨(R u49 Z2518 49),Z6438,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3291 127),Z7132,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4766 u72 72),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u26 Z1519 26),(R (R Z5838 u42 42) u106 106),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u100 Z2689 100),Z6622,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3593,(R Z7246 u82 82),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3875,Z7596,(R u65 Z129 65)⟩,⟨Z1052,Z5091,Z1052,Z1052⟩,⟨(R u104 (R u100 Z1863 100) 104),Z6080,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u127 Z3051 127),Z6825,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4234,Z7762,(R u1 Z414 1)⟩,⟨(R u24 Z1196 24),(R (R Z5296 u42 42) u106 106),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2248,Z6242,Z2248,Z2248⟩,⟨Z3210,Z7008,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z657 79),(R Z4628 u103 103),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u26 Z1398 26),Z5606,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u113 Z2540 113),Z6484,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3355,Z7168,Z3355,Z3355⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4788 u72 72),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z1552 u90 90),(R Z5854 u120 120),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u113 Z2739 113),Z6696,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3642,(R Z7283 u82 82),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3729,Z7352,(R u65 Z20 65)⟩,⟨Z951,(R (R Z4835 u72 72) u120 120),Z951,Z951⟩,⟨Z1659,Z5954,Z1659,Z1659⟩,⟨(R u63 Z2814 63),Z6737,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4002 u72 72),Z7647,(R u1 Z201 1)⟩,⟨Z1086,Z5193,Z1086,Z1086⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6130,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z3099,Z6880,Z3099,Z3099⟩⟩,⟨⟨(R u15 Z524 15),(R Z4304 u120 120),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1287,Z5352,Z1287,Z1287⟩,⟨Z2348,Z6298,Z2348,Z2348⟩,⟨(R u63 Z3247 63),Z7065,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z705,(R Z4682 u120 120),Z705,Z705⟩,⟨Z1471,(R Z5694 u112 112),Z1471,Z1471⟩,⟨(R u49 Z2596 49),Z6538,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3463,(R Z7197 u82 82),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3794,Z7431,(R u1 Z38 1)⟩,⟨Z979,(R (R (R Z4884 u42 42) u72 72) u106 106),Z979,Z979⟩,⟨(R u102 (R u100 Z1751 100) 102),Z5994,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u113 Z2940 113),(R Z6759 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z269 u38 38),Z4122,Z7681,(R Z269 u38 38)⟩,⟨(R (R Z1124 u82 82) u88 88),(R Z5219 u120 120),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2096,(R Z6172 u82 82),Z2096,Z2096⟩,⟨Z3123,(R Z6912 u82 82),Z3123,Z3123⟩⟩,⟨⟨(R u76 Z600 76),(R (R Z4444 u42 42) u106 106),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u26 Z1304 26),(R Z5415 u120 120),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6406,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3263 127),Z7115,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4726 u120 120),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1504,Z5741,Z1504,Z1504⟩,⟨Z2665,Z6588,Z2665,Z2665⟩,⟨Z3550,(R Z7230 u82 82),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3847,Z7577,(R u1 Z90 1)⟩,⟨(R (R Z1017 u82 82) u88 88),Z5057,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z6038,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R Z3013 u90 90),Z6807,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u15 Z315 15),Z4186,Z7727,(R u15 Z315 15)⟩,⟨(R u24 Z1184 24),(R Z5255 u120 120),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2191,(R Z6212 u82 82),Z2191,Z2191⟩,⟨Z3177,Z6972,Z3177,Z3177⟩⟩,⟨⟨(R u76 Z616 76),(R Z4504 u120 120),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1376,(R (R (R Z5491 u42 42) u106 106) u120 120),Z1376,Z1376⟩,⟨(R u113 Z2526 113),Z6446,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3317,Z7136,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z753 79),(R Z4771 u72 72),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1530,(R (R Z5842 u42 42) u106 106),Z1530,Z1530⟩,⟨(R u49 Z2701 49),Z6660,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3614,(R Z7254 u82 82),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3880,Z7626,(R Z162 u12 12)⟩,⟨Z1063,Z5127,Z1063,Z1063⟩,⟨Z1885,Z6092,Z1885,Z1885⟩,⟨(R u127 Z3062 127),Z6829,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4244 u120 120),Z7766,(R u1 Z426 1)⟩,⟨(R u24 Z1200 24),Z5302,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R u76 Z2278 76),Z6250,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3216,Z7033,Z3216,Z3216⟩⟩,⟨⟨Z669,(R Z4648 u103 103),Z669,Z669⟩,⟨(R u26 Z1409 26),(R (R (R Z5635 u42 42) u106 106) u120 120),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u49 Z2545 49),Z6494,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3373,(R Z7175 u82 82),Z3373,Z3373⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4796 u72 72) u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5861 u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2750,Z6704,Z2750,Z2750⟩,⟨Z3661,(R Z7287 u82 82),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3758,Z7374,(R u65 Z24 65)⟩,⟨Z966,(R Z4843 u72 72),Z966,Z966⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5964 u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z2847 127),Z6742,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z4022 u42 42) u72 72) u106 106),Z7651,(R u65 Z226 65)⟩,⟨(R u24 Z1090 24),(R (R Z5201 u42 42) u106 106),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R u102 Z1967 102),Z6148,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z3108,Z6888,Z3108,Z3108⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4328,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u26 Z1292 26),(R Z5370 u120 120),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2364,Z6310,Z2364,Z2364⟩,⟨(R u127 Z3251 127),Z7095,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z713,(R Z4696 u112 112),Z713,Z713⟩,⟨Z1481,(R Z5705 u120 120),Z1481,Z1481⟩,⟨(R u113 Z2621 113),Z6552,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3489,(R Z7216 u82 82),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3800,Z7452,(R u1 Z42 1)⟩,⟨(R u24 Z983 24),(R (R (R Z4888 u42 42) u72 72) u106 106),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R Z1787 u36 36),Z6012,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2952 113),(R Z6763 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z273 u38 38),Z4140,Z7688,(R Z273 u38 38)⟩,⟨(R u24 Z1130 24),Z5236,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R Z2107 u42 42),(R Z6184 u82 82),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3138 63),(R Z6916 u82 82),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u76 Z604 76),(R Z4460 u120 120),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R u26 Z1308 26),(R Z5440 u120 120),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2477,Z6414,Z2477,Z2477⟩,⟨(R u63 Z3267 63),Z7120,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4751 u72 72),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1508,(R Z5751 u120 120),Z1508,Z1508⟩,⟨(R Z2671 u36 36),Z6598,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3569,(R Z7235 u82 82),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3860,Z7585,(R u1 Z104 1)⟩,⟨(R (R Z1022 u82 82) u88 88),Z5062,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R u104 (R u100 Z1855 100) 104),Z6052,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R (R Z3017 u90 90) u106 106),Z6813,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z343 79),Z4196,Z7731,(R u79 Z343 79)⟩,⟨(R u24 Z1188 24),Z5262,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2204,(R Z6220 u82 82),Z2204,Z2204⟩,⟨Z3194,Z6982,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4528 u42 42) u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1388,(R Z5504 u112 112),Z1388,Z1388⟩,⟨(R u113 Z2530 113),Z6454,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3322,Z7149,Z3322,Z3322⟩⟩,⟨⟨(R u15 Z760 15),(R Z4778 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1540,(R (R Z5846 u42 42) u106 106),Z1540,Z1540⟩,⟨(R u49 Z2712 49),Z6670,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3619,(R Z7261 u82 82),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3884,Z7631,(R (R Z166 u12 12) u36 36)⟩,⟨Z1071,(R (R Z5141 u42 42) u106 106),Z1071,Z1071⟩,⟨(R u102 Z1906 102),(R Z6102 u82 82),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z3073,Z6835,Z3073,Z3073⟩⟩,⟨⟨(R u65 Z441 65),Z4256,Z7796,(R u65 Z441 65)⟩,⟨Z1235,(R Z5309 u112 112),Z1235,Z1235⟩,⟨Z2301,Z6258,Z2301,Z2301⟩,⟨Z3221,(R Z7040 u82 82),Z3221,Z3221⟩⟩,⟨⟨Z688,(R (R Z4652 u42 42) u106 106),Z688,Z688⟩,⟨Z1427,(R Z5640 u120 120),Z1427,Z1427⟩,⟨(R u49 Z2549 49),Z6504,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3397,(R Z7179 u82 82),Z3397,Z3397⟩⟩,⟨⟨(R u26 Z875 26),(R Z4802 u72 72),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5870 u112 112) u120 120),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2776 u38 38),Z6713,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3670,(R Z7291 u82 82),Z3670,Z3670⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30804 ok30804)
