import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s34712 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522871) (lf 909834881834975288) (lf 57349)) (node (lf 1319067) (lf 138551552344176) (lf 1319067) (lf 1319067)) (node (lf 99739700883462732043010058) (lf 9298276029010826690656) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 139104127639757) (lf 7453286321284087955464) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 40133852274697) (lf 3228003) (lf 40133852274697) (lf 40133852274697)) (node (lf 32439284441139) (lf 7527082313574408159256) (lf 32439284441139) (lf 32439284441139)) (node (lf 12470512453668770955282) (lf 122605478903828) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16712114405) (lf 8707664920497642422284) (lf 16712114405) (lf 16712114405))) (node (node (lf 1204243) (lf 136352529055760) (lf 1204243) (lf 1204243)) (node (lf 135252212498582) (lf 13825065006) (lf 135252212498582) (lf 135252212498582)) (node (lf 8389353549) (lf 1004411579963850794) (lf 8389353549) (lf 8389353549)) (node (lf 68727732019261) (lf 909808493555810324) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 31337759301653) (lf 15033720928) (lf 31337759301653) (lf 31337759301653)) (node (lf 1728707) (lf 1116992771199516718) (lf 1728707) (lf 1728707)) (node (lf 15638241477) (lf 1044957722653294666) (lf 15638241477) (lf 15638241477)) (node (lf 3350935) (lf 1044942872669356068) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597575) (lf 3260741) (lf 1099005860212703288) (lf 1597575)) (node (lf 6509830161) (lf 12482723856) (lf 6509830161) (lf 6509830161)) (node (lf 5167996997) (lf 747672311309844488) (lf 5167996997) (lf 5167996997)) (node (lf 16040943823) (lf 8707709954294892953608) (lf 16040943823) (lf 16040943823))) (node (node (lf 5033385995) (lf 3408241) (lf 5033385995) (lf 5033385995)) (node (lf 8929061901273685835922) (lf 9150566928849641881624) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 2007189) (lf 1044916484390510612) (lf 2007189) (lf 2007189)) (node (lf 16577880279) (lf 8707745985290935238668) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161240211) (lf 1135014318682636312) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124558541550600218) (lf 138550545711156) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778319) (lf 1099000916571226162) (lf 778319) (lf 778319)) (node (lf 9445872513900345131196) (lf 9002893894868871446548) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 720660063086346376) (lf 112163272884270) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 56630687899719) (lf 918833287546896436) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040911047) (lf 5460866824533992112136) (lf 16040911047) (lf 16040911047)) (node (lf 3490065) (lf 1099008059235991588) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4630683653) (lf 3342667) (lf 9002902928456405270596) (lf 4630683653)) (node (lf 1315106069256880132) (lf 963882476215304208) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 15906480325) (lf 1004418174752014344) (lf 15906480325) (lf 15906480325)) (node (lf 8255332403) (lf 8560235080896750436360) (lf 8255332403) (lf 8255332403))) (node (node (lf 81000833945388945089052676) (lf 3473785) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 64325255864357) (lf 810733698323693596) (lf 64325255864357) (lf 64325255864357)) (node (lf 1843415) (lf 122608700391460) (lf 1843415) (lf 1843415)) (node (lf 13872528070710259417144) (lf 765693303332306964) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 86321931657349) (lf 1008895937198424092) (lf 86321931657349) (lf 86321931657349)) (node (lf 68723570860085) (lf 123158724870216) (lf 68723570860085) (lf 68723570860085)) (node (lf 942187) (lf 882808887433527356) (lf 942187) (lf 942187)) (node (lf 2105591) (lf 91263223513124) (lf 2105591) (lf 2105591))) (node (node (lf 8043618171440365453450) (lf 1135014320695902262) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8486466157489704943750) (lf 9150512912042392404040) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16712016101) (lf 7231790284410349322248) (lf 16712016101) (lf 16712016101)) (node (lf 3440927) (lf 1098971775351849002) (lf 3440927) (lf 3440927)))) (node (node (node (lf 79187223900077411688054791) (lf 3539287) (lf 9002956974950468698186) (lf 79187223900077411688054791)) (node (lf 15570616456) (lf 100065759117336) (lf 15570616456) (lf 15570616456)) (node (lf 16040714383) (lf 122604942196748) (lf 16040714383) (lf 16040714383)) (node (lf 68727597867061) (lf 76969572335628) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5301739535) (lf 1335363) (lf 5301739535) (lf 5301739535)) (node (lf 134153036538004) (lf 7896134290838605381660) (lf 134153036538004) (lf 134153036538004)) (node (lf 1794139) (lf 122606687027238) (lf 1794139) (lf 1794139)) (node (lf 8255266907) (lf 6567806583544469602324) (lf 8255266907) (lf 8255266907))) (node (node (lf 3691175955) (lf 13087752250) (lf 3691175955) (lf 3691175955)) (node (lf 1135011022429913244) (lf 123159664394326) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1990851) (lf 1062972120760156228) (lf 1990851) (lf 1990851)) (node (lf 8657969249) (lf 1062947375842476068) (lf 8657969249) (lf 8657969249))) (node (node (lf 103914654638229) (lf 113262784806990) (lf 103914654638229) (lf 103914654638229)) (node (lf 15638012103) (lf 9150593979034708475980) (lf 15638012103) (lf 15638012103)) (node (lf 16040943819) (lf 1044909887320260616) (lf 16040943819) (lf 16040943819)) (node (lf 3162411) (lf 8707746006181656166450) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 155655) (lf 3359035) (lf 1098986069003108408) (lf 155655)) (node (lf 1269911) (lf 83565970915344) (lf 1269911) (lf 1269911)) (node (lf 120410416455883) (lf 14965792804) (lf 120410416455883) (lf 120410416455883)) (node (lf 130307833233612) (lf 846751500763332616) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 10268778631) (lf 3178857) (lf 10268778631) (lf 10268778631)) (node (lf 92487031319406406334308386) (lf 810731503327019032) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 16309248211) (lf 1004400583371014164) (lf 16309248211) (lf 16309248211)) (node (lf 16443547829) (lf 891789696731381772) (lf 16443547829) (lf 16443547829))) (node (node (lf 5570207763) (lf 10201096216) (lf 5570207763) (lf 5570207763)) (node (lf 66524279136281) (lf 917550) (lf 66524279136281) (lf 66524279136281)) (node (lf 6510190621) (lf 1062942977796333610) (lf 6510190621) (lf 6510190621)) (node (lf 68727329366077) (lf 1098959680723943444) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 31337759285257) (lf 1335408) (lf 31337759285257) (lf 31337759285257)) (node (lf 97926681079912863791333380) (lf 981896874993221678) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1099008067021611204) (lf 1044950569250971730) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3227913) (lf 1044943972181000228) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335443) (lf 3211591) (lf 9002893916859104002108) (lf 1335443)) (node (lf 1319065) (lf 14362001424) (lf 1319065) (lf 1319065)) (node (lf 5167996941) (lf 1004400582565707784) (lf 5167996941) (lf 5167996941)) (node (lf 70926084186217) (lf 7748515291257270468616) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 11476770955) (lf 3506545) (lf 11476770955) (lf 11476770955)) (node (lf 31339638579221) (lf 1116976278525575192) (lf 31339638579221) (lf 31339638579221)) (node (lf 65426781003847) (lf 1062972117538930708) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577650871) (lf 8707754992490189996044) (lf 16577650871) (lf 16577650871))) (node (node (lf 29139004497941) (lf 13087506460) (lf 29139004497941) (lf 29139004497941)) (node (lf 103916399583387) (lf 123157516910646) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827023) (lf 122608700391480) (lf 1827023) (lf 1827023)) (node (lf 1153060609204256956) (lf 9002902902068126203924) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 6107144219) (lf 123158389325870) (lf 6107144219) (lf 6107144219)) (node (lf 98531217821735768226848834) (lf 1008905280094470196) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15503777959) (lf 7231754255613330292744) (lf 15503777959) (lf 15503777959)) (node (lf 3227925) (lf 9002812839971183280166) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13221568645) (lf 3490127) (lf 8707809066472044118084) (lf 13221568645)) (node (lf 56628540203047) (lf 1135026961187029008) (lf 56628540203047) (lf 56628540203047)) (node (lf 1062962225558880396) (lf 1098953083654234120) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16846332147) (lf 9003074032256896827400) (lf 16846332147) (lf 16846332147))) (node (node (lf 9887797112474236461060) (lf 3219847) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 64325524299797) (lf 7896017197248293535772) (lf 64325524299797) (lf 64325524299797)) (node (lf 15101255881) (lf 122609103093796) (lf 15101255881) (lf 15101255881)) (node (lf 16712130793) (lf 882786895388770324) (lf 16712130793) (lf 16712130793))) (node (node (lf 10268876933) (lf 1135014318951071772) (lf 10268876933) (lf 10268876933)) (node (lf 1423205656064114716) (lf 117661435084876) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1892581) (lf 1044957721713770556) (lf 1892581) (lf 1892581)) (node (lf 2056431) (lf 93462246801444) (lf 2056431) (lf 2056431))) (node (node (lf 1946378253) (lf 1135014320964337722) (lf 1946378253) (lf 1946378253)) (node (lf 57729259986953) (lf 9150566955237920948296) (lf 57729259986953) (lf 57729259986953)) (node (lf 8255283307) (lf 8559955857719852957704) (lf 8255283307) (lf 8255283307)) (node (lf 3178789) (lf 8707746001783609655338) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355786375) (lf 3293533) (lf 9003056058540317540434) (lf 13355786375)) (node (lf 10994736874783047434250) (lf 113259898847256) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 15101190345) (lf 891789698409218060) (lf 15101190345) (lf 15101190345)) (node (lf 13724936103172250681396) (lf 909804095509135372) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 5301723143) (lf 100066497314832) (lf 5301723143) (lf 5301723143)) (node (lf 30239992635415) (lf 9298122869240100470812) (lf 30239992635415) (lf 30239992635415)) (node (lf 6107521051) (lf 1004411579695415334) (lf 6107521051) (lf 6107521051)) (node (lf 16980599003) (lf 8707628896098669903892) (lf 16980599003) (lf 16980599003))) (node (node (lf 10268893331) (lf 13423370312) (lf 10268893331) (lf 10268893331)) (node (lf 1548449) (lf 14630649946) (lf 1548449) (lf 1548449)) (node (lf 7315726437) (lf 1004413780866187334) (lf 7315726437) (lf 7315726437)) (node (lf 17249018081) (lf 108856349229092) (lf 17249018081) (lf 17249018081))) (node (node (lf 720662262378037388) (lf 117660831318102) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13490495625) (lf 8265123242996786741326) (lf 13490495625) (lf 13490495625)) (node (lf 15772246187) (lf 7748380183268449107976) (lf 15772246187) (lf 15772246187)) (node (lf 3359023) (lf 9002902918560800620594) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1106053) (lf 3506491) (lf 1098987168514752568) (lf 1106053)) (node (lf 1826967) (lf 10469212176) (lf 1826967) (lf 1826967)) (node (lf 120410282221707) (lf 127558314950719) (lf 120410282221707) (lf 120410282221707)) (node (lf 1957999) (lf 945830694041878536) (lf 1957999) (lf 1957999))) (node (node (lf 13490135177) (lf 3506539) (lf 13490135177) (lf 13490135177)) (node (lf 100617462112403) (lf 7600959361861928157208) (lf 100617462112403) (lf 100617462112403)) (node (lf 1728709) (lf 882786897200971796) (lf 1728709) (lf 1728709)) (node (lf 8121147479) (lf 1062926485121597452) (lf 8121147479) (lf 8121147479))) (node (node (lf 5570453523) (lf 927848735823216664) (lf 5570453523) (lf 5570453523)) (node (lf 11511308765289750364184) (lf 109963242962996) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1567305452923486236) (lf 882803389875388466) (lf 1567305452923486236) (lf 1567305452923486236)) (node (lf 139105067245805) (lf 7748479269057321205780) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10330428900450345598984) (lf 16644333688) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 13490495621) (lf 1135043453861691438) (lf 13490495621) (lf 13490495621)) (node (lf 7047274567) (lf 1098993765584724050) (lf 7047274567) (lf 7047274567)) (node (lf 3178765) (lf 1044946171204288548) (lf 3178765) (lf 3178765)))) (node (node (node (lf 872488965) (lf 3342663) (lf 9002920938456868274236) (lf 872488965)) (node (lf 319523) (lf 16643981328) (lf 319523) (lf 319523)) (node (lf 59928551661581) (lf 882780298319224840) (lf 59928551661581) (lf 59928551661581)) (node (lf 1657395039200723048) (lf 7453376393276635529224) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 11476885643) (lf 3195253) (lf 11476885643) (lf 11476885643)) (node (lf 64325524299827) (lf 100066027552796) (lf 64325524299827) (lf 64325524299827)) (node (lf 12618104422856248573974) (lf 91265840758820) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 66528440393785) (lf 8707773006888699510796) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10182836931262867980292) (lf 878304192388087836) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 138001260109979) (lf 109963645616186) (lf 138001260109979) (lf 138001260109979)) (node (lf 2105569) (lf 122609103093816) (lf 2105569) (lf 2105569)) (node (lf 1056863) (lf 9002920916466635718676) (lf 1056863) (lf 1056863))) (node (node (lf 10537361555) (lf 900827139937992756) (lf 10537361555) (lf 10537361555)) (node (lf 98531217821735768159698950) (lf 1116992771199991862) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528037642341) (lf 8559919828922833928200) (lf 66528037642341) (lf 66528037642341)) (node (lf 3375385) (lf 8707745999584586399782) (lf 3375385) (lf 3375385)))) (node (node (node (lf 882786900221427845) (lf 3227987) (lf 8560199086184591867974) (lf 882786900221427845)) (node (lf 88859811120685952352403462) (lf 7379400274593406222360) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 61028197523471) (lf 1004384090159480844) (lf 61028197523471) (lf 61028197523471)) (node (lf 16577880243) (lf 7231790286609372577804) (lf 16577880243) (lf 16577880243))) (node (node (lf 918820095354028164) (lf 3473789) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 134702859460787) (lf 8264961085922410414108) (lf 134702859460787) (lf 134702859460787)) (node (lf 1843353) (lf 127558314950692) (lf 1843353) (lf 1843353)) (node (lf 17249018089) (lf 1044916484390027284) (lf 17249018089) (lf 17249018089))) (node (node (lf 12147990677) (lf 1597486) (lf 12147990677) (lf 12147990677)) (node (lf 16980091067) (lf 136353133035596) (lf 16980091067) (lf 16980091067)) (node (lf 1876131) (lf 909834883244310596) (lf 1876131) (lf 1876131)) (node (lf 1958111) (lf 1098971775351734308) (lf 1958111) (lf 1958111))) (node (node (lf 1946329101) (lf 109962102440008) (lf 1946329101) (lf 1946329101)) (node (lf 1477237857281671176) (lf 9298276015816687157320) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 7449960491) (lf 765686706262540296) (lf 7449960491) (lf 7449960491)) (node (lf 3309861) (lf 882803388063350834) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355901063) (lf 3408225) (lf 13355901063) (lf 13355901063)) (node (lf 128654337392778) (lf 10201464856) (lf 128654337392778) (lf 128654337392778)) (node (lf 15034073292) (lf 1004418175020449804) (lf 15034073292) (lf 15034073292)) (node (lf 139104933028083) (lf 1098955282677268492) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 113259295359110) (lf 113262784528400) (lf 113259295359110) (lf 113259295359110)) (node (lf 93696104730989123407757334) (lf 9150593952646429409308) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1126021967331868874) (lf 1044926379995160614) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 16846250203) (lf 7231925398996240449556) (lf 16846250203) (lf 16846250203))) (node (node (lf 12282159251) (lf 13691805772) (lf 12282159251) (lf 12282159251)) (node (lf 1597507) (lf 136354475212896) (lf 1597507) (lf 1597507)) (node (lf 7852630117) (lf 1044957722384859206) (lf 7852630117) (lf 7852630117)) (node (lf 3187075) (lf 129749620293668) (lf 3187075) (lf 3187075))) (node (node (lf 846764701413179532) (lf 119859854573658) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1908937) (lf 9298167937122211463254) (lf 1908937) (lf 1908937)) (node (lf 62129722712141) (lf 7305676339897124077576) (lf 62129722712141) (lf 62129722712141)) (node (lf 3522863) (lf 9003074055346641010738) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 1098989367538040888) (lf 1597573)) (node (lf 2214830097) (lf 1134992876326060048) (lf 2214830097) (lf 2214830097)) (node (lf 8634004080183119200394) (lf 1004384089891045384) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7584210991) (lf 7231970428395444469768) (lf 7584210991) (lf 7584210991))) (node (node (lf 2885787659) (lf 3309933) (lf 2885787659) (lf 2885787659)) (node (lf 6863008549520194945170) (lf 8043744270026546003992) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14161584277) (lf 909808494965243924) (lf 14161584277) (lf 14161584277)) (node (lf 7986667575) (lf 9002857861673805905932) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161191059) (lf 1008913529116033048) (lf 14161191059) (lf 14161191059)) (node (lf 33539064422427) (lf 119858847760436) (lf 33539064422427) (lf 33539064422427)) (node (lf 1826911) (lf 1044957721042681906) (lf 1826911) (lf 1826911)) (node (lf 141304224719037) (lf 7305793440084505690132) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 88520954912905) (lf 16913031292) (lf 88520954912905) (lf 88520954912905)) (node (lf 8412634141899923931268) (lf 8043681235024925491252) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040927463) (lf 1099005860212703327) (lf 16040927463) (lf 16040927463)) (node (lf 3326221) (lf 1062964968028782628) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1409392645) (lf 3162443) (lf 9003074060844199149628) (lf 1409392645)) (node (lf 1400995) (lf 918833285130780688) (lf 1400995) (lf 1400995)) (node (lf 13758980237) (lf 1004411577682149384) (lf 13758980237) (lf 13758980237)) (node (lf 7852679219) (lf 7748542312855034740744) (lf 7852679219) (lf 7852679219))) (node (node (lf 1155085) (lf 3252619) (lf 1155085) (lf 1155085)) (node (lf 33538930286629) (lf 123155772080156) (lf 33538930286629) (lf 33538930286629)) (node (lf 16577650887) (lf 122607492284452) (lf 16577650887) (lf 16577650887)) (node (lf 70926621024313) (lf 9002956940865608237068) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 10268876947) (lf 927848736091652124) (lf 10268876947) (lf 10268876947)) (node (lf 1126003273486385306) (lf 112163608428616) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 942181) (lf 127558314950712) (lf 942181) (lf 942181)) (node (lf 974943) (lf 8707908119275567382548) (lf 974943) (lf 974943))) (node (node (lf 14698111123) (lf 107214464221236) (lf 14698111123) (lf 14698111123)) (node (lf 8486466157489772093634) (lf 8265060189303468556360) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13282196222757368004680) (lf 6272559592575707807752) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3522841) (lf 7231925411090868355114) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4764803079) (lf 3359063) (lf 8707908146763358076998) (lf 4764803079)) (node (lf 1368201) (lf 9150287705672744402968) (lf 1368201) (lf 1368201)) (node (lf 16040714443) (lf 765688908842614796) (lf 16040714443) (lf 16040714443)) (node (lf 9224480056519836713138) (lf 8707529812508821061644) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 112160656171140) (lf 3441023) (lf 112160656171140) (lf 112160656171140)) (node (lf 134153036538034) (lf 9298059818845317169180) (lf 134153036538034) (lf 134153036538034)) (node (lf 16711950537) (lf 134148203995172) (lf 16711950537) (lf 16711950537)) (node (lf 8389615723) (lf 6936723450620822208532) (lf 8389615723) (lf 8389615723))) (node (node (lf 1677910035) (lf 13087703092) (lf 1677910035) (lf 1677910035)) (node (lf 12685058205) (lf 123159127523406) (lf 12685058205) (lf 12685058205)) (node (lf 1892515) (lf 1044942872669577284) (lf 1892515) (lf 1892515)) (node (lf 8658067569) (lf 891810587452260388) (lf 8658067569) (lf 8658067569))) (node (node (lf 86322065875085) (lf 963882483530252364) (lf 86322065875085) (lf 86322065875085)) (node (lf 110514274869385) (lf 8265105227498765598796) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040960235) (lf 882780298319003656) (lf 16040960235) (lf 16040960235)) (node (lf 3227943) (lf 1098976173398360114) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13745036271623) (lf 3514795) (lf 13745036271623) (lf 13745036271623)) (node (lf 61026049810471) (lf 819738698689396760) (lf 61026049810471) (lf 61026049810471)) (node (lf 50033618214931) (lf 1062926485121916940) (lf 50033618214931) (lf 50033618214931)) (node (lf 16443662517) (lf 7231889365801174908940) (lf 16443662517) (lf 16443662517))) (node (node (lf 1224988445433233416) (lf 123158389325840) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 135801968320663) (lf 12214255662) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956382669815962) (lf 1098969576328912934) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2072701) (lf 9002812830075578630164) (lf 2072701) (lf 2072701))) (node (node (lf 14429905047) (lf 14362894422) (lf 14429905047) (lf 14429905047)) (node (lf 680003) (lf 138555109113976) (lf 680003) (lf 680003)) (node (lf 7852564517) (lf 1099000917913403462) (lf 7852564517) (lf 7852564517)) (node (lf 3285391) (lf 1044938474622779428) (lf 3285391) (lf 3285391))) (node (node (lf 221199) (lf 1117015865977405536) (lf 221199) (lf 221199)) (node (lf 58829174317131) (lf 1135026961187209306) (lf 58829174317131) (lf 58829174317131)) (node (lf 13429734148749317144652) (lf 9002776794681489833992) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3424565) (lf 1044938474622779448) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 90117) (lf 3211577) (lf 945863679390810168) (lf 90117)) (node (lf 1319063) (lf 1135043458626453624) (lf 1319063) (lf 1319063)) (node (lf 99740291179273090748661770) (lf 1135043453861691504) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 139104127590605) (lf 8560090965708674318344) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9739988966106397196292) (lf 3260771) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 63225878454323) (lf 7600869289869380583448) (lf 63225878454323) (lf 63225878454323)) (node (lf 14698602707) (lf 747678908379611156) (lf 14698602707) (lf 14698602707)) (node (lf 16712114357) (lf 9002812825677532119052) (lf 16712114357) (lf 16712114357))) (node (node (lf 1543675923) (lf 138551552344080) (lf 1543675923) (lf 1543675923)) (node (lf 1107986125593821334) (lf 14362001454) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6107537437) (lf 1004418177033715754) (lf 6107537437) (lf 6107537437)) (node (lf 8658067573) (lf 945837291111645204) (lf 8658067573) (lf 8658067573))) (node (node (lf 31337759301641) (lf 15033172035) (lf 31337759301641) (lf 31337759301641)) (node (lf 1613893) (lf 918844280247222318) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 1062960569982378058) (lf 16443613413) (lf 16443613413)) (node (lf 3408135) (lf 1062957271447273508) (lf 3408135) (lf 3408135)))) (node (node (node (lf 1204363) (lf 3293509) (lf 1099008059235991608) (lf 1204363)) (node (lf 10805813401) (lf 13422362640) (lf 10805813401) (lf 10805813401)) (node (lf 59928551710789) (lf 1004393985495842824) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040911055) (lf 9002857859474782650376) (lf 16040911055) (lf 16040911055))) (node (node (lf 5033517067) (lf 3441009) (lf 5033517067) (lf 5033517067)) (node (lf 1482805) (lf 9298140881439586730008) (lf 1482805) (lf 1482805)) (node (lf 16443285653) (lf 1044957719029415956) (lf 16443285653) (lf 16443285653)) (node (lf 16577880247) (lf 9002893890470824935436) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161436819) (lf 10469269532) (lf 14161436819) (lf 14161436819)) (node (lf 103916399648939) (lf 109963377180726) (lf 103916399648939) (lf 103916399648939)) (node (lf 1843423) (lf 122608163455032) (lf 1843423) (lf 1843423)) (node (lf 1153060609606975676) (lf 7748524305053594992660) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1269787) (lf 113262784528430) (lf 1269787) (lf 1269787)) (node (lf 47833655336967) (lf 9298077846437966217268) (lf 47833655336967) (lf 47833655336967)) (node (lf 16040911015) (lf 630578717038575624) (lf 16040911015) (lf 16040911015)) (node (lf 3522833) (lf 7231889380094826070054) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4630814725) (lf 3359055) (lf 8560199085085080240196) (lf 4630814725)) (node (lf 10773348927598900822020) (lf 117655261069328) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13758931085) (lf 1044909887320743944) (lf 13758931085) (lf 13758931085)) (node (lf 7718199347) (lf 8707809033486695284744) (lf 7718199347) (lf 7718199347))) (node (node (lf 9887797105876965343236) (lf 3506553) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 64325255864341) (lf 927827290380156956) (lf 64325255864341) (lf 64325255864341)) (node (lf 1761481) (lf 108858027065380) (lf 1761481) (lf 1761481)) (node (lf 13872528070710125199416) (lf 801722100888141844) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 99516339658901) (lf 1008913529384468508) (lf 99516339658901) (lf 99516339658901)) (node (lf 68723570860061) (lf 13422690376) (lf 68723570860061) (lf 68723570860061)) (node (lf 876579) (lf 1004410481660166204) (lf 876579) (lf 876579)) (node (lf 2105583) (lf 846767993437601828) (lf 2105583) (lf 2105583))) (node (node (lf 1286173) (lf 900827140340645946) (lf 1286173) (lf 1286173)) (node (lf 1646665) (lf 8043744296414825070664) (lf 1646665) (lf 1646665)) (node (lf 16712016073) (lf 7305577260705321746440) (lf 16712016073) (lf 16712016073)) (node (lf 3473695) (lf 9002857878166480322602) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9597689991) (lf 3178845) (lf 9003056054142271029322) (lf 9597689991)) (node (lf 1400875) (lf 102264782405656) (lf 1400875) (lf 1400875)) (node (lf 8781650092016033906830) (lf 846753702135431180) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 66528306044981) (lf 846753699786424332) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 3154239499) (lf 107212852920336) (lf 3154239499) (lf 3154239499)) (node (lf 1499191) (lf 8043708243428550230044) (lf 1499191) (lf 1499191)) (node (lf 6107586635) (lf 1004406082137194534) (lf 6107586635) (lf 6107586635)) (node (lf 8255135803) (lf 765693304271880212) (lf 8255135803) (lf 8255135803))) (node (node (lf 5838659603) (lf 13422362659) (lf 5838659603) (lf 5838659603)) (node (lf 516155) (lf 14362214486) (lf 516155) (lf 516155)) (node (lf 1990819) (lf 1098986069003329604) (lf 1990819) (lf 1990819)) (node (lf 17249050873) (lf 1098976173398310948) (lf 17249050873) (lf 17249050873))) (node (node (lf 103914654638221) (lf 1135020368882270286) (lf 103914654638221) (lf 103914654638221)) (node (lf 13490512009) (lf 8265105228598277226574) (lf 13490512009) (lf 13490512009)) (node (lf 16040943787) (lf 1062924286098178056) (lf 16040943787) (lf 16040943787)) (node (lf 3244331) (lf 9002893911361545863218) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 155659) (lf 3391803) (lf 945864778902454328) (lf 155659)) (node (lf 1269903) (lf 900803493189845008) (lf 1269903) (lf 1269903)) (node (lf 129206509478091) (lf 122608700391487) (lf 129206509478091) (lf 129206509478091)) (node (lf 138554371817676) (lf 882780298319167496) (lf 138554371817676) (lf 138554371817676))) (node (node (lf 13490004103) (lf 3211625) (lf 13490004103) (lf 13490004103)) (node (lf 92487031301390908245950482) (lf 9150395792063801491480) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14698569875) (lf 81370236256276) (lf 14698569875) (lf 14698569875)) (node (lf 9298276040563618513076) (lf 909804095509299212) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 5570224147) (lf 13087473688) (lf 5570224147) (lf 5570224147)) (node (lf 66524279119897) (lf 16643981358) (lf 66524279119897) (lf 66524279119897)) (node (lf 8389402653) (lf 1098971775352168490) (lf 8389402653) (lf 8389402653)) (node (lf 8389566525) (lf 7231970434992514236436) (lf 8389566525) (lf 8389566525))) (node (node (lf 31338296188937) (lf 917571) (lf 31338296188937) (lf 31338296188937)) (node (lf 11953940559313576148996) (lf 981897974504865838) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1892455) (lf 1044957723190165586) (lf 1892455) (lf 1892455)) (node (lf 3260681) (lf 1062958370958917668) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597587) (lf 3227975) (lf 8560181066288524214332) (lf 1597587)) (node (lf 1843361) (lf 14630469648) (lf 1843361) (lf 1843361)) (node (lf 59928551710733) (lf 74773166489608) (lf 59928551710733) (lf 59928551710733)) (node (lf 13577380161132323242088) (lf 8560172030501967134728) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13624254603) (lf 3539313) (lf 13624254603) (lf 13624254603)) (node (lf 64325255864371) (lf 9298275989428408090648) (lf 64325255864371) (lf 64325255864371)) (node (lf 47834326425623) (lf 1098959680724000788) (lf 47834326425623) (lf 47834326425623)) (node (lf 9150697582724241866934) (lf 9002902897670079692812) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10182728842672787832836) (lf 107212853067804) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 138001394393259) (lf 12214730806) (lf 138001394393259) (lf 138001394393259)) (node (lf 1843297) (lf 108858027065400) (lf 1843297) (lf 1843297)) (node (lf 1056891) (lf 7748542319452104507412) (lf 1056891) (lf 1056891))) (node (node (lf 3959644179) (lf 13087146030) (lf 3959644179) (lf 3959644179)) (node (lf 98530627489893313900199942) (lf 8043708257722201391158) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870068535266164902) (lf 7305541231908302716936) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3277077) (lf 882796790993584166) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10000375941) (lf 3539279) (lf 8707908145663846449220) (lf 10000375941)) (node (lf 56628003266567) (lf 1135030259721961488) (lf 56628003266567) (lf 56628003266567)) (node (lf 1695823) (lf 1098953083654496264) (lf 1695823) (lf 1695823)) (node (lf 16443662547) (lf 666609713080860684) (lf 16443662547) (lf 16443662547))) (node (node (lf 112710479093899) (lf 3391869) (lf 112710479093899) (lf 112710479093899)) (node (lf 64324987297813) (lf 8043591149838238384156) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101255833) (lf 115455096930340) (lf 15101255833) (lf 15101255833)) (node (lf 141303956283625) (lf 891794094777729044) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12147957909) (lf 376867) (lf 12147957909) (lf 12147957909)) (node (lf 1423205656064065564) (lf 119860458373196) (lf 1423205656064065564) (lf 1423205656064065564)) (node (lf 1925349) (lf 1099000917242314812) (lf 1925349) (lf 1925349)) (node (lf 2056415) (lf 945849385739436068) (lf 2056415) (lf 2056415))) (node (node (lf 18143888187405) (lf 963880284506996808) (lf 18143888187405) (lf 18143888187405)) (node (lf 57729259970569) (lf 9298140907827865796680) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742795) (lf 8707529810309797806088) (lf 7315742795) (lf 7315742795)) (node (lf 3195173) (lf 9002893906963499352106) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208351879) (lf 3342685) (lf 9003074072938827055186) (lf 11208351879)) (node (lf 10994736881380117200906) (lf 117657945423896) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 15101173961) (lf 1004411577950584844) (lf 15101173961) (lf 15101173961)) (node (lf 13724918087124272316468) (lf 945832893064970252) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 5301985295) (lf 102265520603152) (lf 5301985295) (lf 5301985295)) (node (lf 65424633258023) (lf 981870488190664732) (lf 65424633258023) (lf 65424633258023)) (node (lf 50033349713947) (lf 1004413778718703654) (lf 50033349713947) (lf 50033349713947)) (node (lf 16980598971) (lf 9002776801278559600660) (lf 16980598971) (lf 16980598971))) (node (node (lf 10268893319) (lf 13690830883) (lf 10268893319) (lf 10268893319)) (node (lf 2105533) (lf 136354072559706) (lf 2105533) (lf 2105533)) (node (lf 7852597349) (lf 945864779774967878) (lf 7852597349) (lf 7852597349)) (node (lf 2105593) (lf 111055640920100) (lf 2105593) (lf 2105593))) (node (node (lf 846764701413228692) (lf 1117010368419266646) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 15638012101) (lf 9150566958536455831630) (lf 15638012101) (lf 15638012101)) (node (lf 9224444023324234301610) (lf 9002758780282980319240) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3408175) (lf 9002920932959310135346) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1138821) (lf 3522875) (lf 945866977925742648) (lf 1138821)) (node (lf 999887088542466190) (lf 85764994203664) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 129207314800843) (lf 630578720997998600) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584211051) (lf 1044909887320424456) (lf 7584211051) (lf 7584211051))) (node (node (lf 900803497552822404) (lf 3178861) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 133602945179827) (lf 9298059816646293913624) (lf 133602945179827) (lf 133602945179827)) (node (lf 2007251) (lf 1004410478975811604) (lf 2007251) (lf 2007251)) (node (lf 8121147447) (lf 1098955282677432332) (lf 8121147447) (lf 8121147447))) (node (node (lf 10134659219) (lf 963859940656201752) (lf 10134659219) (lf 10134659219)) (node (lf 1405189058262892568) (lf 112162266251316) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 1567320846489042972) (lf 1004410480989077554) (lf 1567320846489042972) (lf 1567320846489042972)) (node (lf 139105067245757) (lf 8560136008302017871892) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 84122774184073) (lf 16643981379) (lf 84122774184073) (lf 84122774184073)) (node (lf 15369609413) (lf 819754095744565300) (lf 15369609413) (lf 15369609413)) (node (lf 7047274535) (lf 1099000918718709842) (lf 7047274535) (lf 7047274535)) (node (lf 3244301) (lf 1062960569982205988) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1409359877) (lf 3375433) (lf 8707809062073997606972) (lf 1409359877)) (node (lf 352291) (lf 16912449552) (lf 352291) (lf 352291)) (node (lf 7315496973) (lf 882780300131205128) (lf 7315496973) (lf 7315496973)) (node (lf 1657395039200706664) (lf 7748524298456525225992) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 13624369291) (lf 3277173) (lf 13624369291) (lf 13624369291)) (node (lf 29140480991253) (lf 109961632350236) (lf 29140480991253) (lf 29140480991253)) (node (lf 14430134471) (lf 122606686879780) (lf 14430134471) (lf 14430134471)) (node (lf 66528440295481) (lf 9002920912068589207564) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10182836931263069331460) (lf 900827138327379996) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 846779546229620890) (lf 113262180548666) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1843361) (lf 115455096930360) (lf 1843361) (lf 1843361)) (node (lf 1007735) (lf 8560235087493820203028) (lf 1007735) (lf 1007735))) (node (node (lf 10537361547) (lf 918833290969448500) (lf 10537361547) (lf 10537361547)) (node (lf 127008023060679) (lf 7527172404258653405242) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642313) (lf 8707493781512778776584) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424537) (lf 8707755006783841157158) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1105927) (lf 3277139) (lf 8560235114981610897478) (lf 1105927)) (node (lf 12282290311) (lf 7895909108658213191704) (lf 12282290311) (lf 12282290311)) (node (lf 12322920488879339945998) (lf 76972189581324) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16846315731) (lf 7453151215494289850380) (lf 16846315731) (lf 16846315731))) (node (node (lf 112159649513604) (lf 3359103) (lf 112159649513604) (lf 112159649513604)) (node (lf 134702322573461) (lf 7527172387765978988572) (lf 134702322573461) (lf 134702322573461)) (node (lf 2040009) (lf 129749620351012) (lf 2040009) (lf 2040009)) (node (lf 1153058410315284712) (lf 1062930883167944724) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 12147925125) (lf 12080021539) (lf 12147925125) (lf 12147925125)) (node (lf 103916399665309) (lf 138552156323916) (lf 103916399665309) (lf 103916399665309)) (node (lf 1925351) (lf 1004413780731969604) (lf 1925351) (lf 1925351)) (node (lf 1153058960071049438) (lf 97860293378084) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 4093878293) (lf 109964249923656) (lf 4093878293) (lf 4093878293)) (node (lf 13490512069) (lf 7896134317226884448332) (lf 13490512069) (lf 13490512069)) (node (lf 8255266891) (lf 801715503818375176) (lf 8255266891) (lf 8255266891)) (node (lf 3326245) (lf 891810587452309554) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13356032135) (lf 3440993) (lf 13356032135) (lf 13356032135)) (node (lf 1053944578863022218) (lf 136349643374616) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 15034073288) (lf 1044912086343999500) (lf 15034073288) (lf 15034073288)) (node (lf 16712114419) (lf 6936723446222775697420) (lf 16712114419) (lf 16712114419))) (node (node (lf 9346855575561) (lf 117660831105040) (lf 9346855575561) (lf 9346855575561)) (node (lf 100617327796375) (lf 1134992876326748188) (lf 100617327796375) (lf 100617327796375)) (node (lf 999919527894007962) (lf 1044957720237375526) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 16846250171) (lf 7305712375291212873748) (lf 16846250171) (lf 16846250171))) (node (node (lf 14429642899) (lf 13825761358) (lf 14429642899) (lf 14429642899)) (node (lf 565315) (lf 138553498501216) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 1062958370959122502) (lf 7315693637) (lf 7315693637)) (node (lf 3219847) (lf 134148203675684) (lf 3219847) (lf 3219847))) (node (node (lf 270359) (lf 1117012567442522202) (lf 270359) (lf 270359)) (node (lf 1646729) (lf 1008926170815397978) (lf 1646729) (lf 1646729)) (node (lf 68727060930661) (lf 7453250292487068925960) (lf 68727060930661) (lf 68727060930661)) (node (lf 3162419) (lf 882808885621522488) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1138823) (lf 3178821) (lf 1062964968028782648) (lf 1138823)) (node (lf 6509830173) (lf 376848) (lf 6509830173) (lf 6509830173)) (node (lf 8634058123378647646346) (lf 74771018842120) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7449960527) (lf 7305757404690416893960) (lf 7449960527) (lf 7449960527))) (node (node (lf 5033271307) (lf 3342701) (lf 5033271307) (lf 5033271307)) (node (lf 8929061901273753084066) (lf 8265105198911463276568) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 16443400341) (lf 1004413777510744084) (lf 16443400341) (lf 16443400341)) (node (lf 16712130803) (lf 7305793435686459179020) (lf 16712130803) (lf 16712130803))) (node (node (lf 12013723795) (lf 89620399128600) (lf 12013723795) (lf 12013723795)) (node (lf 32439015923739) (lf 123157382692916) (lf 32439015923739) (lf 32439015923739)) (node (lf 794719) (lf 1062972119552196658) (lf 794719) (lf 794719)) (node (lf 141304224653501) (lf 7453367392674450538516) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10805780629) (lf 107214463729710) (lf 10805780629) (lf 10805780629)) (node (lf 1630279) (lf 9298059832039456702516) (lf 1630279) (lf 1630279)) (node (lf 16577798375) (lf 1099005867393450088) (lf 16577798375) (lf 16577798375)) (node (lf 3375377) (lf 1098993765584617508) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2483134469) (lf 3244363) (lf 7453376426261984362564) (lf 2483134469)) (node (lf 1466531) (lf 1008905279020367888) (lf 1466531) (lf 1466531)) (node (lf 130305886871749) (lf 909801897895477256) (lf 130305886871749) (lf 130305886871749)) (node (lf 7986896979) (lf 8560199052099731406856) (lf 7986896979) (lf 7986896979))) (node (node (lf 42332338626571) (lf 3375481) (lf 42332338626571) (lf 42332338626571)) (node (lf 33538930286613) (lf 10469900316) (lf 33538930286613) (lf 33538930286613)) (node (lf 14430036119) (lf 6375800868) (lf 14430036119) (lf 14430036119)) (node (lf 13872528070710259515496) (lf 8707908114877520871436) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 99516339626131) (lf 963877533110681628) (lf 99516339626131) (lf 99516339626131)) (node (lf 1126002723126591642) (lf 113263120072776) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 876647) (lf 129749620613176) (lf 876647) (lf 876647)) (node (lf 909407) (lf 9003056024455457079316) (lf 909407) (lf 909407))) (node (node (lf 12550627467) (lf 981891933365026870) (lf 12550627467) (lf 12550627467)) (node (lf 7896134315035445444742) (lf 9298077857433082495048) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136904835915977) (lf 6567707497755597504520) (lf 136904835915977) (lf 136904835915977)) (node (lf 3440925) (lf 9002812842170206535722) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4764852231) (lf 3424599) (lf 9003056051943247773766) (lf 4764852231)) (node (lf 1908903) (lf 9297861658262689251352) (lf 1908903) (lf 1908903)) (node (lf 13893197967) (lf 801717705861644300) (lf 13893197967) (lf 13893197967)) (node (lf 2007157) (lf 9002677717688710758412) (lf 2007157) (lf 2007157))) (node (node (lf 1171471) (lf 3473791) (lf 1171471) (lf 1171471)) (node (lf 1098981675319574676) (lf 7600977378459460927516) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 15101141145) (lf 134155384815652) (lf 15101141145) (lf 15101141145)) (node (lf 8389615707) (lf 7231871355800711905300) (lf 8389615707) (lf 8389615707))) (node (node (lf 1677910023) (lf 12215148598) (lf 1677910023) (lf 1677910023)) (node (lf 16980091061) (lf 13825343566) (lf 16980091061) (lf 16980091061)) (node (lf 1990891) (lf 1044957722250641476) (lf 1990891) (lf 1990891)) (node (lf 8658067553) (lf 909824986230177828) (lf 8658067553) (lf 8658067553))) (node (node (lf 103914386186389) (lf 1117004870861127756) (lf 103914386186389) (lf 103914386186389)) (node (lf 1646791) (lf 9298122895628379537484) (lf 1646791) (lf 1646791)) (node (lf 16846266603) (lf 891787497707962376) (lf 16846266603) (lf 16846266603)) (node (lf 3260711) (lf 9002857882564526833714) (lf 3260711) (lf 3260711)))) (node (node (node (lf 40133315338247) (lf 3539297) (lf 40133315338247) (lf 40133315338247)) (node (lf 11142328850567594852366) (lf 1008889885857529880) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12470512453668972421186) (lf 1098955282677751820) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 139104933028069) (lf 7305676342096147333132) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1224996691971784716) (lf 10939662352) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 100617260679318) (lf 12482723886) (lf 100617260679318) (lf 100617260679318)) (node (lf 6510305357) (lf 1099000915765919782) (lf 6510305357) (lf 6510305357)) (node (lf 68727732084845) (lf 846758097833099284) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 7896026202252887867526) (lf 14631067738) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1614019) (lf 819754091852234798) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 945866978798223434) (lf 6778560549) (lf 6778560549)) (node (lf 3293443) (lf 1062952873400696868) (lf 3293443) (lf 3293443))) (node (node (lf 188431) (lf 1135030264486920288) (lf 188431) (lf 188431)) (node (lf 58829979639883) (lf 9298276025712291807322) (lf 58829979639883) (lf 58829979639883)) (node (lf 13429788193594314408012) (lf 801715504221143048) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3359031) (lf 1062952873400696888) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 155653) (lf 3277113) (lf 1044942872669356088) (lf 155653)) (node (lf 1319055) (lf 702645106632753168) (lf 1319055) (lf 1319055)) (node (lf 99740291233316286277107722) (lf 122604673818632) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1135037413930598604) (lf 8707664918298619166728) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 9740205138888510980100) (lf 3309923) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 32439284424723) (lf 8043591147639215128600) (lf 32439284424723) (lf 32439284424723)) (node (lf 16309215443) (lf 1004393986301149204) (lf 16309215443) (lf 16309215443)) (node (lf 16980549861) (lf 846753699786588172) (lf 16980549861) (lf 16980549861))) (node (node (lf 1812111379) (lf 878287699444989976) (lf 1812111379) (lf 1812111379)) (node (lf 31339772813337) (lf 14630469678) (lf 31339772813337) (lf 31339772813337)) (node (lf 8389353501) (lf 1044928579018416170) (lf 8389353501) (lf 8389353501)) (node (lf 8658067565) (lf 1044916484390191124) (lf 8658067565) (lf 8658067565))) (node (node (lf 18143619751945) (lf 15033983072) (lf 18143619751945) (lf 18143619751945)) (node (lf 11953940561512800755778) (lf 927851479636181038) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 15906676933) (lf 1098989367538212938) (lf 15906676933) (lf 15906676933)) (node (lf 3457287) (lf 1098986069003108388) (lf 3457287) (lf 3457287)))) (node (node (node (lf 1335435) (lf 3342661) (lf 7305793462074738245692) (lf 1335435)) (node (lf 1319069) (lf 13690830864) (lf 1319069) (lf 1319069)) (node (lf 42336231399437) (lf 1004396184519131144) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407344877774) (lf 7305793433487435923464) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 9597722763) (lf 3457393) (lf 9597722763) (lf 9597722763)) (node (lf 33538930286643) (lf 9150593950447406153752) (lf 33538930286643) (lf 33538930286643)) (node (lf 134154513055892) (lf 1062930883168165908) (lf 134154513055892) (lf 134154513055892)) (node (lf 16577781975) (lf 7748524300655548481548) (lf 16577781975) (lf 16577781975))) (node (node (lf 7748434236364146507923) (lf 10940022812) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916399648923) (lf 113261912113206) (lf 103916399648923) (lf 103916399648923)) (node (lf 1827035) (lf 107756703440952) (lf 1827035) (lf 1827035)) (node (lf 1153060609606910140) (lf 8560181044298291658772) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1946378259) (lf 117660831105070) (lf 1946378259) (lf 1946378259)) (node (lf 47834057990151) (lf 8043708256622689763380) (lf 47834057990151) (lf 47834057990151)) (node (lf 16577781959) (lf 630578718380752904) (lf 16577781959) (lf 16577781959)) (node (lf 3178773) (lf 801731996895559718) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9463472261) (lf 3440975) (lf 8707773037675025088580) (lf 9463472261)) (node (lf 10773348927598900822020) (lf 1135024762163740688) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15906480269) (lf 1044957718224109576) (lf 15906480269) (lf 15906480269)) (node (lf 111830139851395719213236274) (lf 8707908112678497615880) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 9887797112474236461066) (lf 3539321) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 33538661720085) (lf 981870486713909276) (lf 33538661720085) (lf 33538661720085)) (node (lf 2040023) (lf 122608834625572) (lf 2040023) (lf 2040023)) (node (lf 136905775554793) (lf 81367618846740) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10537345173) (lf 107212853608476) (lf 10537345173) (lf 10537345173)) (node (lf 68723570810909) (lf 136352864600136) (lf 68723570810909) (lf 68723570810909)) (node (lf 942115) (lf 1004411581171810364) (lf 942115) (lf 942115)) (node (lf 2105567) (lf 1062940778772611108) (lf 2105567) (lf 2105567))) (node (node (lf 15944730714125) (lf 981891933633462330) (lf 15944730714125) (lf 15944730714125)) (node (lf 57729259987013) (lf 8265105225299742343240) (lf 57729259987013) (lf 57729259987013)) (node (lf 1117020816129425608) (lf 7453151213295266594824) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3490079) (lf 7305793452179133595690) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10134560903) (lf 3244381) (lf 9003074068540780544074) (lf 10134560903)) (node (lf 58827831894059) (lf 109961363914776) (lf 58827831894059) (lf 58827831894059)) (node (lf 13893214409) (lf 882782499154460684) (lf 13893214409) (lf 13893214409)) (node (lf 68727329300533) (lf 882782497342259212) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 5301723147) (lf 1335312) (lf 5301723147) (lf 5301723147)) (node (lf 31339772796967) (lf 8043744272225569259548) (lf 31339772796967) (lf 31339772796967)) (node (lf 6107586587) (lf 882796792805621798) (lf 6107586587) (lf 6107586587)) (node (lf 16980599027) (lf 6936741465019331723284) (lf 16980599027) (lf 16980599027))) (node (node (lf 5838659591) (lf 13423108168) (lf 5838659591) (lf 5838659591)) (node (lf 516151) (lf 136353804124246) (lf 516151) (lf 516151)) (node (lf 8929278100447367282850) (lf 1099000917779185732) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249050849) (lf 103358120001572) (lf 17249050849) (lf 17249050849))) (node (node (lf 103914386137229) (lf 981902379597906006) (lf 103914386137229) (lf 103914386137229)) (node (lf 1646789) (lf 963883577471844430) (lf 1646789) (lf 1646789)) (node (lf 16846250187) (lf 1098953083654012936) (lf 16846250187) (lf 16846250187)) (node (lf 3309867) (lf 8560181060790966075442) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 286739) (lf 3440955) (lf 1044943972181000248) (lf 286739)) (node (lf 1826971) (lf 981868287690473488) (lf 1826971) (lf 1826971)) (node (lf 113813212455051) (lf 122609103093823) (lf 113813212455051) (lf 113813212455051)) (node (lf 1135037413930598604) (lf 891787497708126216) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10268778629) (lf 3260777) (lf 10268778629) (lf 10268778629)) (node (lf 92487031319405306755432466) (lf 9297969744653746339864) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 133605092909203) (lf 1004406080929234964) (lf 133605092909203) (lf 133605092909203)) (node (lf 8121147507) (lf 945832893065134092) (lf 8121147507) (lf 8121147507))) (node (node (lf 3422773267) (lf 878304192119652376) (lf 3422773267) (lf 3422773267)) (node (lf 1405154423445291032) (lf 16912449582) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 8389238813) (lf 1099000916034355242) (lf 8389238813) (lf 8389238813)) (node (lf 8389500989) (lf 7305757411287486660628) (lf 8389500989) (lf 8389500989))) (node (node (lf 10330320810210796666888) (lf 1597552) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 11953940561512599404548) (lf 1008919572671741998) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7449944167) (lf 1062964968028889170) (lf 7449944167) (lf 7449944167)) (node (lf 3293449) (lf 1098987168514752548) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7158066364012550996100) (lf 3260743) (lf 7748542341442337062972) (lf 7158066364012550996100)) (node (lf 1335331) (lf 15033171984) (lf 1335331) (lf 1335331)) (node (lf 7315497029) (lf 122604673761288) (lf 7315497029) (lf 7315497029)) (node (lf 1657386792662171752) (lf 8707745983091911983112) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 11476787339) (lf 3424627) (lf 11476787339) (lf 11476787339)) (node (lf 33538661834789) (lf 10469359644) (lf 33538661834789) (lf 33538661834789)) (node (lf 12618104422856248672326) (lf 1098959680724262932) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2039929) (lf 7748542315054057996300) (lf 2039929) (lf 2039929))) (node (node (lf 10182836931263069331474) (lf 878300893853155356) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 138001394393243) (lf 136351656640566) (lf 138001394393243) (lf 138001394393243)) (node (lf 8657838113) (lf 122608834625592) (lf 8657838113) (lf 8657838113)) (node (lf 1056887) (lf 8560199058696801173524) (lf 1056887) (lf 1056887))) (node (node (lf 3959644171) (lf 136352529055790) (lf 3959644171) (lf 3959644171)) (node (lf 98531217785703672605851654) (lf 8265123229802647207990) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908841) (lf 7453115184498247565320) (lf 1908841) (lf 1908841)) (node (lf 3293461) (lf 7453367402570055188518) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13221601413) (lf 3162451) (lf 9003056050843736145988) (lf 13221601413)) (node (lf 10847144907794593103878) (lf 85772107743256) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 61028197556295) (lf 1099000913752653832) (lf 61028197556295) (lf 61028197556295)) (node (lf 16443662515) (lf 666609714423037964) (lf 16443662515) (lf 16443662515))) (node (node (lf 112710479093893) (lf 3416479) (lf 112710479093893) (lf 112710479093893)) (node (lf 93091568025196665124454420) (lf 8264952078723155656732) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1843401) (lf 122609640030244) (lf 1843401) (lf 1843401)) (node (lf 17249018101) (lf 909808493555646484) (lf 17249018101) (lf 17249018101))) (node (node (lf 99516339626117) (lf 1335342) (lf 99516339626117) (lf 99516339626117)) (node (lf 12685107381) (lf 123158993305676) (lf 12685107381) (lf 12685107381)) (node (lf 1990885) (lf 891820484734795844) (lf 1990885) (lf 1990885)) (node (lf 2023663) (lf 1044928579017981988) (lf 2023663) (lf 2023663))) (node (node (lf 2214830093) (lf 981894683016511560) (lf 2214830093) (lf 2214830093)) (node (lf 1477237857281687620) (lf 9150593976835685220424) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 7315742763) (lf 9002677715489687502856) (lf 7315742763) (lf 7315742763)) (node (lf 3227941) (lf 8560181056392919564330) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13355835527) (lf 3318163) (lf 9003074085033454960744) (lf 13355835527)) (node (lf 102266058326154) (lf 119856968712216) (lf 102266058326154) (lf 102266058326154)) (node (lf 123159128408264) (lf 909804096918732812) (lf 123159128408264) (lf 123159128408264)) (node (lf 13724936101522781798452) (lf 1044912086343516172) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 13892706443) (lf 109964249595920) (lf 13892706443) (lf 13892706443)) (node (lf 65424633159703) (lf 9150566931048665137180) (lf 65424633159703) (lf 65424633159703)) (node (lf 120410684874907) (lf 945847187588923430) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846315739) (lf 801722101290909716) (lf 16846315739) (lf 16846315739))) (node (node (lf 12282175639) (lf 13691543628) (lf 12282175639) (lf 12282175639)) (node (lf 2105505) (lf 138553095848026) (lf 2105505) (lf 2105505)) (node (lf 7047258181) (lf 1004418178912763974) (lf 7047258181) (lf 7047258181)) (node (lf 2105569) (lf 115454224302116) (lf 2105569) (lf 2105569))) (node (node (lf 846764701413228684) (lf 1135024766928781398) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 13490495625) (lf 8265123247394833252438) (lf 13490495625) (lf 13490495625)) (node (lf 1941613) (lf 765686707202113544) (lf 1941613) (lf 1941613)) (node (lf 3457327) (lf 9002956961756329164850) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1204357) (lf 3277117) (lf 1044946171204288568) (lf 1204357)) (node (lf 1318945) (lf 981870486713761808) (lf 1318945) (lf 1318945)) (node (lf 8634058124478226456770) (lf 666607515869544456) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7584211047) (lf 1062924286098341896) (lf 7584211047) (lf 7584211047))) (node (node (lf 1138699) (lf 3244397) (lf 1138699) (lf 1138699)) (node (lf 102816619585683) (lf 8043699234030272217112) (lf 102816619585683) (lf 102816619585683)) (node (lf 1728661) (lf 891794096455729172) (lf 1728661) (lf 1728661)) (node (lf 7986896983) (lf 7748479264659274694668) (lf 7986896983) (lf 7986896983))) (node (node (lf 10403094675) (lf 963877532842246168) (lf 10403094675) (lf 10403094675)) (node (lf 1531963) (lf 113261777895476) (lf 1531963) (lf 1531963)) (node (lf 1567320846086275100) (lf 1004411580500721714) (lf 1567320846086275100) (lf 1567320846086275100)) (node (lf 139105067180221) (lf 8707709960891962720276) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10268893333) (lf 16644595832) (lf 10268893333) (lf 10268893333)) (node (lf 13758931077) (lf 7527172400960118521908) (lf 13758931077) (lf 13758931077)) (node (lf 7986798631) (lf 1062977062656868447) (lf 7986798631) (lf 7986798631)) (node (lf 3260685) (lf 1098989367538040868) (lf 3260685) (lf 3260685)))) (node (node (node (lf 2483101701) (lf 3424585) (lf 9002956967253887303740) (lf 2483101701)) (node (lf 417827) (lf 113254932529168) (lf 417827) (lf 417827)) (node (lf 13758980293) (lf 1004410478170505224) (lf 13758980293) (lf 13758980293)) (node (lf 1990771) (lf 8707754990291166740488) (lf 1990771) (lf 1990771))) (node (node (lf 13624500363) (lf 3309941) (lf 13624500363) (lf 13624500363)) (node (lf 64324987412517) (lf 117658213859356) (lf 64324987412517) (lf 64324987412517)) (node (lf 16577650899) (lf 122606955348004) (lf 16577650899) (lf 16577650899)) (node (lf 70926621122665) (lf 8560235083095773691916) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 86321931657363) (lf 918823944650850332) (lf 86321931657363) (lf 86321931657363)) (node (lf 1126003273486450858) (lf 123157785346106) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 843877) (lf 122609640030264) (lf 843877) (lf 843877)) (node (lf 1007727) (lf 8707809040083765051412) (lf 1007727) (lf 1007727))) (node (node (lf 12550643867) (lf 981891933230809140) (lf 12550643867) (lf 12550643867)) (node (lf 127008023109831) (lf 8043681238323460374586) (lf 127008023109831) (lf 127008023109831)) (node (lf 108807751488355205487820872) (lf 9002641686692668473352) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3473689) (lf 8707809049979369701414) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1006706695) (lf 3293523) (lf 8707809067571555745862) (lf 1006706695)) (node (lf 15503646887) (lf 8043483061248158040088) (lf 15503646887) (lf 15503646887)) (node (lf 12322920488879339913230) (lf 122604942032908) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16846315699) (lf 7748299120674179547148) (lf 16846315699) (lf 16846315699))) (node (node (lf 112160656171146) (lf 3383707) (lf 112160656171146) (lf 112160656171146)) (node (lf 134702859460757) (lf 8043681221830785957916) (lf 134702859460757) (lf 134702859460757)) (node (lf 1646745) (lf 129749620613156) (lf 1646745) (lf 1646745)) (node (lf 2056315) (lf 1098959680723779604) (lf 2056315) (lf 2056315))) (node (node (lf 6641530511650192507012) (lf 12080930868) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 139100906021045) (lf 117661569302606) (lf 139100906021045) (lf 139100906021045)) (node (lf 1990887) (lf 945863680263340100) (lf 1990887) (lf 1990887)) (node (lf 2105473) (lf 846774590507466788) (lf 2105473) (lf 2105473))) (node (node (lf 4093878285) (lf 1117002671837872200) (lf 4093878285) (lf 4093878285)) (node (lf 13490512069) (lf 8043708269816829296716) (lf 13490512069) (lf 13490512069)) (node (lf 7181262891) (lf 74770549080072) (lf 7181262891) (lf 7181262891)) (node (lf 3162407) (lf 1044932977064607794) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7305658333200028598407) (lf 3473761) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1053944578863022218) (lf 138548666662936) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 15034056904) (lf 1044957718492545036) (lf 15034056904) (lf 15034056904)) (node (lf 136905641320629) (lf 8707610877302113878028) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 18143082815497) (lf 119859854393360) (lf 18143082815497) (lf 18143082815497)) (node (lf 135801968418983) (lf 9298275991627431346204) (lf 135801968418983) (lf 135801968418983)) (node (lf 1126021967331868826) (lf 1062940778773078054) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 16846119099) (lf 8560090972305744085012) (lf 16846119099) (lf 16846119099))) (node (node (lf 12282159239) (lf 13826023502) (lf 12282159239) (lf 12282159239)) (node (lf 581699) (lf 16643981424) (lf 581699) (lf 581699)) (node (lf 7315693605) (lf 1062972120894373958) (lf 7315693605) (lf 7315693605)) (node (lf 3227907) (lf 882808885621522468) (lf 3227907) (lf 3227907))) (node (node (lf 270351) (lf 1135026965952036954) (lf 270351) (lf 270351)) (node (lf 1663051) (lf 9150593986731289870426) (lf 1663051) (lf 1663051)) (node (lf 68727060930637) (lf 8560054936911655288840) (lf 68727060930637) (lf 68727060930637)) (node (lf 3227955) (lf 891816085010481208) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1204359) (lf 3195205) (lf 1098993765584617528) (lf 1204359)) (node (lf 2214797329) (lf 12080021520) (lf 2214797329) (lf 2214797329)) (node (lf 8634058124478159274122) (lf 74773166325768) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449927727) (lf 7453331357280361742344) (lf 7449927727) (lf 7449927727))) (node (node (lf 2885804043) (lf 3285391) (lf 2885804043) (lf 2885804043)) (node (lf 8929043885775664726162) (lf 9298122867041077215256) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 2007237) (lf 945837291984273428) (lf 2007237) (lf 2007237)) (node (lf 16712130791) (lf 7453367388276404027404) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161207443) (lf 107212585173016) (lf 14161207443) (lf 14161207443)) (node (lf 67623924949035) (lf 12080513076) (lf 67623924949035) (lf 67623924949035)) (node (lf 778331) (lf 1098976173398417458) (lf 778331) (lf 778331)) (node (lf 139104664527037) (lf 8560172037099036901396) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10268876937) (lf 107214866432046) (lf 10268876937) (lf 10268876937)) (node (lf 47834058006599) (lf 8043699249423435006004) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638257863) (lf 1099008059235991647) (lf 15638257863) (lf 15638257863)) (node (lf 3440913) (lf 1062977062656868388) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4630618117) (lf 3260747) (lf 8560181070686570725444) (lf 4630618117)) (node (lf 1315079680977813508) (lf 1008916274136809488) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 112713566560397) (lf 1004413776705437704) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986896947) (lf 8707773004689676255240) (lf 7986896947) (lf 7986896947))) (node (node (lf 42333143932939) (lf 3424633) (lf 42333143932939) (lf 42333143932939)) (node (lf 64325524332597) (lf 136349911810076) (lf 64325524332597) (lf 64325524332597)) (node (lf 135804116066455) (lf 14965735460) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872528070710259515448) (lf 9003056020057410568204) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10537312403) (lf 981870486713819164) (lf 10537312403) (lf 10537312403)) (node (lf 1548349) (lf 117661166649416) (lf 1548349) (lf 1548349)) (node (lf 942183) (lf 134148203995192) (lf 942183) (lf 942183)) (node (lf 115457138689183988937637950) (lf 9003074038853966594068) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14698111115) (lf 1008913531129298998) (lf 14698111115) (lf 14698111115)) (node (lf 8486430125394151096454) (lf 7896134315027861192776) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16712016103) (lf 666607515399782408) (lf 16712016103) (lf 16712016103)) (node (lf 3490077) (lf 882798990016839722) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4764917767) (lf 3473751) (lf 9003074066341757288518) (lf 4764917767)) (node (lf 15637733513) (lf 10200924184) (lf 15637733513) (lf 15637733513)) (node (lf 16040714439) (lf 1004400582834143244) (lf 16040714439) (lf 16040714439)) (node (lf 68727597867123) (lf 765688905285795852) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1140973579) (lf 3506559) (lf 1140973579) (lf 1140973579)) (node (lf 134152566751380) (lf 7896125283639350624284) (lf 134152566751380) (lf 134152566751380)) (node (lf 16711950489) (lf 1004396186532397094) (lf 16711950489) (lf 16711950489)) (node (lf 8389615675) (lf 8707610881700160389140) (lf 8389615675) (lf 8389615675))) (node (node (lf 3691192343) (lf 13087719478) (lf 3691192343) (lf 3691192343)) (node (lf 16980091037) (lf 136353267253326) (lf 16980091037) (lf 16980091037)) (node (lf 1925315) (lf 1062957271447273535) (lf 1925315) (lf 1925315)) (node (lf 8658034801) (lf 945853783786012708) (lf 8658034801) (lf 8658034801))) (node (node (lf 103914386186381) (lf 963883583041880142) (lf 103914386186381) (lf 103914386186381)) (node (lf 15638012103) (lf 8265123241897275113548) (lf 15638012103) (lf 15638012103)) (node (lf 15906726091) (lf 909801896485879816) (lf 15906726091) (lf 15906726091)) (node (lf 3309863) (lf 7305793456577180106802) (lf 3309863) (lf 3309863)))) (node (node (node (lf 40133852209159) (lf 3162467) (lf 40133852209159) (lf 40133852209159)) (node (lf 11142328850567594819598) (lf 1116976278525034520) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12470404365078690807826) (lf 1099000914021089292) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16980582645) (lf 801717703244398604) (lf 16980582645) (lf 16980582645))) (node (node (lf 1224996691971784712) (lf 13087146000) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 135252212596902) (lf 13422362670) (lf 135252212596902) (lf 135252212596902)) (node (lf 8389402715) (lf 882798991828877354) (lf 8389402715) (lf 8389402715)) (node (lf 8389615733) (lf 882786895388934164) (lf 8389615733) (lf 8389615733))) (node (node (lf 1253401) (lf 14631329882) (lf 1253401) (lf 1253401)) (node (lf 1630403) (lf 918833285130780718) (lf 1630403) (lf 1630403)) (node (lf 15906709733) (lf 1004418179181199434) (lf 15906709733) (lf 15906709733)) (node (lf 3318163) (lf 1098981670956531748) (lf 3318163) (lf 3318163))) (node (node (lf 778263) (lf 136352529055856) (lf 778263) (lf 778263)) (node (lf 50033081278475) (lf 1117015860944175200) (lf 50033081278475) (lf 50033081278475)) (node (lf 13429788191944845590604) (lf 7231925392399170682888) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3424567) (lf 1098981670956531768) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 90119) (lf 3326265) (lf 1062957271447273528) (lf 90119)) (node (lf 1826977) (lf 10200743952) (lf 1826977) (lf 1826977)) (node (lf 99740291233317385788735498) (lf 122605479125012) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 138554371817700) (lf 9002812823478508863496) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 9740205143286557491204) (lf 3342691) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 63225878470707) (lf 8264952076524132401176) (lf 63225878470707) (lf 63225878470707)) (node (lf 14430134419) (lf 1004396185324437524) (lf 14430134419) (lf 14430134419)) (node (lf 16980549813) (lf 882782497342423052) (lf 16980549813) (lf 16980549813))) (node (node (lf 3422724115) (lf 10939990040) (lf 3422724115) (lf 3422724115)) (node (lf 66524279136309) (lf 15033172014) (lf 66524279136309) (lf 66524279136309)) (node (lf 8389402701) (lf 1044957720505810986) (lf 8389402701) (lf 8389402701)) (node (lf 8389566573) (lf 1062930883168108564) (lf 8389566573) (lf 8389566573))) (node (node (lf 31338296188949) (lf 917539) (lf 31338296188949) (lf 31338296188949)) (node (lf 11953832472922519257092) (lf 981894675969933358) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16443547845) (lf 1099000918181838922) (lf 16443547845) (lf 16443547845)) (node (lf 3211529) (lf 945864778902454308) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597579) (lf 3162439) (lf 8560172059089269456956) (lf 1597579)) (node (lf 15100813469) (lf 13825064976) (lf 15100813469) (lf 15100813469)) (node (lf 7315497035) (lf 801715506838388744) (lf 7315497035) (lf 7315497035)) (node (lf 62129856946281) (lf 7453367386077380771848) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10403029131) (lf 3482023) (lf 10403029131) (lf 10403029131)) (node (lf 31339638579237) (lf 9298167903037351002136) (lf 31339638579237) (lf 31339638579237)) (node (lf 1761367) (lf 1062930883168428052) (lf 1761367) (lf 1761367)) (node (lf 16577781943) (lf 8560181039900245147660) (lf 16577781943) (lf 16577781943))) (node (node (lf 1220629) (lf 10469531676) (lf 1220629) (lf 1220629)) (node (lf 138001394393267) (lf 117659958689846) (lf 138001394393267) (lf 138001394393267)) (node (lf 1827031) (lf 107758515421240) (lf 1827031) (lf 1827031)) (node (lf 1139548161054703804) (lf 8707754996888236507156) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 3959660571) (lf 119859854393390) (lf 3959660571) (lf 3959660571)) (node (lf 56630687883271) (lf 8265123228703135580212) (lf 56630687883271) (lf 56630687883271)) (node (lf 16577781927) (lf 6936606350433440595976) (lf 16577781927) (lf 16577781927)) (node (lf 3195157) (lf 6936777503711955402790) (lf 3195157) (lf 3195157)))) (node (node (node (lf 10000343173) (lf 3457359) (lf 8560235113882099269700) (lf 10000343173)) (node (lf 1368103) (lf 1008926169741606928) (lf 1368103) (lf 1368103)) (node (lf 130305886822541) (lf 1062924286098661384) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577896691) (lf 9003056017858387312648) (lf 16577896691) (lf 16577896691))) (node (node (lf 9887797112474035109892) (lf 3187075) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 64325524299813) (lf 7527082315773431414812) (lf 64325524299813) (lf 64325524299813)) (node (lf 1761433) (lf 111057050353700) (lf 1761433) (lf 1761433)) (node (lf 16712130805) (lf 846758097832935444) (lf 16712130805) (lf 16712130805))) (node (node (lf 99516071190661) (lf 1116999920441557020) (lf 99516071190661) (lf 99516071190661)) (node (lf 1423205656064114740) (lf 138551887888456) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 106994141370981130044981282) (lf 1004418178241675324) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056439) (lf 801734195516096548) (lf 2056439) (lf 2056439))) (node (node (lf 1946378261) (lf 1008913531397734458) (lf 1946378261) (lf 1946378261)) (node (lf 40136939708425) (lf 8265123239698251857992) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925227) (lf 7748299118475156291592) (lf 1925227) (lf 1925227)) (node (lf 3522847) (lf 8560172049193664806954) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208302727) (lf 3277149) (lf 8707908153360427843666) (lf 11208302727)) (node (lf 10994520702000933650442) (lf 112160387203096) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 15101190349) (lf 1004410478438940684) (lf 15101190349) (lf 15101190349)) (node (lf 13724936103172250681444) (lf 891789696731217932) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 3154239495) (lf 1597456) (lf 3154239495) (lf 3154239495)) (node (lf 31339772698647) (lf 963856089681149980) (lf 31339772698647) (lf 31339772698647)) (node (lf 8255135819) (lf 1004410480183771174) (lf 8255135819) (lf 8255135819)) (node (lf 16980599019) (lf 7231889370199221420052) (lf 16980599019) (lf 16980599019))) (node (node (lf 5838921751) (lf 13422362691) (lf 5838921751) (lf 5838921751)) (node (lf 516143) (lf 123159932829786) (lf 516143) (lf 516143)) (node (lf 1876069) (lf 909835982755938374) (lf 1876069) (lf 1876069)) (node (lf 2105597) (lf 107756703383588) (lf 2105597) (lf 2105597))) (node (node (lf 6936696433977169445004) (lf 1008923977362178134) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 15638012101) (lf 9298122896727891165262) (lf 15638012101) (lf 15638012101)) (node (lf 16846250155) (lf 7231871349203642138632) (lf 16846250155) (lf 16846250155)) (node (lf 3326251) (lf 8707755013380910923826) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473723) (lf 1062958370958917688) (lf 77978150488493595035746308)) (node (lf 1237135) (lf 1008889885857349648) (lf 1237135) (lf 1237135)) (node (lf 129207314784459) (lf 122609640030271) (lf 129207314784459) (lf 129207314784459)) (node (lf 138554371768524) (lf 909801896486043656) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 13490004101) (lf 3309929) (lf 13490004101) (lf 13490004101)) (node (lf 102816619602099) (lf 819738702581776408) (lf 102816619602099) (lf 102816619602099)) (node (lf 8929206034056095482002) (lf 882786895388991508) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147495) (lf 1044912086343680012) (lf 8121147495) (lf 8121147495))) (node (node (lf 5570256915) (lf 900827138058944536) (lf 5570256915) (lf 5570256915)) (node (lf 1405189058262908980) (lf 100067638165556) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 1567320846489043020) (lf 122607492333618) (lf 1567320846489043020) (lf 1567320846489043020)) (node (lf 114852675792889672658419772) (lf 7453331363877431509012) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10330428900450345598996) (lf 16643981347) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 13758963909) (lf 1117005965339246638) (lf 13758963909) (lf 13758963909)) (node (lf 7986815079) (lf 1062972121699680338) (lf 7986815079) (lf 7986815079)) (node (lf 3326217) (lf 945866977925742628) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1089541) (lf 3293511) (lf 8560199080687033729084) (lf 1089541)) (node (lf 303139) (lf 917520) (lf 303139) (lf 303139)) (node (lf 5167947789) (lf 1004406080123928584) (lf 5167947789) (lf 5167947789)) (node (lf 1657395039200723052) (lf 9002893888271801679880) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 13624270987) (lf 3178869) (lf 13624270987) (lf 13624270987)) (node (lf 33538661834773) (lf 98966515908636) (lf 33538661834773) (lf 33538661834773)) (node (lf 12618104422856248672278) (lf 1099000914557960212) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 66528440393833) (lf 8560199054298754662412) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10182836929063844724740) (lf 878301993364799516) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 138001260109995) (lf 138550679928886) (lf 138001260109995) (lf 138001260109995)) (node (lf 1585337444088922144) (lf 111057050353720) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 1056879) (lf 8707773011286746021908) (lf 1056879) (lf 1056879))) (node (node (lf 6107389979) (lf 138551552344110) (lf 6107389979) (lf 6107389979)) (node (lf 98531217821732469624815622) (lf 9298167919530025418806) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642343) (lf 7748263089678137262088) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326229) (lf 8560172046994641551398) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13221666949) (lf 3195219) (lf 9003074065242245660740) (lf 13221666949)) (node (lf 10847144912192639614982) (lf 6641530511643681980440) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 43435743043599) (lf 666609717040283660) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577880275) (lf 6936642381429482881036) (lf 16577880275) (lf 16577880275))) (node (node (lf 85771370446980) (lf 3441021) (lf 85771370446980) (lf 85771370446980)) (node (lf 103915996995733) (lf 810733702350274588) (lf 103915996995733) (lf 103915996995733)) (node (lf 2040033) (lf 127550328922148) (lf 2040033) (lf 2040033)) (node (lf 16712114409) (lf 945837291111481364) (lf 16712114409) (lf 16712114409))) (node (node (lf 10537312389) (lf 548910) (lf 10537312389) (lf 10537312389)) (node (lf 12685107357) (lf 13691125836) (lf 12685107357) (lf 12685107357)) (node (lf 1876163) (lf 1004411581708681284) (lf 1876163) (lf 1876163)) (node (lf 2023647) (lf 1062942977795899428) (lf 2023647) (lf 2023647))) (node (node (lf 33537050976269) (lf 1008916280780783688) (lf 33537050976269) (lf 33537050976269)) (node (lf 1477237857281687560) (lf 9298167929425630068808) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 7449960523) (lf 747672307484622856) (lf 7449960523) (lf 7449960523)) (node (lf 3260709) (lf 846774590507515954) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11208417415) (lf 3375457) (lf 11208417415) (lf 11208417415)) (node (lf 128655344099490) (lf 123155503644696) (lf 128655344099490) (lf 128655344099490)) (node (lf 13826097352) (lf 945832893937762316) (lf 13826097352) (lf 13826097352)) (node (lf 13724936103172250566708) (lf 1062926485121433612) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 13892706439) (lf 112163272884240) (lf 13892706439) (lf 13892706439)) (node (lf 93696104730989123407855638) (lf 1008892085954936860) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003407790235) (lf 1004418176765280294) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846315707) (lf 6936777493816350752788) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429659287) (lf 13690830915) (lf 14429659287) (lf 14429659287)) (node (lf 17181409440) (lf 15033303136) (lf 17181409440) (lf 17181409440)) (node (lf 7047258149) (lf 1044943972181205062) (lf 7047258149) (lf 7047258149)) (node (lf 3162371) (lf 127550328602660) (lf 3162371) (lf 3162371))) (node (node (lf 846763051944411276) (lf 1008926176385433690) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 128106595131529) (lf 9150566962934502342742) (lf 128106595131529) (lf 128106595131529)) (node (lf 68727060930667) (lf 7231889363602151653384) (lf 68727060930667) (lf 68727060930667)) (node (lf 3506479) (lf 9003056040948131495986) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 1062960569982206008) (lf 1335429)) (node (lf 2214830105) (lf 1008892084880637968) (lf 2214830105) (lf 2214830105)) (node (lf 8043708269824413548682) (lf 666607518017028104) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584211023) (lf 1098953083654176776) (lf 7584211023) (lf 7584211023))) (node (node (lf 1812045835) (lf 3260781) (lf 1812045835) (lf 1812045835)) (node (lf 133603213631667) (lf 9298077831044803428376) (lf 133603213631667) (lf 133603213631667)) (node (lf 16443400389) (lf 1004411578487455764) (lf 16443400389) (lf 16443400389)) (node (lf 7986896951) (lf 8560136003903971360780) (lf 7986896951) (lf 7986896951))) (node (node (lf 12013707411) (lf 981891931351760920) (lf 12013707411) (lf 12013707411)) (node (lf 33539064487979) (lf 117659824472116) (lf 33539064487979) (lf 33539064487979)) (node (lf 1567320846488928284) (lf 1004418177570586674) (lf 1567320846488928284) (lf 1567320846488928284)) (node (lf 141304224719085) (lf 9002857866071852417044) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10268893321) (lf 16912769148) (lf 10268893321) (lf 10268893321)) (node (lf 15369543813) (lf 7600959377255090946100) (lf 15369543813) (lf 15369543813)) (node (lf 6912794663) (lf 1062977070374420584) (lf 6912794663) (lf 6912794663)) (node (lf 3293453) (lf 1044950569250865188) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630585349) (lf 3490121) (lf 8707908141265799938108) (lf 4630585349)) (node (lf 1368227) (lf 136347495284752) (lf 1368227) (lf 1368227)) (node (lf 15906480331) (lf 891787499385962504) (lf 15906480331) (lf 15906480331)) (node (lf 7852679251) (lf 9002902895471056437256) (lf 7852679251) (lf 7852679251))) (node (node (lf 7453250302387237781643) (lf 3342709) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64324987412501) (lf 119857237147676) (lf 64324987412501) (lf 64324987412501)) (node (lf 14430134423) (lf 97860763140132) (lf 14430134423) (lf 14430134423)) (node (lf 66528306077753) (lf 8707809035685718540300) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 99516071190675) (lf 918841536836894748) (lf 99516071190675) (lf 99516071190675)) (node (lf 1126003273486450842) (lf 12483166266) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 876645) (lf 127550328922168) (lf 876645) (lf 876645)) (node (lf 974959) (lf 9002956945263654748180) (lf 974959) (lf 974959))) (node (node (lf 14698127515) (lf 1008913530995081268) (lf 14698127515) (lf 14698127515)) (node (lf 118211393151111) (lf 8043699260418551283784) (lf 118211393151111) (lf 118211393151111)) (node (lf 13282160193960349040712) (lf 666607514057605128) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3490073) (lf 801734195918815274) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2617319431) (lf 3342675) (lf 9002956972751445442630) (lf 2617319431)) (node (lf 1035927981061849222) (lf 8264843990133075312664) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13893198023) (lf 1004393985764278284) (lf 13893198023) (lf 13893198023)) (node (lf 16309182643) (lf 8559955859918876213260) (lf 16309182643) (lf 16309182643))) (node (node (lf 918820095354028164) (lf 3408255) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 103366241173652) (lf 8265042150715703230492) (lf 103366241173652) (lf 103366241173652)) (node (lf 2039961) (lf 129757338239012) (lf 2039961) (lf 2039961)) (node (lf 8389615731) (lf 747678905762365460) (lf 8389615731) (lf 8389615731))) (node (node (lf 1237015) (lf 12080144436) (lf 1237015) (lf 1237015)) (node (lf 139100906021021) (lf 119860592590926) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892547) (lf 1004418178778546244) (lf 1892547) (lf 1892547)) (node (lf 8658067577) (lf 882803388063301668) (lf 8658067577) (lf 8658067577))) (node (node (lf 85835946946058649289785356) (lf 1135017070347386952) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 128106595147973) (lf 8043744298613848326220) (lf 128106595147973) (lf 128106595147973)) (node (lf 109412288176133265261412394) (lf 846751500763168776) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3211559) (lf 1062947375842525234) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1122313) (lf 3490145) (lf 1122313) (lf 1122313)) (node (lf 25841409253391) (lf 810731499300438040) (lf 25841409253391) (lf 25841409253391)) (node (lf 1728595) (lf 1062926485121654796) (lf 1728595) (lf 1728595)) (node (lf 16980549875) (lf 765688906225369100) (lf 16980549875) (lf 16980549875))) (node (node (lf 10035172900632860393480) (lf 123156241842192) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 135801968418967) (lf 12080021550) (lf 135801968418967) (lf 135801968418967)) (node (lf 1126021967331803290) (lf 1062972118746890278) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 9298289549712696230074) (lf 8707664924895688933396) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14429642887) (lf 14362632278) (lf 14429642887) (lf 14429642887)) (node (lf 614467) (lf 16912449648) (lf 614467) (lf 614467)) (node (lf 7852564549) (lf 1098987168514957382) (lf 7852564549) (lf 7852564549)) (node (lf 3260675) (lf 909830483788398628) (lf 3260675) (lf 3260675))) (node (node (lf 221207) (lf 123158389456992) (lf 221207) (lf 221207)) (node (lf 50033081294923) (lf 1117012562409291866) (lf 50033081294923) (lf 50033081294923)) (node (lf 110016824881924623630630988) (lf 8707628889501600137224) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3277107) (lf 909830483788398648) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1335431) (lf 3227973) (lf 1062977062656868408) (lf 1335431)) (node (lf 6509830169) (lf 12214255632) (lf 6509830169) (lf 6509830169)) (node (lf 1679437) (lf 122604673597448) (lf 1679437) (lf 1679437)) (node (lf 7449731119) (lf 8560136001704948105224) (lf 7449731119) (lf 7449731119))) (node (node (lf 2885902347) (lf 3375473) (lf 2885902347) (lf 2885902347)) (node (lf 8929061900174174208146) (lf 8265123213309972791320) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1613973) (lf 1004418175557320724) (lf 1613973) (lf 1613973)) (node (lf 16712130743) (lf 8560172032700990390284) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013756563) (lf 1116999920173121560) (lf 12013756563) (lf 12013756563)) (node (lf 94905178124558541550665754) (lf 136351522422836) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778327) (lf 1098976173398679602) (lf 778327) (lf 778327)) (node (lf 1153060609606975724) (lf 8707745989688981749780) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10805780617) (lf 109964249595950) (lf 10805780617) (lf 10805780617)) (node (lf 43435608825863) (lf 8265060178308352278580) (lf 43435608825863) (lf 43435608825863)) (node (lf 15638257831) (lf 1099008066416705644) (lf 15638257831) (lf 15638257831)) (node (lf 3457297) (lf 1099005860212703268) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2483200005) (lf 3293515) (lf 8707755023276515573828) (lf 2483200005)) (node (lf 1315106070263537698) (lf 1117002666804314128) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 130305886871693) (lf 945830694914506760) (lf 130305886871693) (lf 130305886871693)) (node (lf 8255332435) (lf 9002920909869565952008) (lf 8255332435) (lf 8255332435))) (node (node (lf 42333143965709) (lf 3449251) (lf 42333143965709) (lf 42333143965709)) (node (lf 31339638464533) (lf 138548935098396) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798001593970114710) (lf 107758515421220) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872496543863466164280) (lf 9003074034455920082956) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12147925139) (lf 981891931620196380) (lf 12147925139) (lf 12147925139)) (node (lf 33539064504349) (lf 119860189937736) (lf 33539064504349) (lf 33539064504349)) (node (lf 843811) (lf 134155384815672) (lf 843811) (lf 843811)) (node (lf 2105595) (lf 801731996492808228) (lf 2105595) (lf 2105595))) (node (node (lf 14698373275) (lf 100066497790006) (lf 14698373275) (lf 14698373275)) (node (lf 8486466154191170060422) (lf 8043708267617806041160) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257865) (lf 6936642379230459625480) (lf 15638257865) (lf 15638257865)) (node (lf 3359007) (lf 1062942977796014122) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4765048839) (lf 3490135) (lf 8560235117180634153034) (lf 4765048839)) (node (lf 1908873) (lf 98966247473176) (lf 1908873) (lf 1908873)) (node (lf 13893165199) (lf 76972189745164) (lf 13893165199) (lf 13893165199)) (node (lf 68727329415221) (lf 801717702841630732) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 3154255887) (lf 3539327) (lf 3154255887) (lf 3154255887)) (node (lf 1098981675319574676) (lf 9298077833243826683932) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1117015867253129368) (lf 1004400584578973734) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 8255332411) (lf 9002758786880050085908) (lf 8255332411) (lf 8255332411))) (node (node (lf 5838675991) (lf 12483584058) (lf 5838675991) (lf 5838675991)) (node (lf 139100905971869) (lf 119861129461846) (lf 139100905971869) (lf 139100905971869)) (node (lf 1925283) (lf 1062957271447494724) (lf 1925283) (lf 1925283)) (node (lf 8658034785) (lf 1044932977064558628) (lf 8658034785) (lf 8658034785))) (node (node (lf 88521223348365) (lf 1008919579315667022) (lf 88521223348365) (lf 88521223348365)) (node (lf 13490512009) (lf 9298140910026889052236) (lf 13490512009) (lf 13490512009)) (node (lf 15906726059) (lf 945830694041714696) (lf 15906726059) (lf 15906726059)) (node (lf 3326247) (lf 8560172053591711318066) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13745036271621) (lf 3195235) (lf 13745036271621) (lf 13745036271621)) (node (lf 1466419) (lf 6862999526919656341528) (lf 1466419) (lf 1466419)) (node (lf 12470512451469747699730) (lf 81370236092436) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 139104933028021) (lf 6936777489418304241676) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1224996691971768328) (lf 136350381572112) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 135252212596886) (lf 13690830894) (lf 135252212596886) (lf 135252212596886)) (node (lf 6510305309) (lf 1004410480452206634) (lf 6510305309) (lf 6510305309)) (node (lf 8389615725) (lf 891794094777892884) (lf 8389615725) (lf 8389615725))) (node (node (lf 13745439023113) (lf 15033172003) (lf 13745439023113) (lf 13745439023113)) (node (lf 1663171) (lf 1008905279020367918) (lf 1663171) (lf 1663171)) (node (lf 16443580645) (lf 1044946171204460618) (lf 16443580645) (lf 16443580645)) (node (lf 3326211) (lf 891820483057057828) (lf 3326211) (lf 3326211))) (node (node (lf 86441664369572614215221262) (lf 138549404860528) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 99740291233317385855918146) (lf 1135030259722092640) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 13429788193594314358860) (lf 7305712368694143107080) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3506487) (lf 891820483057057848) (lf 3506487) (lf 3506487)))))))
set_option maxRecDepth 524288 in
private def p34712 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x148422a440186ee1002202c37708090ffe1bb83fe89030de4240518f8472463a85ec525217945662ea9158a25b0dfc89651338cae44ca890c37f2241435e1b990d6a33b15d487f510580d2441286ac23b21a9446e1b1911aa24f0dfc893511386ea444a88cc37b223143161bd90c4a147013485144638a52118a136c23904d909c611c827084df08e4137439986f60e62278c52509e110761bf841c882f0dfc20b441586fe105212bc23704ad421e0569086853308ec14c429d84760a72247c381091d0efe1be83be897f149c25f42a184760a8214dc23b05350a7e11d829e84eb08e413a43c186fa0f021dec37d07790ee61be83b887770df41dd441986fe106220dc37f083513e629284f889eb149427a44f38a4a13ca27bc52509ed41fe1bf907ea3170df48c54273847209ca0f8c23b03e1424e0269092a33715fc345519990e61ece45f87b2a32f01041c551958aaa1a2a42fc87910bd1ff645f87fca32719ac1c59191904622d28c7c0ad04e146363d688b48b4f169c2cf86d2a31701cc2d483c087170dcc1c551898dd21c8a19ac6eb066914be28d852ea30f05b417d518590e622f645f88bca307460c0e981d51b41460e6df81d11b4d46063f9881aa2ff1d043a3871ea2fb0dcc020812f229e0e2a8bdc04b217545e6100820903411f9e40b87e6a2ef081c10881a0a2eb45c4111820903d545ce2d385a30ea50a2e11a828aa2e3088c0d0516f8dd60cda881c5cd0466440a8b6c76706dd1e36436878ca15f08a41ad836e8fd342bc3f4516b81be09f28b4c5950c7a0bac2a3824f0f02221a8b3c6eb067145960da81ec84e717a405a8272a2c715b42dc42678466026413351618b9a1754822515d846602641354e9d9d3a45742108ea0a2bf0f2c2b6838aa2bb109c74e4eb188b2107274eceb1085a3a728adc03d0719456611980a304d50e362b9838c8ee310c42b985cd06e608cc04c803d0ee1208e4368822a2af042401f82cb21a24556865812e8f5b21b43d651538b061c74345515186e610bc0e890d7222a453e41287af902e1eba8a6c42d085e36ca8a5c54b0a9a1bda8a4c76d04560dba8a3c7670e49451630c836701be09ea450c8cb119a22828a1c571006a42ca8a0c5750b9a08cc04c90ff04d244fe85387c8a27b2d2c3b18752a2770df42948527078144e605182688fe7231c3f95137969a17d45b95135a26a15e42ba904ea26b3e0c2b88f84a267048c24742ef86ca0bba898c787103944be01b8388a25b02ac20b512b91aa1fa2894c631215e210a5a5c6e70dca159206cc4ff1695035606a801301b1449e0558418a24b1ba439251238c3218c2890c0ab0835447e2be911d8bba182243bc87910ed446e37181af063d44660278398a22f19f439141f18cae048c14e41ef83de08040f851038a8e440c2fe5115856e041c09842438ade090a889c59700be0eba888d075221f0214886c7cb0f0f23243c350b3845e0b1c122488b90360e2a3b9c81d0ee6222c859510b912a1f32884c707086617f2883c82710350e161b98384a20b153c2a483df0779440e44988c710f94406383866ca1ff08bc01d8244a1fb172c2fc50fb82fa024a87cc04501a543de1b9838ca1eb17342fc50f383ca033a878c0cf03b2077c10950ef871243b62fe90eb903e225645c8894a1d3078c06750e7887a034a872c2c721c71c24336477d90461df43f0c7d120e91de63bc88b30cd91dc613587e10ee2206c1c650e18d5205e417f50db814e436a41cc839118e206a86fc44b08dd437641c88c70f91090601e82330af6090286dc01b0026029404990d98332064c10950d78aee01041c650d58caa1bd414f50d3821204c2868c57905960912867c3790c6e042424050cd8262432e3e787ab913a1eaa864c0c71072231c3c850c78d8a1b2c3a950c5809a0e62861c15f0d220644860c6c1217f1edc43c88c2a17b1ba427a50bb8152033a85cc3f10b8a17fe36486d10ea517ee2ff85370bf542de2e584270bf942d62b587870f1a1dcc3be88b1111e19ac859c53d0b71428e1bd8443214542a60548270a107055401180ce8fab045408982128e5316e485487d48e4f1c9c39f87288fbf08ec16990828f031e043ef482f90da20ba84bd0970fc142c639e863111a642be46a889ea15b231c41c48278ee2209a855c8272153231c44450a7918e1f82852c70d0bf9428e1f28398900f1e0440348538ef2214a850c5910759427e2dc909d8ee6222a849c58121251fde3bc87f690531dcc414509b8bfa426641c9097918e224a84ac7590c611f5e46487d6a1270dec1f38443073120fe3be883ea123231c3ea47f58fea1f8e45c87e2a11f164c2dc508d90ea1e7e453879e8c1f05cc0bb802c8c17183c2a5860a82e305d40b8802ca11705ac0b4802ca113037c07e5087846e09b2842c3bf08ca0f02841c1170c9a0a72840c429085e400283fc1b3036e106a83ec7450e860df41bf8462a0f741ec80b8431200141ee2158425200d41de2b586b70ccd41d61178240852f08dc2aa829704ad41ce83a907320ee3df41538fdaa0eb41d415e82a505723d8a83cc73f036a0cda83bc2ab05823d52839d07320eb41d415882c71ea541d67b982ad1fb141ce7b28fcf056a3ff2838c06b00de084a1c3c373070d41be8379071006200d47255071a0de36dc01d8da0a0df00cc01c803f1b45) (ReplayFast.packedGroup 6 0x18b28fcc0eb23f1490611080e1248214ba952c0350af20b04951c08725434434122529f80ae00dc0439131070d4a760af875f2537087c0c787b3253321cc2975297837e1bd427a5295834e4a4e36e831ea42708849095291871e1292947c2210a5d4a360af8691095d4a2e222860aa513202c44352878fa61f12942c27f0cb60b7a941c62b114a1cf2940c57b071549fe4398875117a229436087370c5549f60b8802d05220bfa93dc6170c5d44de89b8b6ea4df0c2493742f18612057434982f0a4f349dc5b684ff157d49de27e850b156d49d60bc84be94b713f452d52738d221af2938c15d02be2c9a937c15d24d50476090811d042549b62fa8b78a4d71d7c8ebc21f23ad49a60da8212a4cf06d419c5265836e103c27b520981024822903caab09fa2a8214bc297240d469607691a4a463059c91852638b8a0982930c0a924bd487690e8388a4bf177c138525d836a45ba92dd22f037e46ec19c52598416463c19c520f84321d6405f920ea40722049015257877e118a0a4c139029200b292ac8530901494e90280faa4a308848e7d1cf01f9493e02280cea223146c0af91110a5d491e92381b90531493602b824ea49702040c8524783e2491c14d52498bce09d2923c65509e949163a390d505fd490e0238092a483114c91fc84710e948f60fc831ea4770a0488d523985020c7a91bc48f094943be10e90eea46b0e041bf84f2a46706dc09e848b03d210e427952318d320bba917c411245b06f427b51df803a0552422d1df108948ae3df884aa453059c34c90f0a2a3454407e522790161faa912c7b30f09488e02580cea3df1154229859123de1012910c7991049487e13580570ef61f928ecc30523b148762dc921ba13a207290cc047221200b290bc5a5077d46ee138826d0bd246ea90ac85b10e547a68f48452a427038407d5211a3a60e2a877c61701c243ba907c5f523d5483642c886f0a5d482e0d881b3005948260ae8190a40f0bcc14e52058f3e1f02901c89f0c5d48060d8813d03d547fe3cc889aa3fb210c22951fb8d421d4a1fbc3f723f3187c22946518ca21d4a8fbc61f04f545961129164a3eb16e48f9d09d0f9547c643b852ea3df20fc3e151ed807a031a8f5c0df0c3243ba8f4d15101f5479e06f80faa3cb1bac8a351e38bbe09ba8dac6e9236905060a081350059478644191df90b612c28eec08101f9456e8ad862ea3b717b422451d9844202048ebc52f233206428eac0cd029e07a28e9c7d31049474604080ff239f423429751cda28a472e895879aa393083c0d051c781d611528e2c6f509f1470e03b81a0a3831a640b384b0a33f185c8cf51bf809603428dec1f1067546ee0df84f6a37305b418051b782be06428dac1b709ed46ce24184f0a363185c22951af8b520efa8d6c575235746748d4d10b0bf9469e111814503d1469620680b6a34744ac13d472f915218c2319c1bf0dea13da316c6330e5e18b28d0c8770fdd467e0708452a2d71e7c07e51698156035a8afc6e909ed456e8ab852e879f0e741e7515790ee22a2874d0e901f94546421879aa273187c13e512f90a6208288bd08d01f9445641187c28fcf1f9c3e251118f0621ba884c06300ca084a880c77b0f8543c60ff8884a1df03ec31790e98f4622aa872c5772325434607080fca153048c32b829e911715dc44550a1809643c2758c37f1d6142161b990ee91bf08c48b448dd806a444246dc571220123662bc90e491af15c488448d58862456a469c03722bd23361b3916a919708bc8ab438d86e60e32464c373225d231e0209150917f175489c48b986ea4282459c03f21a1090e1178242914f0114874487980824452436c763222d212611c90a8847b08bc11e427b86ce09ea135c23304d509a61198268880f0ddc20343a986ea0ea21d7c375075d0bc61b282f0849f08c4127424d84620932128c23104a109f61b3827c88070ddc201423f845e08fa122c22f04890a3611a828c851308d4144481986fa42121c4c373071111fe1bc847e87570dd41d543ad86ea0eb21d8c375076111ee1bc847a88fb0de423e44538a42114a3dfc8190f7d204e40c88129003206440047f190321fc23dcc8190f711e8e40c87a283ff21e40ff47bd90f21ef241bc87910911e8643c87a0902f21e441b47b790f21eda007c817001d1f4e40b87d28f33205c3cc478f902e1e3a3bdc86d0ef521a643688688f2f21b43cb485590da21523bfc8a70efd229645388a4908f229c42347ed914e1fb2322c8bf0c891fe645f87f890b722fc42d4835917e20d2456c8cd1195202e466880a91032354440478391aa1e0a42cc8d510b1210e46a88429013235440447fb91aa1fea44ec89d1165219e44e8866902b227440a4805913a2012432c8b910c920ee45c883a8f2722e43c948039192200a3e3c8c70f8d1dbe463876e909b231c426473d91b61cf2448c8df0e79221e46b873c910b237439e488391b21cf2440c8d30e79191645686448baf22442eb45479106151a43fc8810a8d21f643f85468f8f21f42a347c5910e151a3e1c8850a8d07fe3e281fe8f831f0c0ff47bf8f8e07fa3c2c7c103fd1e0e3df81fe80c31e0c030477f8f0a0182007c77f001d1dee3bd800e8eef1ddc00747758eea003a3b7c76f001d0c7e1b1831e86430d8c19044ad8a3e12b2257c51f095d12c628f84b088ab)) (q (ReplayFast.packedGroup 6 0x17a42ee85c70c6e0de411785790f520914084810f0f921f3c60b8c151b9636e485387c7113a23648a0915d0cda19ac30e86dd0eae1a3c443880b063d1dfe024804f0efe1ea408881091b751ea62bc8011002a00bc02780490722312431b85dd0bd209143e68895045e171c1bc87c90f8e21342a9847f094e0efc46b8df71c6a02641d3876e8eff004400a802f009e01241c88c490bd217742e38637183a36dc60d8de31ba2374c0848571046602643fa831b0fca09a43bf889511ad1dfe084863706f221443d4887f0eea11fc869816501ce092c1d381cb0efd1f962a985c706f21f943f188550ef621fc23f84a7074e4f3a3fac28d0fea4b4a624cc4927a74f4c15a82b71b6d4f4e6dd82cb1ba53126151855b053e0c546248db727a30b0c6ea53cf877e376a624c5e90bba0b2c2bc8dcb1b724b4c8538df8839f01240178de5189239242ba81cf1bf31f2483a41cf809200bc0278dcd021237946248e490aea073c71193d31c7e0e5400a8013214e21349e882a30566381c6fc841b09c2120431a93ce9bf3156c2f4829f1bf20c5496953d1809200bc0278dcd021237946248e49278b07448664c4980924f4c71f8de5045e013c6e681091892312c1ca8397005e005c00a801306f60de423b85dd083613849ee90a7109a12049c5847d0a8214e431a8e07039e15949e28df901324574134876f062a039c9e88165053e391c15193bf0fa21eb409881cb038a07fc40893d4a7bb01246f2804f1b9a042401793dd057e385a9eec7a527b7074409853d9813604240e8842909c604c43d290ad109a10149ebc54109014f5631f8643063d4f4e21480491bca013c6e6809b005e4f5483a853727a61e448569368a7a700bc024804f1b9a026c9e953d581361f443cb93d383a2031a9e8c59f0b3a37ac02f8e368fc31e5c3f053cf853e0c5419192d31bf14d4e9a9829e8eff1dfc3e053cd864609ca866d0cd23394f2e42687a48fcf15c415182b71ba60a7c18a83231ba208cc3f348998c6e04240e888d71126226444b884d0f5a21a444e847f0256057c2b886370212074438388db0256145c33382c324d54f261df8dc2a78f11fc00483aea61f4c3c23d53c58bbe4a5c13a53c38dd213c29e0c5df0c114efe2b79074839f0b140e793bda19a09129ddc5dd08314ee62f4841aa76f437c9d153b5813610ac06153b386f2043c04b876ea7630c5415053af86ae0a7a9d1c09b0b964e8a3f3c5cd0fce4b4a9d6c591079201641d650e38592438c0e788b50f5a434a9d5c6eb0e414ea62c9924ca74f1e043e253a58b220f242dc53a38856100a9d0c857273f1ebc097539d88620e2293ac6a924e94e6e2a5854908ae0ef49ccc01b0831426e04d85cb0856426c2015397807600d46d45395a25e43da9c9c7d70f954e462bd938f808609129c5c11127154e362bd804320e91df63be90f6a717190c2405309a61222129c4c42d07194e1e2718480a70b1dbc3d2538388ae11ba9c0c189079645f29bfc0150046034a9bec04501264dee00d80d2a6f3107c06a52f9808a4be29bbc59d0b894dd62be85c4a1c718dc8715373a5ea22da9b8c6b70cd54dbe00a801d01254db600a802301a14bfe21f92fea6d7173446b536989c610122fcd10b0bf14d9e1e4932ea6cb031c9b1c505216d4d862ba803520e94d7e2c885b6a6bb031c8ff90b6a6b7019c99c53598fca1e5c96b5357821204ba9aac70d25f94d4e2ad8274a6a31b3c2e2534f89be18dc356866aa69b0b04122534b806e0e2c8988084a69322e4413881b07154d1e01b8825103a1e3c84e80870612458a980c26f260209b29a2c78d265d4d0e3fe8784a683154c3024847908e217299fc5490aa6182299ec1110edd4cee08b82a0a673011c0ce83f301254cde0af9273266b42fc0c75333a56a1fa446653318bba449a994c04326520912997c059010d4cb635b8b1ea54700fc0c492a2a657156c34553298f964c9e84e92c08be317c43e3532580b2062404353238132030a990c7c5263f1f4c83a531da42241d28f4c03707921f4441188c90862108c2c883c900b21f243e887cb104e1e3484e88b9010e02142db821d01c2189c8f4531b90be221298cc035056a090a95cd2b911b54c5e2e687c6a62b00441cc53138baa100a8f8c55308311ffe8f887fea62311fc987c853105947d62b791f504854c3601a8242a61715e415a8244a21b443483a53098a4203ac0ff52cd820e0acc9665307892213d2982c5a900e6095a981c03f057e062496653018aa6006c12b52ff8bba448297ec575048a442c85b52fb8b020f9c88c52f981264bde00d80d0a5eb1f4c12252f381364bc63e88797018d0ea62c883a8a5df12cc976c069077d4bae05185d508094ba604d80c6a5cf1ffc3db818ea5cb048c32b82a087df0fbc971c04907310fae2c083eb21894b8611e92d1a5a2030a96fc44707314b763f88890a5b704bc8c6866aa5b3193414d52d78132031a96ac31725a717348ae52d18f261f32967c0a904d94b3609790cb04854b2e1e48591259301641d752c7807e4b1609792c3a1960912960c3c50b22458a940c04325014afe25983e1257b16741df52bb848a19ac95cc89d0f9d4ade846928ea56b186431752b386c61b7444052b180864abe3be8384891b123425f46518caa1942956c03f04794aae2c390c4a5531a4435d52a78b66) (q (ReplayFast.packedGroup 6 0x294c2498d8a94a7127425081191b02138c35880b9041a469c6ad803d01360ddc52985270a4a14a465181d10212135449e8ae302562b543d2839d0ede35c402983baa35f01a41ec83baa31b109487b4c6b87d24b8a56fcadf007200f46358ca295bf366c56f849f231a12546c5518d9b36356c2bb8a87104a1e3c40d884d215a04646c0842901361ac4529863709c61004240938b020234640a5819d09aa31148ab8d71073a4cba8abc2110a4e1d3c294918b07720c042aa829c95bf328c0e88cd10af20b2c96181328f2b43dc8e9938e8233149c292852918ba341c56f8d8b225a1e5465184990232126c6ad848f1b36156c2bb841d015631d401e8a87103e22549b584371b2d44b629385250a52105c20a80231c03156c2474795883e380463a803918ba341c04c85270a4a0dfc56f8d8b2266346408381d1018e1e543d5812aa1db4e7c4124e018a4e14941bf8adf1b1644cc68c81070a524bfc8968d97083e10f46ad8573008243dc6f9c8250f5e04bc1598cd095bf14942948adf18ea36e621c912c95bf334462e8adf1a0d31762928529016a17a420e4adf95be328c5d98d9718ba31ae24f8d5a98bb0de446a8771104a0c543e9919d054634e416082a71b36346408b8c578c9a0a7a56fcadf1b2e2ece21b853e95bf049c0e88bb31ab612746cd85ed01721d2c3a28207041a07a438f84330e0e10d456f4bb3807204241bc888711a912ae25584a9089e113487840e98036033a072c0e501d21dba553c4451b2d2a7e2ef86069537149c292877e951b149c292852907720eec2a9801b08392a2e021877c950f10bc87b4a8580261072541c6870e4529fe8c6866c8d631d2c3a28a9b151a1c8c1ad86b0949f0bfc180829304aa1592358ca9b0e961d1454687230e3e1d3c3698d9b1a7230442918a5b15161ac4543875f0bda14642928529150a2a0c27f8a4f06ae29fc54486e30c2e4a0a546c7450e9e2a6c3698d9b0a46149454f8aa7240e2a3427e866115092a3669c8a5b15192a9e5538a870cc22a9254fc5230a4a2ecc0e74a9d86b207aa54dc5230a4a2a6c54e8c570d0e073e0e78c5d153e142c5514c5d89fe14145534c5795362a745d9c207041a0d640a881ea953b148c2938207041a14945438a8509fa13fc5468a4f0cfa128424e849309be328c0f58d5b1b160f0c38e810922fa365c2ba8cd0953734e466882bf153312846514a538e8a148c29382070a4a2ecc54c8a9b09fe13f45298a9d06ba0dba624c5250a5244b420a84170a7e31d42e385530036365c89d8d7106ea15cc42a90ed11a9306e07591f6976713545d94c158efe12925d9c5230a5211ca52dc2c119a129561f183a691b3010c6684887a29e04aa42ac5250a5244b429f8c750862365a3fac4331b2d1e263c987888fcf455c31847758f261dd23f2c6e3251248ea3e2c3c308e51ea62938525020204240838c7118ba195c247477f870244ca30ecc6b2316315a29fc5250a52177420a43a780d20eea1d0c6f5037e0ce21cbc6410dba0a321aac073235d092e1aa916e839f295452d8a56817b486c2db40618092013c0e78061017a36dc9e8824a87231454288870323ad092e024804f1b6e042431b8395005e004c1258ddd0836138424088570f5e072a125c049009e36dc01793d8817b00bc0e780bd059608bc45987d10f5a072e0e890d282cb017c12640bd8026013c0248061017a073c2bc8637072a00bc83a87c9109a1204270841b09c6371205ec04f0092018408481cf017a0b046de40bd8c6e15e4017804f0092042412287cf113a0e541cb85790cda1be430687071b9501860e78049009e00bc2e3824b00c204246db8dc5017a1f2485680e6817b15e483a4061839e092c31b83910092013c017801100c236dc6e2822f0af2026c6fc85530b8e0de442687c70ede11fc25383a7279101860e7824b009200bc03082b7017a4f646ee40bd839e15e403082b7046a171c31b802f06f222cc46587c90fa21f3c3f9884d0f8e1eb444e828b08fe434c336866b061214fc0e587570b22430a030c3a102ca15e4165804900c202f412585c70c6e0e44017837910ae22dc3e2847f0cd61ab429f8591074e09142a987c90ede026c71e93751c7514fe1c880110aa6129c1df82cb0496012401793d91c610e8601781650af20b2c97a41658092092c2e386371bba4e1c428883b01cf026c2149368817b08bc1198de30bbe3742030c24b0ab618dc024802f002a0de42b890e300c208bc29f8ddd1bae1f9c9ec40618ae2171c31b837900c202f43e3406180c200bc2b890e30496156c02480150f9222cc6ee8dd11ba6375c191829f05464f6205ec061005e15c4871824b0aa618dc1ca8391009200441bc90ad109a120423f84a7077e039c05e876f074e4edc71840bd813637747008e1d1be638c416590cd06460e8405e8bb281cf14748568363223606bc40880e70ede026c6ee82cb2789039e0b283a71bb638c416590cd2746072c07481fe80c300bc2b890e30b8e18dc1bc823301ce01843e340e78b8e039a030c0990466429c8ae806104d1092e2e3863707220124027802f00220de42ee85e90efe09fc30e8db71bc6374408485710466026487187e522ba09a407380610f8d039e44988d680c30de4426876f090211fc0b280e704960e9c88d880b00c118763bf827f002a00bc02780491892) (ReplayFast.packedGroup 6 0x128402d453f80ce074463a41198f6e356c0338c75007a016c24984a11b16328c29f84e303a2360462e8bb31a0e365c050d2d724420e32033c05b0a4a14a42498d8b0142019c27188788143016c2508ca3023205f405083c31a72062462284ab808a024a033c05b0942328c08c85230a4e05f405083c309be34e40c48c450d061fd4108874f0a4a14a403480671ae20c041ce8bab060a2e92050c05b0926362c3828d8109c61c146c087b71ab6016c2508ca3008214fc1c3881b109a42b408c87f502be124c6c5810906e6304429185190a4a12042a085450c7622640728405014212ac6b884b107b621845e3821f0f7d1c1629285291b7112ae02d84931b161edc6ad84a11946010429f83871036213408484810a8a0dcc41287f511320e94007863f0a72150408c8c110a32028c0508d070956365c2c18445278112ae40f88951042219c3c285110a1e085c38284aa8f0b087c3c284aa9133016c2498d8b0f6e356c2508ca3008214fc1c3881b109a04242408541215a14942948bd507fe10e46c047f58a4a14a43fa88799b72360242ac6bb117a220a3fac7b71ab6016c2508ca30a7e124c6c581090a4e1494271847d17ae46bc553453f8f6e14fc6ad47b7893a016a3c4c78901091e163b0875b0bed1dde02f8597075901f631b8a7f21a5016e03e8d5b00b614fe20f88550842360203ec05b00fa1a3c63a407d80fa10a46c0407d883e14fc3fa405b80b6356c03e868f8886148c29483e508d901f602d8d5b1b3601f45298d7118ea149c103820d0a4a14a41f68491093e362c65181e903a21a3c6c084e315c62b941ce8ad48d1f0fb424f8ca30922362c03b85250a521a3c20a854b25c51a3e01c8c5d0876341c6cb85cd113101f602d8d5b00fa360463a8207041a127c65181e903a2149c294843507ca2b6c56e8a8d15a60e746b8407d98ea3114018805b1ab6366c08c8207041a14941bb809b07ca124424f8d8b194607a431b84e30212074449e8ad5090201f41c8c8530eed016e46c878500b6049c23b8383094909468c286c080b7366c3c28637072215dc87b8821113a20943cc805b10f219b202dca5b1946366c3c28637072215dc87b882110ce206c4269091104e0dcc08c817d18221d2c3a285230a4e1464292852905460c2c33084e309ca360462e8c491a0e094428b81c3042e016c23f8bf102021c7c3008a8502a9016e119815f0d2211e40c787b110b21e0c258809d00b61dba128c119253a148c293811902fa1ab426f83c30ebe087c60885190a5211fc004810b031e1ec43db878311861b043478693075e35c48c58cf304ee094252dcd9b0f0a18dc1c8857721ee208444e88250f32199c43cc5250a52138c28287071b02365c29f843f0bba107463a8095018d1e161c88d9b0aee43dc410889d104a149c2928d8b070244cc68c8785092a328a3c2c6390f5e15dc15b88790a0a19b21c8cd9b0aee43dc410889d104a1ebc40d87f306e6046460885270a4a0e446c583812266346411a8639092a328c15b8879020e19ac10b81c705161e14285866c8f0b148c29385190a4a14a45f68be902ce4a34072885b0f090e4608c8d9b0aee43dc41086371036213423d84810212328c080815f10ce20943e9817d174e01dc0238cd10546296c0aa81c307212e9e2bb90f7104a1f4c5d38cd1848a33425d3cc450aee43dc40d884d0c6e12040848ca3021e0404005811908f6057c4108867104a1e6460885230a3214942948a5b174e1c0c38586611a9237cc2698bf517d6087c285818f15da1ec40f2878318ea03840604df38546328c08c817d0a46149c2928529253614445e381c3078e05546b8801107752e9e433889d0aee143c94e86668d631ab426f41198232360435885cb174e356c2118df31b16138c8d790a51b3618dc240800b000a101441c838ca14b37cc6c581191b02138c5d38d5b0d6246bc9c58d192192328c16990a519a146be21185cb10a2214c41d8821080a000c1c650a5a192328c5d38d5b1be6362c08c8d8109c61ac42b984230b96010c1c6881b103e42b44268895080a4e2c0518d191a0e193408b829f064642946a450c9974e356c6f98d8b023236043588423008204241c688250f5e04bc66882bf1a7137ce35881191b022e9c6ad84230a4e14941c091331a3212546518041020e37cc1c64bdfa19210125d3c49d1b3612446c586370232360424f8ba7194620f4271810924a92e9e2488d8b093a366c08c8d810d62172c2f6874b0e8a149438f842709c6039c3838c7508862f7a56fc5cb084e138c1ff4a538a4e14a48d746b194a61ac424e8d5a8d63294c08c8d810942328c02084210d6243dc2bd8cd08d63294c2498d8b0232360427184a11946010408486b109ae365c40d8825109a1ebc240812f025618d415181d322a63522529ca5318ea365c3588ba715be356c2c284d521892b7e5d381191b021ac429185250706108456f814b028a475c8fbcb9f158e13fc5ce51d7a3ae366a5d3cd9b14a631d46cb841f088e356c2bb8adf19a2010c87b8821113a2e9c8ebca5b1a712e9e6cb8a5318ea1ac40a5814502323604291852523ae346454d8d8b0c6e138c3368acb0a162e9a8ebc74b041a09fc31c866d0df21c2c6a4836124c20cea56fcd5b1b36149c2928ca3094a010486b83812266209468c87af020e0adc0974a5395be)))) (q (q (ReplayFast.packedGroup 6 0x1641f98c18821b0f142b5803d150e206c1d2810d0edd058e23b84a4821b058c2c6856b007a2a1c40e909d1042219c60385270a32149464f83812266322408681cd0d22458a0e6c4af10c2216c3df8883039a14b4288405d8b1a15ac01e8a871042227440d882706ee301c29385190a4a138c2738c9f070244cc64482350c7211e435786b50f8e173c1fd888510be16dc25684af078a01741d645b78a46149c2948be309fe2b822c6c5270a52164c2c88c852316325a23cc6390cd60ad4640424d995e016c2b584290a4e14942948491193e138c31b83e5049a325c2c8800d0b9632a42208bd717aa0e745db424d8a4e14a41dc83bb0a92162c0088399001a11042e58ca881cb127c24b805b092a16341b9856d007a10bc072824d1afa361c31b90f7103611e43e3822f199111e629385290b261644675918b1ad10936217803d00b615b41b984950a4e1464294809b156e303c6c987890796234c23c881b104a20744139091215a1e3c3cc909d080a100c27284e70dc235b48c58cef0b26015c9d4824d253e16e42db86930c32057435a8a7e8dc3164402c844d0dc12ade217803d01ce295641c90f68f13016c2b684950a46149c620819d107e43dc6b6881d213a0fcc26f86ad2581039624b858d00b6125429d80e51afa364c2e785d30f1229546204789885e00f42b690f7103a4274412878f1036209c24a8c0f0a46146429483cb08e60f6c6b680590dc30ebc2dc80870d5e1ad498d928c88f30f2c2b680550dc103962a084970b1a10bc01e805b0ada146487b881b104a209c42687990f1230346c38ae3187a0f2c072848100160024085810f08f2186c272853f0dc303cc9a5453fa456114a272c42f007a073407a80c088f3149429493ad15ba2efa072c3cb181a10bc01e856d21ee207484e881b2122209c29d85270a3214a437084e501ca4eb46b4918b19d6015c9d4824d253e16e49a585b70d2618640ae86b501e603d487840e58dc20f2c606842f007a15b487b881b109a209c412854306e614645728ad308f22adc07280990a7d2b4e291852715a62f1456ec3db1ad12ade293852908f22adc0078d6900ae462c675453f8c36303405c85230a3214fc5dc84d317c21abc35a8add11092b9630d86e1085e00f42b690f7104222742a084fd0cce1abc35a8881110a21bc56e81f50a5d2b8e24b8a548a7f186c22485ed0a7d2b7641b845295b71ee44484ad38a8214ec9e34ab788f20e943b74a5587e62952553d225031929560ce87450a46149c3a78a0c907f149c2948a548f13125c2c6842f007a016c2b690f7103621342a0853b0e8a148c293874f0136138c23d8481001220fc66d8789189a06741f98a0d8da6137a3c4c81d213a20943e9878f085e00f42b683cb127a090c2db8789010e1d741859336907f150424b858d085e00f402d856d21ee206c42684e30902043c23d816302020024856809b08021fd42ea881d213a2084433889d104a1e642e3853b107e2a9c50686670cd61c2c1608ad3127a30a46178c25156e0c8c0098274927b15b449e4ad380b61d143a7852509aa1b4c61683cb179128362b690f71042219c41287d30f1e1adc506817d185a0f2c0434a0d8d6a1adc35685230a4e137c506850f0cc2090a506c3c30a32149494e8a0d01c20884297808710de30143c14aa78136148c2938077008e06745538ab78cce19ac38182a302aa070c060851101c2494241fc541092e1634217803d00b615b487b881b109a138c240810f08f6058c08090ad013610044108867113a20943cc8519107e011c0ce8ab70cce19ac38182a302aa070c060851101c20884297886f18121e0a55bc19d0a46149c553c6ad0f6d20fe24b858d085e00f402d856d21ee207484e8c1f079620fc35b8cbc907f14ec2dc458d80b6354c6b2858d0d6e34a2006c4e306ee039c41e883f10a61f0c0068480950b149c29485930b2222c6673918b1a9d1e260e680f50f1203022c6cd65092a355c31b805b0ad6302c28c8a85198208bc2c6853b154e427c4584aa78cd60b04694458d89c618dc2b5837701ce20f441f889d10a61f0c333847b090216342c785910dfa1c0c0b191e0950b359424a8d5709c61d143a786d315092a661bb87f502220e42542c3c30a46149c292852917d62fbc26f839d029604e46a78b1f1a52455c1558d1294ff13a427390f094b7149c2948cfb231635e2529c117053d24f61e585b891b3148c29484708f6f0fcc26f45d78ec2456a29fc453106e175a24bc0b900b6081c10684a1193607a4214809b0a7e32a446c893d092e324c2b6803d150e206c4128799018e07543db8c8c927b02e4103820d03d2327c27185230a4a2adc5b381d524ee323438e8b6c91b3026c21482a311b22134640856f007622643e887971046031c87b81d51926323424b82d1193e1fd464448d985461f2464088998ade43fa43cc4d308e51fd6271938a8f6f1c7442690ad06c21edc64f84e301ce4e2c2ea8c890646321a3dbc71d0b061d2c293820d0a4a0e048998a9f067514fe04d842900b615a42e587b7193e125c649803d21ee206c412881f215a1e6444a853f08091ede2e5837701ce42b440d88d50f0b1274649463b862e45622a2c64d022e0b4c14f453f81364d9208cc5df00cf160c38e860680b7016c54c853f0a8a04640338207041a14940f48ab68a8b) (ReplayFast.packedGroup 6 0x29fe0118015019d1d2e16582bf1a7e0afc24e8d288c3b4eb42e9c82f0fa1162e019932482c7162c0b1458d85922b920b1c5270a52058a2c5c5ad174a03942c5849515b9162e2d68ba500ba18745708ad3006a15bc11781cd06f229fc52d86370b1616343e38a8c8b1b171c3c4858d1ad1162e53f8a5b0c6e0de45d285ad01ca017430e804b0ade08bc5708ad3039a1d2c3a285270a4a14a48c585d325fe33ac5d587c70b8e175466e80a904ea162c3e8882311a622c42c284470c1a035c1ab87228b172b8456980350ade091498c82c70b160c8c56d4bab95c22b4c01a856f151b1f2454682448ba729fc52d863706f216b45d2805d0c3a2b8456980350ade08bc0e68cf717561f1c2e94bab8b8e172c3c48cea94ff0de45d285ad01ca29fc25188b094ff2b84569803514fe234a458c5270a5222c25d2cbab0212041c5d28add0cae162a5d5cae115a64c0c3e14adb8a4e14a456d4ba78ade0afc981800925452b8641f8ae0974b149c29281010212123c56e4af383ca488a2c6c5d5109234022c5c5270a5216320e6c5910b2616b43e18af314b61dc42c885930f86162c15f81cc95e7162c16081cc95cb074c385807c8f4f041c14547878f0e1e9a571c03f025d2b6e6a2918b19c52a1644a85f68b1b34548c58cde8b17164c2c887c30b162a6c2c68ad3150a00cc56e810915b52b76293852919de462c6b64a85950a2ade2d68770950b164c2c887c30e8a1d3c2d68a5b0da61adc58f8a8501ca052c55b4a858b2616443e18a5b0d6e1d143a785ad0da6163456985230a4e049c019818922ee137c56d83c3001242d4043458d8b2616443e185350a7a1d1429185270e9e16b456e858d15c62b945798a5b0da61adc26f83c307da464c5424af38b162a6c2c8883f1ada2b742c68ae3021214d429e849d150a2bcc3e487d1109a1eb441184810262140c87b4af395c614d412281cc95cb162c54d8591107e35b456e858d15c604242c987c30a6a148c294817d025e1eac3d68821116a2b9452d849d150a0e2c87b83c3083e11b2572c5350a7a4dc256ec19d156d162e56e858d0b162b8e01f81cc8b17162c0e64adb831216442c985350a7a4e040978a850f5a127445a937114b5162e56e858d0b2616443e185350b16149c29482450fa21e34571918b107e308c0c48ada95c7164c2c887c315ba163468a810715c64c0c5694ae38b261644570c25919d12b76108874f05fe164c2c885350b1616b4093805d039a187455b817d033a2b4c01a82450fa21e3456d8ce915ba0f2c3478a8495bb021c029825695b7149c29483b922760f0c029808695a7149c2948c392316308a55bc4a10b5a07342c985910f8614d429e87450a46149c3a78a5b0da61adc26f849f07862a140219192951b0b043e1c5270a5234b48c58ce08c3b149c294861c839b149c29481cc8f0b149c29483a68ee3128407246e18f1e20c2072c05d18a2039465485b7888a2362296c585009a4b7a072c05d18a21b8402d805d18a214b4072868f192514b6640822f0f0a16dc657852d00b616342b783770f86208c3b88c930086108c1c4477180ba1a3c62845b780b61dc42db4a7f904a21863e993be8f13149429480ab08391e162e585cd19363174643477181ca1e122dbcc8100ba314402d87850b6e1b863828c9a8d6b02a406945b78ade010c21192ae8a5b149c29286370c72327c3bf8c8889cb08cc2b4931687f714b4579405d80ba2ecc1fd449783aa031a1fdc49707f6320224bc49707f6017402d8c5d196a139424f8cc089cb10cc2e680990ad20dcc01e84e519b6125466688d50ee2206c412881f062a21343cc88950a8a031c2fe8cb90a0a4e2a2a1d21b22c51466383866689cb0dcc9b590eb11a9125e1fd8cd6882b18dc33543fb80ba0dfc02d85270a4a15bc01d849709ca1464654854307f610546c79133093244b468d8d610936107c1c48d9f104a0ad43e9889887f7149c29485930b220fea20ac5250a5208bc2b786b50b6e171c20a841f0a8600ec83a87d110460e2421a8d608d6b00ec2e9c56f1bf1173e01181548b6f0de485387c722ba190c31b83151a3615146cf454387862a346ba83c5093e3582072c0e5078a325a28cc8d909ca00ec02d856f083e14640e185428a33107c272803b00b615bc28c85438fc24b5a28cc51909c914b65fc84ff17fd146602d841f0b9a15bc29685190bf914b601d856f263e226a28cc5230a4a141493b8b6689cb017462e8c8718ba016c01d856f045e149429484e5225a105c20a8d030036171c2a98379227634042c884ad0f921f443e388230c6e2a1c68684a319fd139662e805b086a00ec2b78cff095a1f444118a86895b00ec9df44979766017223cc11702a9113e1e588c887f735d48c58cf6875f0f2c9a343a58a7a19aa126c5df04e907362c9859102c732cc8c58cc4821b481407e40e58a4e14a41e183cb077601a460c405d8172016c2938207041a1464294849701ca326c60381e9195e0ddc04d84290ad60934649803d150e206c412881d212242b43c78799213a163402e84050a86173c2e9810d192e462c41f8c851832015c1e584e50ede458c043824f02c21abc35b86b515b6063a086ccaf192615ac01e8a87103642b4214809b0172081c10681e900ba10142e985cf0a8610042c6882706ee149c29283c5089e058c08683af1786)) (q (ReplayFast.packedGroup 6 0x4d9634892b28913122420484f0a68f012c0aa53358bb2181a999c1b506a60a3c19b5329846e08ec17e53258e921d0c391531d8b32171298dc5d90c1130263118c08a33346640c653198032009c06b5317891231224bcc38106fa25e493a895ca60708ec1c086570ac9414602a80849f13241c4858564930b26444ca85648e5b26044c285648d873e241e38f808d7f1b0c39686be84a338c482883cb207507ce0788212818b1a4c062828104a222ec0f987fb18a14bfe10484be908b03ac0b3839d0d322112966d2cd09bd4bd60848704a5bf124425f52cd890649d23bac775018d4b1699a86bca5870c8c13747e58a3a1f92957c75f0a5d4a8e05f8ab2a5432c7c9378b0ea52b008c00e80f0860705e41815283981e30441e490eaa2a711ac3054f8d96e20c2459447e586ca1f92607cc0f1f1a4a0c7cf46e180b24b2c3708084a1d7454c8755289869a0a8416e4d5b8b66356a941c2b705963d7a93bc7430e9a1b4a92dc35106b60a7a422c84508a94956147824aa4a3057462847ff8ebe1ffa91dc39d24571a4425847ff843e1ffa912c7610a5d3e366078ed0982330447c64d498b663522910c1fb08a91ffe3ff82f09eff0f2c1e48f7e81074a84041521b8b2247d2906c04321ed48263ea817aa40f1a4c18486c09a931d846a4852e8d131a242c45205a44a063a8f4c68923c30e4c2c450bfa17e06428ecd07b1d223a1c2118e8a8df71bec44051d78906137a8e8c5970761464e211838c9a2f10e468b518d806a328c1e48059221d45de0bc8300a2d30f4440bc8171151456e01a803b1b654166722904b078e41620b2c59702c942d608f90b4800700ec3f08002a2af3c9c1e48f389f673ec41e38fb2a2a74f4c6e682b31c0d44ee86684f6976343742024aa9807e41d2547c3f108e528fe51f8b1f17260c245444a3f947e0c2c1838a8e947f2ec41828aa89417282c1858a3ea267407c70a83cb200d44c615b8ec09f1b3e3476582b71eb137ce0538df2a25b0124049511380ca12fa888c75f04a143fe0df833aa1f710b473250c18d26430466450eba7a63792871c66124e5391e71b8e47078a38ba866c1bf036e0d82864c07109760efa85ac325053d429610f90a4a15f05748ec50a58d2605743af852f10e6427e3d987fd117a31440c782b70d7942163ab86610d79420e3af8eb1843e14ba074c01101d137ce0ee80ce9193108c4644d75809635d26dcc7dd105e444a6cfc45d00e60ef26cbcf9d1b2e378a69cc0131a710f3e1ce83cf096221644194d5b8eba356a6cdc0331bb1365e1e48f8a9b172c842fa8b129b0f0e742584d81822e0a726bec7d502a935e61e483cb207d21e626788789aeb07948414d7197aa2c5a3ecc11d091d0946128852e81931e4c3ec40c58d261b02001c0c9000603126b6c037010a35a689888c89ac346142974d5b8d2618ac3608d53917a228a6a4c875114a18aa6a2c7fb1a01350e9c281309a73006c0494d1982360a7268bc459224d345603483bc851b18e4083828c9a1b02f41c44d078262340e00580c69a0322ec35e4cff942228841a18a3291170dcc4454a99846a2a6267dc03b219933de10f911099e708748e84cef8bc23ac2675c573210933a62b59370892f026424b45198ae21462673c57121c5338e2b991e899c300fc9664cdf8c324cca66ec56d2651334615f92a2852f01bc14b4cc9843a482265ac6f524b530be2cc8c2e996700ec83a4ae5807e2b92654c03d23192efe2b68bbe950f00f454343f781d60fda649c57b192530660ba8c18994700d49df46a180864e5a246c6a10919326e1a1929491ab0dcc46a48d386e6234a45fc233117d22ce11788b2992f1d9c8574c9380860e22227c56d089d3236026843d22d1321e2bd8794990b0264134c5cd04d131d62b6938e98cf16642cd875287df16041f74c5d8b024312628c69305dd31260db84f4988b0afc1618de49883155c2a785c4987b01c41dd4c398412080c0f44c2f8bb215f42b24c258b420ef2611c06d0425306612983009823304415a82b31e51304677982cb1fd1303e6078fef05963bd2607c2b505663cea606d03f0e0e410248ac651053d244e48989150ac9302e4328850981318842b24c0781c2185c22a479580861e52602c0a904e92fe63a187490e3d2fc6112836e97df1d7c9394beb807e0b2c03e4be18c720a2a5eac75f043e48349464bc585960adc65c4bbf878a465a54bc4fd152d2ee6084938695bb213423f4adb8212041c68b464b8a4e1494325848e956f042496345b78b5a1dc424e8add198215bc2498d57021216dc63381d10e0a0afc694474b8c9a1a2a382c03f277916de56e849d0e0a16dc6b0470595ba1274660856f045e124c6ab816306ea073455b8109007e41d43e48adb19fe2ee463387051aa6028c3b7805300b230d4022874b07e643ec9624bb995ba1274660856f156e00fc2498d5720ea1f443d681090e964f6a56dc03f0926355c83a87d10f5a1f2442690ad021208bc62e8d530b961f1c3218d1315b62a346334adb807e124c6ab810915b6350c16281d302612ece0f2917a9757190c2724ba580864c72572c2bf04892b862c191530e3a156c30347898f8e171c3c44add82c60f142b685230a5216b425080e500820e2c412878f0fa641d465e847307e64c9460f4adb86464b3a569c32306c12a3627193d701cd) (q (ReplayFast.packedGroup 6 0x52fe90581e6a97b1d5c18754bb8aea17e493248458c3e2112a5cc5cd0bf952de1c2919119d147fe8ff92d6a96b08cc04c876ea20308c488054b388864aaaa0ac58721454dce2bc9373282947ce2be8606a10b18dc24048bb8ade328c8f993a483ef0c1c14086930dba07dc45d908483ef1fec40481f6a2df037c929468186a245ba339c6810ce61592a58c59d077152a60de94a8a8f70114a3d54af8dda526427b54ada8e235528aad2ad007e041c8aa54ab84520dbaa4cc37f0b065262a54c1b90059529e20784f0a1830c2486044f9841613e28e2c1bf23891bb637686f10ac952962bc870b058e5052a51c577150d52863e99264a93f51d40e8883d293b219c288549b8bb6177427854998bba1592977c03d28ea20e41c443e387c64bbaa4bc5210a3a028c2ea8406a92b0b0c67454938c663012a48d47728db51b4a3c548f892230faa46c0ab21f1450e8a18d40a9170f8ca44c047033a024aa43d47d1aa952162e691a8a90702ac02580d2a90302ac069488b8752209c4454bc38a3a147c28d8bc2a8ff0b2c9864bc3978613345f64bbd8a42147c28d8bbd099a2f8aa3ac5210a3a51d29e5d3cb21a551f631b851d0a3e11ea605c51d0a3e18dca3c8c0b08f551e628e851b28f151ee055802ca8f31c1c28754778a4214742e583fe8753148428f83a8a8eb026c200512fa25e51c2a39c1d10a2151c628e851f021211f2a37c40128db42b4431546b888e0352a34c8272595519e02c83aaa8cb429c04f826b03561dbaa31c58508820e62145c643051551862e58404a42b00c404243af8b26015c40d83af21224932258d225242a12c28fcc0eb23f14ee605a93b8a8bf01cca2f5071a0e2095aa2cd45905960ad4778545d893e07a27bfcfc51f8e0f246f746c3a8ba3dfc361545f8b520ef2a2ecde11bb20f146ed545b968e2c443308b44a4930cac92454599d920adc7ab52bb8ca20a6a329c5792575193e329864f0ea5192616587048c8f1924323875289131bb4244513981d644e2a2bc7370d81515634e869b0ac91cd639a870ea8a71daca28522b82be48aaa28c35917e1492e10e924aa7fb1d9c9fe544f8ec24a3aa26c7630e3d512e3ae928f10e621d445e88a50d761cdc3185131a2623d1aa24d0d7103e1452050c431014105360a680cd03dd4f4e1dc93d3288f16943a9544598ce17129f5d3eb20211afe2d986bf28054aa630c94029aa716cc30c8d5325511fa630c827d0fd2500aa13c6190c5e1fa413e54038eba500a8fcc61f23f2509c13e52dd8a420d9c30f92dd04f9488630b875d0b6618c445188a910b64882a0dc5b32835510e0b681a0a883097c0d05263846e15642a89262a44320dc910543f828a07aaa1ec96512d200b2a1dc64d054150e62a485530c0d506ea0d86309aa7354c31854378bb6181aa1ac67d0da550ce33e8726a8630d6ca1654058eba5012a17c259034150b63438726a84f20dc3f745b78b6e016a099c57b156d04b6099800502592bbe5f98bff0a0a2bbaa0dcd530d752fae2bc8bea99cf00e4673429782360a5a2f1c5e3284d50362bd941aa62f17b4a06525186124942932c575196545de37693169a2f1aa48bb448d8bc2345a0b9c17309194976378926486af0d5c92e453f8a4214faa15ce8f1d120f14743511380d2444aa05d40b2449309622e8c24a333087c8cc54298a1e207e432881ea84f168c312510f8ade0f2402c910e99d700c42188ceaa84b168422e86249b6336941e58e869b5736ac1e28db0a0b70f2c1e3905aa8471104a10531381464c4aa10c5852635440602f9100a4234e442bd80432421507e2bb8f9ea3a74e448e98c92a83b15bc836541b8ae615b47ce54198ade15d42bd904a95070d6c54154178c7219b2a0ac6370cd9443e01a910f04894b8604c92e0a82700fc6e054118aea0912a07d03f0eee3ec2a06c5732269502e3b087e6a8130fc41305407829645e296fd2df09bd2ed60d481a717694da61849368a80b48942d987e6a80716cc31854018af207445f552b18af64ac2753c3c71d4d4ffe0a882e0a7fb19fc3694a4fa652293a0ddc335037645ba9fdc48709bd4fe62c1874a900314844004d618ebe35845f753f788c203c2400c3630d260c1c14088911002204c0fbcc5103ee0c7a822c1b7234d3a7674e8429086610bc82253f5a15249d29f9c05f049d42fe0af90bf24e54fc60a881ee879f02042d9869102be0f3a7fbcff31ff6108c7fb53ef808a03429f6cefb1f9e0acc7b253eb9c2e0f1c804406d80da12fa9cfc28f273e0cda8e8c05f23a14fa61db8074a21b443404352f780224bda9f3c20306014f961498658a7c747cc11f53e1878a4d7a608c3c518214f7e80f8e8f086240129eec4251e3d4f6e326829ca7b3016446e475180de1d429ebc50909f62baa9eacc1924f94d9628f9364a7a716841dc53bd8a92152c31247518e921d443a193bca7a3029c0528212a79f047c192829880db01b41de52218d220e7491084b0a793178c13853c7850248c29e2c0b104254ef68b982568287088c0a1917503d6023404481b1036600b411d82d6a73f082417f539787024a5c4fa51bda52e46ec8de538b86122dea35fcd530d7d4e1e2f1826ea47f01940bd509f82ba1a4c84f4d9f8b42367a8e3c39d0a5e48fc8e3538181be2c029b8c5550ab618929b4c15d0d264b120ddc1bb04e1) (ReplayFast.packedGroup 6 0x215428089a092031304460897111fa0dec1c0891f128e24040a8821d09d6129247ec7590eae27f2275d1cb04a20df41bf8a9d041613ac308846313c218644d144eba39624345f789f30cb613ac4d6894910aa26ac47e85b311d926ae06f89ab0b66267a4d6c90101be26b2275d1cb121a2a740d18bef13e613ac4ed81ef0172252448f89d513d624040af80810f0603de3cd80f69293008400c8093188215842a7855d0aae0dfc348891311e627a44e589ed1291276e2a7855d06f60dfc0ee86071d3a11244ed869113b12fbe1b183672a6a26724f9c51f0a3a2792486c6d50dba1b6ca979333121a273447a89f113e626ec4e9c5b3218113ae8e58251153a068c10590f109d641f4a2844eb9222057c4ee4251804200640498c410a42094448789d513a6272c47689cd02be1d5c348861701c2087436d8bef110a43c442f8837251a13ac2294bef86ce267a128c37d070209444f6839d17de390491a808111fa414c480523586fa0e0448f891d20a716cc27190529c830df41c084e31c652fbe47a89f1122e0f3c4f949ed8ac2153c2ae85570702244c4f588f313d2279404085b31c8109462b0854f0aba155c1bf8251073a244c4f588f313d2252604085b31c7509461bd837d06fe094242ec08101c208740af923b22d62172460c97106f60e04501894902a2129432d84cd0982275c4f68a010d221d742d986bb1182229489189ae93eb037c4d449e38386153c013855d06f600641bf80cf2a0927260108019012525c60e180270032033c4e4854f0aba181c1bd837f089225c2486c37f070224324e4c1c3083e153c2ae837b06fe183498c8e9c91870dec1c084a488a3114428588c29383037c47a497992a20d9c30c8979110924869d6922a9187230c494837b07025402228c9211406230c1bd8381094a05444a489c1210621cc42d886f0ebe14ac28d837d06fe0e0427f94d9272e48d427889c90412082c3a386d50e920d8c25f846313da278c348922b19ee114444049c1834606a491a89f491874c244908a031186054484188750f3e0d6454e945103de082c83e80b913c6484c48148c3a612280c490865b1292087c28d837d070226bca8a88c317de0c244e0927513da057c841886f09fe0d9c4fa92350346240c06f8782aa2b21dc8414bef8ebe0df41c086bd17de1a4ca8a5309aa6614ac1bf8381261213c4a6c53098a564c2491a94d892f31a443498978a6131d2436a87470eb6146c1be837f0702068c104820b097e118c2858905128e24ac49d8939043e0d9c0af86910c3e4c22a9ac1b5153954ce8e584fd12f954c692d916caa5f1b7436d89c4aa5b0d9c4d4552b8c3226a2a92c81b2a4908361068752a72b0b8c12b47f5808615ec21093950fe954a634f82fcaa4f42449f94ca9a15a206c65455258af632a2a91c365061954860078841080d2a2e2bd8a8aaa3f153c2ae8606a1ab4354278551d889611ca1d7c3af089d23262b988c8934318644d04d699ad2021aa8dc9710a9e1574304802706f600641bf80d31d39546627192eaa7e7165c9f955178e8e1c82a8ac9c124ea27b24bac97501d62542a89c0df2a13088407d55058c0e1122a6cd5052a122522a6bd4d929ad243648b91c5121954464de927513cd543e100836eaa1b54344fc876113f954363ae875f13ed542e112835d22d954264fd84ff13e9541e30b85d6aa0b5414282850b13dd54164a184fd127d540e0f284a4aa03054425254ff851e0b62720c4e31c8153f61bf8381278553ee104820303d5472e0db92349837484c8e58c1aa4e7315c854811f217906c615b9272827706c409d81ea953b089454e54f98b061822a7bcf8520120afc79042b185620b1ca6b42b1a9ee3b541588ec2a9ef0abc1648f62a9eb115c9dd54e182da0c042d286a925d950d63b19434a99710d4a705459a8b2532aa0cc5d90bb61d4a0f9d3d103e52e962bd8ba4a657152c995540da83250347c185691f0119ee338867b0ac92e061828b80a7571d9c9d540bd870a164c05e54f383ca4d1aa78c09b018534362b685931a1953be73681d11da14abe11092ae908f1a440af861701c2114c42384ae86071aa418145438796150c22754cba9963e129acd35925a553b61149442818b16cc062530fa61e4b2aa75c5a921c2095a951d2a3144553a622b945ea9cf02d42f48270882f02bc22d8416a9cb15542a685c4a9c713849dc54e1a736115c1cc8011002647c41de54df88ae0ef2a6ec7ad02594d169a287d0a9b7112c9d654d9856a0b1c1658eeea9af535c15982c51fb5535e78b82ad1df14d0e0ae934324a147ae10c80bf23d5356e1848d5aa12f17f484b9158a9571daca5553f5a7ea4382302c57d0c094b5696a82ad214e1f248ce51fb8a4e47eaa6ac65105414b6e31b810925b5534e555850d14b1122e0dc848b09e5520e19282a0a16715e485940ff8af62a1a07cc0f903ea03fa062c76101894f161b2815d0f7d45460709151180d46d61ed846283ef0d040fb51258ed62fc221fc1b7236a44940f581ed087e520a056c26d015a4f12a68d1cb01f91f9e30c828b8ec21f9ca27411182220a2aa67c56f047d53362ee841a8b8316f42e08564a413482410954cba8b23f8c1598f20a99315ec2b79004a98f15cc2b6857720d9507e2b6941ea4db49b45ba54c58a920efaa61c5530a961712a60c69f05fd))))) (q (q (q (ReplayFast.packedGroup 6 0x8842d688750f3e03f41c088ed87923ffa42ad4591822303a3b4ce8f078a3a22228ce0d078a384a1c0c01906fa0dfe1e383cb20190dc6224846e821b118c2394019821a0064228410d89ae028200cc0190057134c05040278c32240a010c0e1239d0066479837d070224044829275121a00644e188ed133e272c42a821d01be147c0af810c803324341be8381120a0b8c01388f30aba09d4010801902fa024c050837106f60dfc3b486cf04b654a40158de71c5238947138def1bb238bc118805f0b2e093c31b85d50af24e9a015c56111e600ac14f82a306fa242c71b8de51bd624449f9490b8ac223cc015829f05460284356837d070215dc485866b0a7a18dc6f48e331bbe017c1278911a7264e42485c8af116e42443e9938f1b9e4fcc6ed47698142241434f88f30ac200ac3b494c1053e1a0c48580a08ed30284482869f041e24443b486d29223008400c817d0126243405089050d060df41bd82e311e61584015829f0d86028436682030d5a15741bd837d06de019ca0684a1122236ec6e48dc11b860a9c66e4911857e2b94187880390061f2a3b4c0a10ed241f4239490d921a0204473490f87963f32486c02b0042009c00c943c90ab06bc0d3885492171dac369490591ce254410e88f312ba0c140ae80210aae095c0158561054200640be8093120a02044b4490581421dac480890528a22562482c96101be24a40d3890518420432482c0df05ca309c0864903848e09f247cc69f060123ce050876b11ea24a41c0837f238a23cc4be8505133123d61a78bf091e702843b580270aba1bac1a8836f040209c419c485d806e35a23fdc5b30fcd1b8e3a3872286af1d744e9424ba1564e92050c9950142135412586e306ae028426389cb134a27a42d988f281431fec620837d0702028493a80210032024c010855710b91fee26180a18dc60d5c12580a10ac2153c2ae855712261fec26f48f38fce23ca3fdc9e9043e53f44f2875f210621d43cf88a50ff613ec4ec47fb86f60dfc23288f313ba038407d927b0172476a371c55d0aae092c268854f0ac2130448984cd139627a42d989c90142134426684c113963104a7e837f11e627b40408e3a86af092c05089e7098e24641be838124ea26f4184815d29fa27bc47c821d06ae1ec466484c3139d0d5e47c89f50a3a54b43fd8783120631440d7827f06ae271a125c24b09a223d437184d5139d1b8e050824b09a223d44fb952b2a1a54b4a7e89ef0d22147c1bd83810b6626a46a990b10cb61b8c25289c70336238a47ec22911c523d6473951b0ebe23d49478875114a0dec1bf890511fa1122482c5ed254e263247ec027003223f406748f5805600840138019287a135412548e386a245b2125c24b08a315842a7855d0aae3e22125c0a129fa1144471824b10de23d41ad914913e2513c4f7424b814253f447e88e3127e085c228815f0a3e1fec48289a706ce1e0c0d181a7138a495412589bb04fe0c246284905814253f447189c1134d240e4a1952d11f206a44fa878291c7238c22880a106b645242b0854f0aba155c39648e388a223f4050821f02be147c84184ff11c524061b183671339238e43987fd10de238c48089030f06037c4954903834606bc498824b24aa09fc928892e92030d9c495445191fa114405094fd005600640aa892d136a240427f89b692030dec1c084a5099a196c4d8899b11e226e247ed50b0141114648580a12a161142478c75d1aa51146478845106160a8c00c802b02aa0dec1c084a50cb64cdc3ae898c91e304a44944451842e087447140a181422662128cec11dc20ad477540a184a211442b0854f0d1600ac1bd8019070202840aa84a48143009c2ae827104a2153c2b0868b00560894050836f0e7e499c14f907312b102862a78251004e157413881c308a2158434588f12a3e15842a7855d06f6155c4ac890b130a0c2c33090091f82408c0508e9291e30dec1c09502814300f405048efa4ce1cfc5f848c38442445a228c4510a9e134400c80270aba0dec1bf84d50c0e033c460c44908e9217612b826088a315842a782510d160514461425184a213442284855939a472c499445190aa0944228814b04522174477836f11ce1cfc3a180270aba09c43ad837d06fe23049479259067221d423191790f3e01dc4ba80fc91df21741a688c1931a1d6c28d85610a9e15742ab922510ee26144b086dd12f1217611088e690ab114442a82211205215612884d513ae280c22889af1402187e30c940489d7187c8e3445184a21354228894313c611d2228c9fb13f21d5c128814b06f60e048e589ef0a3a1b6c25284d50cb6273c4fb84512a5a54ac2d9885488a30df41c086910d265442128c45104a225c44a1815109d627dca9589fb13f21d5ca96891906f60e048e584a5098627bc32d89e713e61b6c3488883112222f43f886bd061226f44d48a9d28a20824105874120fa0c044ef8247227113ae4fb952b13f627e43ab952d06f60df41c089cf0b66472c25284df13de196c93a851d0db6215434989bc84a313344b8802106f600641bf8c41012613044808251120a24cc4718945127621742d98081127238ac71d8467084224da128c9010982230447e837b0702472c0a8890d13e609442528bef1292196c275890f043a23c447a84670a0223ba487c90f123a244448b85b308ce) (ReplayFast.packedGroup 6 0x8ec7a982371e82031434580210896426c9b58f6b1126429c84892d305024fcc22b8f6886070ad47eb8e7d0866521493240a1818a239411d8fd91ee60acc78482a3047600a411b8017060605548c382e712b62494140895f014214144bd43038d5a0b9c11d823706ba13744cb8303230e0bec48389770d321d5c0ab821d25891a2e11d82391f6e3d2415a8fc089d3102423a44dd85ce0d741a7891c818b0a8c17385630aa21374345835d0042031423484e9124a2604284896c818b0a8c2a8856309ba1a2c173801f002e0d44931807701262444268898912ca20dc47f88eb11d223dc18380c4906f253430c85630aa2157c2ac80df0e5e26544c2472f844208644a044dd8cfa134c26e891f13021cbc47d89ff137e27443ad90af09ae246a397c4dd09a6260447289650ec2247c4ad90af0cf7135c48344e988ca008226ec01f046e005c26c84dd0d9e024c13043fd9df20a9c7844021931226b4472802107ef210c437944e8043262433d88e512e626b4110894d0c32467c603872f07ee175c4a683fd044213fc27384e90042484c3cf8875244900861bb8221129a037c3b0851b0c320b9c19e83670fce4894010856910de00c402c912b101222049ac832104f90ff61fe822101be1d8430c914518361fbc89587a1113e13fc07e92b50c6200c42b4935c8e5f23944c4867b12e6467c4d6894d0ec2186439787ef1152451495a86310ad2109ca5c909925d51cbe43b944e8cf723944d682211312253433d86958c32175a33dc50b129a186428380df0ec225cc41b872f129a037c30c82210a0e20dc3f7827d228a17bc2f987610a3619ec42587a301fa03ec02b88e1135d19ee4a680df0c32141c41b87ef04fa45142f785f30ec2146c1b3822d233e301c1bb80a300be26c41e489af24261e6c27e86ff110247bc34b86950cf526c61108761004126be40882e7067a25341b3822d00624d6496b86dd0f222214a328320906f17bc11087a1106e13f407e80fb0062467c04d8bde935b26043fb801f002e13442358093099e498a4bdc351132d02864af80a112f51a662b185510abe15643488699130a247c4ad491d932e24744ad49ab90ee4a3a4d4c0711845269e3b38a82934b25c40f449a3844645e40f349a19efa0adc7aa443f844a1d9c1ae843e933f03bc016492b836e24aa4ced50b0c15266e055804d21cd00060008009025d01d62ac859f0b3a01d401640f781c2057c040839d01ed266610e8081132b43a4a01467b9b724fca2d0c5a1288d006600c867a8b8300642e04673803219ca4c6c019295d25f600c947a8ddb00643764979803252a24bac019297d25c600c920a92d30064a2a49618032293a4aec01927a9050e00c814292b300646044951803230ba4a4c01924f9050600c8140829300640a44947803248624a2c0192279250e00c8b4a82e300640b846bb8032422a307c0190c1d00b600c802c8acb00642b2462b8c561cdc35d45fb8e0e17ea49fc1d128910ac619e82b0927701cca754939884a4bba49bc6e90e3d24ce2b7934c9263047ca41492f807642ca48cc57b283d245e2b78ae4920b02a492448df87a6532a392c307213d1b8601d92e087f30f24370433386164292173c2e72a160cca19ad08306120fe443942e98052005c268815485cf4524173823b04720ccc19a8905066608ec46f42e79302146c492821b047608e4199833512be069c497894d06ce08dc1738f431eaa09e413b89890ec20bac48c42e7924a24bc0128017019e253447280df1302146c10d823b04720ccc19a895f034e099437c823713121d8448b850912b60ba417394271f4e15d414091aa85cf245c4ad83330ece1d844a6861901be146c11d8239066a257c1b382eb0e4a0b9c7e747258ec2146c3c181ff113e2044317831f0bda1b5439242e9929a037c1b3823b046e39cc73f82e924a524be199894d11ca24944c08989228a18643b0912b113e13fc317897b0bda1ba48a348df8d0e0b62176c2ed03fd0c8618f88df064124b62f787c69257088ca1f4929807a4b5a48fc23b046e54a248ec955132207dc4af43338666246648b895a866708ec199890385b2128416b433392aa158c11d80290aa208e400b90730d161daca558bf106de0554100833312064fb41828906922f08ec11b82fd05f61d04489c20306dd244611d8237230d237e13288de921b08a48b6490b888a4fc2482c95512be0cfc492490392aa265c1a0895e92033b4c1548f6090fb01dc42cc5ad04c10bae18e82e905d643c23fbc4cd08dd1f6e1ac815105bd1f5e0948155037f08ec77682b51d8902860df80a088ab089c0f443378e8e1d041a6950f066d0e761ce884310b2115439b8d868c370d3c1d043f98d2605743d987fd117a063c92886bd024e4a12042c639078e165c2bb803706e6015c11882ab05ca4fcc3ee87db0fae20bc3c688230fee21f43bb932f010a0e245f082890c360fe4070818b030606ac29f48f389660d52473c3370666179c42448878d8e1b343a94561815646fa2aed33921b6019403190a08aaf2f3c56b8505178d0e0602083808a9f1a742d54381910e0e2a1bec5972201028611d82390dea0cea015c02b1c320f24813402b878e0f1470f4019803202842b0854f0aba155c267872c803300ac00c437b8aee0e2a00cc969131a00641bd837d12a2239c06f87e7289e)) (q (ReplayFast.packedGroup 6 0x1e2e24e8a0c8f0b23642218c7c8d33149c29281d1007204ac09781090d32343a1d7c3af1226016c65e8cc1093a336c347881118aa01740e894950586537445a43af82c6244c02d88d9083e15b41d78041183e1f0c3c58785198a0f141c2919111611e2e489805b0ada236420f83c30f151f0e48987708f171e2c1c243af9226016c2b6816311b2107c87b8821113a0ebc60f8785198a0f1445885b709421f0a458ccbd1226016c3a285230e9e14943698cdb0d6e20445e48bcd09fa41da097c107025e0aa415b8d3e90271e1469643af8786244c02d856d11b2107c87b83830f16049c3e185b7075e204a3e1ccbd02c6307c489805b0ada236420f90f7103a427441287af103642440e685b90d6e20fc66d8cc509264fcc18389068f1732f41e1881d213a244c02d856d039a03942dc86b712350ebe65e8821113a244c02d88d90b6e336c35b88110a32111466b416391b21e2c1c78163198200dc1d7416392261f0c46c878b071e0f0c0b180e5006a0ebc4588057254a12846b248b1916216dc02c92a51ac90ebe489805b0f861e2c1e181cd11b2107c1d788d30a864a7c41286b712a91f0e46c878b071e0f0c489805b083e1f0c694478b9226058c072805b11b2107c24f878b1a520f2c3e1c8d3006e4a7c412894d0f851e2e489816301ca148c103852709be052c24f84a100b6073446c841f0f16256c35b82c10a8633024adc91302c6039424f84a100b6236420f8d650796234c01b929f104a255652d894d8f1e4cba3c5c91300b62c7c35b8d6519b61cbe1e59210840f244c3a2874f09421b4a0b1c9130e8a1d3c093894d12aa058c10384930da5058e093894d12aa2a6c489805b11b20f0c1c781631a52343c2b6810722fa0acc65e416391b20e3c1e18127129a255454d803300ee244c02d841f02c61e2c3c787ab104a1cbc08382a9025d058e01980870b16058a103c127040e084403b81a10a46149c26f4955840e084403b81a11226236420f89351a6a0ebc24e8d56929b049c103821100ee068423b8935122616dc4a0c24704c124d648988d90e8a148c293874f0da64a4426f4925a15a2134546491f806a4dca48ec7f30221246e2508cda9227148c2948a8e92232b8c0808adb05a20a7213ccae3025a042413c4907999a4d5c64048ff85ca044247dc2e527e523de2bd82bf0f2923ae023815491d3380420e433796322c6c27e8b2085df149429382ef0efe0cdc64f48e5a8c2002c84248e18af20ad4a0b48118c6e18e44088ccc9097149c2928d1b0efe363a41bc7d327191ea646c838f059600fc3d48245258e1f3c0be889d0922148c293934f18e1204e66d8cc118aa017409388c7094a204654d8cb8901f286450a84fd142d1f5e2b6804121ed1cbe614844f1a251cb686b804121d91b7e1f884de875f016c1d785b68d331dfc69a468ba236489c89c467b87ca1292332c1511539058e02b81628cbf057c94d44dd952e2a521d0c21f0616358219bcd9305963332177c2ef195e320415a8c8885df2f1469082b319b50ba62ad854d0c1109e60e98d4684cb00449bd424b8ad615bc66d42499536344a116c67d22fd03de10e80f683fb0cdc9cf82ff0e7e244a0e4c6010c0625a20a4c0ed01de05220dfc11729e5031612592ca80530b0c0c492da80430a8414e82d10741007e00f895505ce0d6c4cb80210052119423488e5003e0b9c4c48981018a141c49a8359136500a601488e51312007c17380c5124a0d644aa40c5929a483c4b640298042119c472802904422602014c9890eb2253430c80df003e0b9c1b385630aa2157c2ac895512ca1cb4a02851b130a247c4ad89ab0fde20448a2827d06b20d34492895f034e0bac64d40259cc23a4c15a8e7c803f262400f8279018a0b9c1b5802511ea0d740e48279047600a426e81bf056e0b2c7a940298aa2157c30380c504f21a2c00f894d047608b411b895b12be23844cb828104ca197c3328f531cfa3e947eb8249250e4992012c2e7129a186400f827911ca03140128017019e0bbc01483510392257c345894d047608b411b826505d2256c470892504420a040d38f531cfa3e940fe803b0af2092436f9320839308ec7ec895b0502257a014c025002e033c06282790d160a8c17385510abe181c1b0831500523dcc8118e9325a644fc93240298546005c13c8029039224940be87d685df007c13c80c50ec21d64174899705ce0d444af42e9854608ec4ad898105020ba47ec8f5305db0b2c77641fd929a037c173833d06ce0c7c4068811101e204c3fe87ed119a0bb40fe873905dd0bb617688908cc71d642fa92b486071e4496b401f803e158c2a8855f0ab2247c4c24279803e158c11d85510abe08dc2ac82792a52261213cc1c9060a256a0e4c01f0cf6264200fc01f060e0c2c11d823712b6461c48340a18252481200fc8e5018a0084173894d0ac608ec014801f0aa200942af82370ab2005c34580a10cc2198c0e482b505963e940df827909ba0c0c2f686090c0e2624233835d0e5e1cb46a48465287913761738025002e43ca0e4c0a105ce08ec01280171ea60adc0df81c921e639820e4c0a104763d4c15b81bf129a031434582371e8209e465d86630cc2239406f82a300420d9c17380290aa2157c00b84dd1ee21824303898908ce0d441ae875d0e5e257c0aa892503920bac8c3895a89bb) (q (ReplayFast.packedGroup 6 0x40924f5cdb11d1d27a677381891f79239e05488e704d9279e05380ce937726ec74b49e58ca20bd43ea856493c7084c0b8877093c313141aa49df841608140f549dd8e8e1cfc36949db857e4b1a4ecc04d08861ad24ebc17b04251926084864893ab40ac1e58e1a93a73ff41658efa93a3161422092e2939f25a42f449cd8b0a110430449cb888a11ba4e4c0330b19271e25d83ba938b3de41e58dd69387110c86249c1a6e225424dfc197033e084a4dec2c31ef926ee35b8e9893731e2406949b78c86095a4dace6d0d6e39c24b8c971042526ce08b802c936326c473785691cd926c62b785751d7526be58f938b14ed26b65308a5d14ca29a44228a6a935707444cbc9970fa126a64bc84f493431bb4278487f90fe4b924cbc0390f5a1e5c683499195ba1e924c4d2f10479261647c83010b3617124c0c1d11d1917ee88585fa92f715d42bc8f3c8fc300ec3f0803b29e125de2e58bb092e7194414e496d8bca10724b2c5cd212d257e37684f692b704240e88039124a1e9409848e5a15221fe319877e8a8f15c42e5837709c618dc43f85471076214c47249559cc2074476244bd882213ca0ccc50b09fa2b520a0c4bd242d0346025819303321e240a080d103b21a3a4a6c2052391251e0b68212928b03b4239493da9ae268476344f98d060b82209c4130de213e4231493586ca057455341fd851e0d340fe44838906529a48dc3232151050600f8789009605040684915869a4522489c57b241924461ed88f291ff0aac47f406f80de01ac10948d980b20f2446c41cb8072072a483c56b211d23660c48033010d22c62bb9196911f0764109488d88425462443c6eb06a21c8a425c69f0da5079e11281b5069e079a41fcb431672204e2fa8b468fb3084c4b887d880b7016c4d445a180b616822aec05b0ab9204602d88868feb016c95d47d980b635f20f9c05b03e51f5602d94188f87016c90445ff80b617fa056c05b01591ea602d94d48f2b016c48a478b80b651123c4c05b27a1193e02d864e8c8f016c323477d80b64f4a3b8c05b20e11d4e02d90d88e9f016c633465180b619423a2c05b24d1047602d811c8d33016c4a3468f80b64422325c05b2141190e02d91728bd3016c4a245b780b6431a294c05b2171149e02d87d48a4b016c3a9421380b6084a291c05b0c9e1f62272c05b03b235f223cc05b13520ef205ac5e9016a10d420c43af80b608dc38887170c0245cc2b24385807600e476241c5820a071409842ef8b3a0f8a13cc5410a7a100c00383ac84974674124c03b25a108462cb87c6840f1f2c84e935e839b00d48fa41bf8c6e13920b1d32b00cd04be21892b081cb00448ef405d808e024423c405b81ca12840728207122604bc0be805b11b2107c29185270496127c24a84df078601740df81631982333466d8637296d058e0df805d025e05f429180e5040e149c26f83c3092a127c489805b0496073446c841f0f2a35946ab86b70c6e058a0dfc05d01ca127c489805b0496236420f8cbd0f2a34a202ec91301ca049c02e812f02fa0a8c1088cbd18c234fc15a82c71a1e06fc6914211825e05f429180e5040e149c26f83c3093e244c02d824b039a236420f830b0b72223c411838519820b046b241638b72244c02d824b11b2107c447888d104622741c28ce91ac90396097817d01ca24d454d847712261d3c3a286d302c6016c46c841f05de0b741258b1f0d6e336c24887951ac90396097891301ca058c0c4817d00b6073429185270a52127410883050612092441f8279198200fc8fa83c310f2137a13cc91300b6236420f856d0fae1e5440e932719890926489805b11b2107c61a8c1f0ada1e52108c49d02c6244c02d85b7025e03940c488d9083e08443eb881b104a42443e993f3122e331441f8c1e8423330461a856f15ca20fc3e495271a9d058e097817d0a46149c46c841f1226039402d81631a521f5c40e909d0422137c1e192b11979084635684d302c634a4489805b039a24f461692c11025058e097817d122623643a285230a4e1d3c1c7878a825f04bc24e8163075e244c02d82110ade00fc46c841f0efa34a2108c1630e9e0844489812f0b6e091c180805b075e15bc11781cd11b2107c072805d0946126c3ef8c611a5234d46878373241a1fd4321881b0f1234c20b1c913025e1dc43a78211122604bc2db82470602016c1d7856f15ca0afc96387d102021eb43258adb04f21934488412f9226016c1d7856f11b2107c347812f02c6049c15f8ce1094a1e541244163825e0ebc0b1891301ca017429282a305820ae41538c4d18fa34846a5819d037d1496489805b075e04bc347874f0e8a1b4c2b788d9083e148c29287951aca1adc58f814b02a2296455084ff154904be347891300b60ebc2b7816311b2107c6948c2d1a7e010c90688250fa61a64630812f01ca1ea49858d0e8f53236420f891300b615bc694920d1042227469f85270a4a1dfc69a819d294a348c3c2c2cf037d04be46c841f1226016c1d7856f0d1e34a490688250f5e010c093812f094a2a6c687469991b2107c489805b075e15bc3478d29241a20943d7869900b91a3e1d78913093e03943c28d3f0d1e318434c87ab0f9e22ca3c2c913093e039446c838f00b60ebc2b782bf122e338496387d10f9e04243d6889d025a07443c287a90d6e14b433787071095) (ReplayFast.packedGroup 6 0x1adc2b5802891db27c42198ad488a30ee41dd855327310dfe476837f08a139ce73891d31d45399e00e80f11ae108b611686d28ac310e42b04bc18e1a1c2c811432f865e399a5cbd0d1270203f20bbc1771f992e065c08e7294f3131453c923695232f04548830b172d2bae0528aea9faf2984539830714bd3f565378a4d09fe29b27e7c2c720113f3607793e89f6f115c74e48eda00a23b47054c9f841e327a760cec11f4b10bc2168e909e4b3e942168f249f4f04f40ec805b00593e968038421202d3e265d38e2c941f08645074a058442086c5024f7f8a0a2fd27b0cf6523a63fca7a1c6770d0a1592792c42720013b0680384331d0d17e62ba85f904893aae70b82cb1b793a9e7ab82ab1f093a2e74582c10556374a745ce07054e379273fcfd11ece0ad48044e7385b24cec17045fb8aea17ec83a4e019fe64ac47b24803803a3802189c31310060912733c5e70ded30f6a2f8c3c9c832e947f9407180e2118a71bc59d08c538d61b5832b0a4938ce06f91169c531a8c1804c3d9a2e0ee461e85a50601387e17e807105f5386e21c80d29c1b14942d086aa9c03006c0e0806e9beb1a8c17e4df183ca03526f5c36b06d20cac9809387210e149417c83289bd3111406a47879ae20a82337c4410c1519a633785390cd1054e3c3812c827f054c09f4ddf88ca182a523c505148d373e3838e14823f047c19c49d393a63d926c7cd71053d09461288d8f05660b2c7dd4d298ab634a26e4cab9034e2cd249ec57920d90ac6158893c9b871c1c7cf4db983aa074c7284db38e2e1c4456d4db183c607741094bdf8e9a2f7a6d6c549232936ae14f93710f293326664860a9ad3074c6b44d939d960f147644d8fa2623d426a7d0811a9e10847454d8796364a8452f4a199e0a3dbc1598fd4942b285450c842b08623c6a6bec5830faa1c443034d798c6642a26b8c11f0236084a6b4c70d0a2932ee3b186d28bcb1d9c65d45e18bc217926b2d3070835355e33992768bd317a40a082e69aa715249a04d4fa1023a1a69ac0431a69352e3b189ec9a93115c8f88d149a8f1d8c3914d3f8eba47aa352c03d0d4934d601d803f1ca134c633f87269a5b1d343a4865912b134a62a686069993160c38b87d50c110fee29583fa9813067460443af8c060eba5ffc2c1123d27461f9855c92eb0b9c4ba41c580720712378c5752971008632680208cab195466444bd8eba2ffa241c6f10905104e3108412837b06f425e48878ece221a198c6550661023e1f489d08117023c0458d23803e00b2690c51f2451346e1bb95209a271d7493f4d0f86ca4d0a683c23328c923be1a788ee92934ca44a44ce1858a0b1c784493185ba24c41704a7d85fe4ca40b8460f94fa08dc17d448789be4fec93a40758b36167426f860f097e121c03a4cdd8c9e268266dccdb1b5a108c6d94cdb8862109471e4aa19542149266bca65168a2c8c5a08333162133360e9870499930c9c14d4cc596362c7c6b88a5e9983137c24a9274997b142c5bc4cbb8dd2149265ccd17165104de0a38137005932be5a8869116911aa626f86a925bd2f2e2198e9295c730e40a78c9e95b3168457145579c323fcc0c48f0a8333155c0cc8ad909fe2f2a358c4a70d6125e64bc84f2993f082405b817086630cc408f82a0991303ac96e4c8180863982352c0411c9516ae35285aa98fb16149714c718cfa5132041c035010510f621e912698cf0b443a54029806600a2630d1810221315641290d698a3179c1374c4d898e4bb21bec37506f931062c38398938f016c4e38212986b3fec74284311fe530be1dc83bb0a924c520b7c16f0d5530b617186aa9703195416c460d8e2a176c3064a17843a285a54bc78915e529f635182fe85e3057497382f094f3191c54b49af935e29e41858b8094f329e453e4c29804609b2613c40b0bd5308e2be8be0984315f430446c18eba1b025ffc75f0eae2ffa60fce051fce0f1c7f04c1b8aee15ec98b8fa0982315fc389878a95d702ac23146f38afa4dd4a1c871b0e2a1e2a099c18902650fee1fd850b09fa2baa377c6ef0de6170209fc13f00592f7e3a38bde981f401c70a83c7201d0ca619480ac9813039499c4c07937e34e25f7c6b71f8d2f863ea86068b4f169c369869f04ad29e61838a788657179c1954bdf8bd61a8a5e7d2e509492f3637a90fe9793160c9958606978b180c30086a286570cac1374bb18e822572425c76b10952d2e3b585a695c7016c1df4add8c861dc256dc6a30a492b5e7b98f53056e3b1256acad51b560f2c75349fd9ee227f47834a9b9536399256ace9b1d3e0f246d44aa78bb61bbc2b24aa1a3f61a942b24a9b9cce0f1473647c38a6613043e14a978c9e1292547c01924ed031635b80c495073aac75183c71b69296e74884271d15293e75186b71d3d28669ee8f2e942b394472c84231ca528362d083bc8d4f1a9c78e8dc9078e3c92353c6a707960f146e146a79b820f2478c46a38d4e1a8c2b24a03898211d2500c55b054117962f2852493ff466475849fd85663f5a4fdcf671ede0f147b449f98d5614923e1c2130f8605ec4fbc11d094927d6292833b0ca21aaa194c3290425050638a871b0a4901c6038814093e71adc81449f1a0b227be6bc8e2d078a38d2487cf7f13de243c6f849ef878a0f1c6fa49ed92d21b4a4eac1950336084a015c02b13aa)))) (q (q (ReplayFast.packedGroup 6 0x45647135195979e0b6a208c41108914646161932ca31f13c438a90cc9afb0dfc36182c11c8d23a64748e9f085a3aea474c433085e412a090c12111d12ebe3a3873f1af9211658a8b17161e211457b48e9816613b44744bad86aa0982568cbaf15a214145d64a01864628049615189a3023e742b88f9ea30315bc2b585691f4128165b38a05169945f62c2860926364cfca3185dd0022495a8b7c60b267e42928b3c585278124f61229411127945960e88516954f49e455350f396722cfc2808b468df7189c37d4125841e04944cf4a0f842e283a291c523252a123a845c21d211543a655c8b7306862cd27e4cfc901323a8286dce2d1c4e10ac6d447e58d261d743f24bf789fa2fda85cc4fb16d942163ea907ca077076c0aa502981be03ac5134fe7945628b427e8a329f9f2c345568f618a162c1a742c0a501e139ce30084709a930dcc1ba903a9a43402415a8fd097c7146c28f852117c5344e51f865120e530462b793e30b71300664f88f897f742147854b7b85723f3a57acb7b1379151e213854692fb4bdc4be4af187be3522576c34f22c916ae31185aa95c714ac86d49b386a24eaa399c43729e9156611d89b280eb156403a43218e660c82175c36305d52b361078ae295971c646084ac18ed627b24f1c23713c5279611d89e489cb0804272498d86ca348230ac5831319184e26a805c849b184c30a87c683db45940f681b304992a9e5b98b670a0a2ae253bc89d0cd1294e5298af115ea13f45764a3f9a2626f24ddcc9f1c5126be553926680bb133402e47ff8d2a541c58046e38a0a2d9a02ec05d05c20b6408b89af0bca0f0c1f283f1088a2b3c3ff86010c06221c3b3916d264a1b8c10189610f511ffe20f85ed048e0a8c4dd84bd159a1ffc7398a3e8fff2dcc5868a7716ed1a8e35187fe947728ec0ea81d31c9928fe8b790e90d6e40a24ddca7316e228c45ba8b0b043a1a524c4c03b131126be9ff805c842b26ec742405d899a17941c78acb0bca107c1e185ed00ba18043018bfb0b9e4c949118767110e3f9c8b69073042a080c30789af17263d840ea8ac0935f26bc51f869516352feea85805c959f0fcca044aa396422abc2858b1a8b9f004c2e748efa792149209ec14f027a00b214dca7f268d017602e8aa30bc901765659073053601742f2841f078617b423283f104c2091c47784bd159e2fec5868a3319be2dda5fdc66121712b3e25e8acd955a2aec66f8a1094a7300428584ff17f523be55e8b5d16e228c45ba82192a0d0a6e56590731a52294c477926122c9047e14e811f05352b2e2f289bd154717b42328aa2958b177c8c74ac1959a2b3c53b8ac094773bec0e88e848bcb13542f247ff993e0bfa2f2c4cd0c1645b410290f30c1645b410a84710ffe17b422c85e514762b2a4f9c9f3204d28ee5628b67140b140c55c41bb8bbe06ec8f147ff940a05443ff4a0585c21ffe3ff899d0bda133458f8a3b0ebe281458e4d139b0241ca3ffc7ff05d2182c4438b7b94a641ca565caff169a2d3c53bc6191282175a3ffc4d50ffd281650e8b1315ee47ac55747ff8bda182c4ce89bd15961ffa4a0c21f14091ffe58f916d2292085451d875f14ee14bc58e8b7b0612344c93787ff0b5a01dc4a04acb937a26748a48acb0b0a459a565c5ed1476182c98d85e51595459e3059167110e478a8b3c60b22da080c1009167173e1b8c17f4ce18eca46225c9ce8724223982551ca5f163a2c6c84b8b14920f1adc4834a899ee64ac480449d389f62a8a4dec9d3057b2e4c15e89bd1d8d0af615e82bb1da9274e4e98ce11ee60b247624a7795121a5453b4ac5a7ae1424562517387ba118a8b7ce411ec92e4e15f82b905823c5a5bdcb7b0d2a2e4a8a6c81b215a10028a3c25b1a2d44fe6b88298a0ef081483b4cdd8aaa3372565d1f709f61424565513d8caa4f3c56e5131a16a07a2850c1e103b61a3a48cd0a112323e142b58f80a24f00ec98f508180d20f7c61245a58e8242042d2881892fb007c9b6897ca13f137c8eb909e9bff0f146ff4e319c6238ec1e28e26a237129426088e4a22f1ebc0964fa7898248da7bfc1df1f4d34fe38887170f15054e0a9808698033dfc6004ba9843614ba19ac21f06692b1627d869515892e7e85484a496ff1d743174a3b963e2dfc5668ba9173e34fc51d51098ebe1af22f2c6e30bc9440601b80411b6d43fe0778256a1e74c94876d1b508e1032606492d69ce707543858e72a1d33de490890269557137c24a83b7097d2966555850b14b1439e3859372a1b712f43ad8761180542ce8598524933f03b44cf50d98faa509429250c7890a1962860cd710f511b8e3a086e28b570ed42d550b9868a40a2859c6430c4942ae8d088cca14b250c39150a1923215e42b7904ca13f4bfc27950299efa4ac4814509b85321fd414d8d7108c24dc284cc7412101425e10f9506a11f06dc279410d886e0432845c36722dd421e05f80f8a10b393c2128f0e9cbb39a49758e5ca1031d1c3a68aa0a0fb16842b24e639d8e07447314fd79fae0c141858b2ca0b7453471684331b5141065898b510616299a723ce4720b641041e4904ca0ef082c56c5071945a02fc55c447988be11e282cc9430e41414e35191b8829305244a6502b8d7645c2542ca850f99409606680cb0d7506560ca900d8f12488a7f3c1170f293f369518b388053) (q (ReplayFast.packedGroup 6 0x24a0cdc059078e48520cac19b03291a2e1ed94e88bf3328c3e48827006a15bc11783750b2201648c688bb04964eb496580f501e61d7430b869102be12bc454888524f6172421987c70dae4612257c85f03fe4ecc25742078ade328c1e48206849715bc1e48059056d043e876810f1df2096c7f78f6323fe3f62087c2591c0e043c7b1825b1fde46348b5410f821e3a0c12c8e071ec6096c7f78ca31fb21f2c84e85f90496091c8b580f31ec6328c3e8878d00760f2445d932f0d720c2c57b849f284e04bc7f1424b8fb643b412582d88bf3096c7f78f630ade44c409a8fe884970cf4151825b1fde3d8c98687cd112a1f4441187c9214e043c74190cb0076091c1a6835b019237ac7dd868b1fe210cc2e686f10bf249a412591410c4e069c36e831f244e2332345c60b083e113c662413587924d7a087c68b20e6096c7f78f63026a0964703868b261a1f3c4028fd905b2043c9828b0f1fd222ec1848a5e821f0b8c870810f162d1a7e34f8cba821f4524187810f163504d6345825b1fde05f409a8ef905623f6c0e190ed1ec61f8c9864fdb8d1604d41588fdb04b63fbc7b180d5083e0964703930d0fa21f344118895089e3f8c026946b21763fc47dd870d0de104d6025813513ce481c9114135826a012c11b822303b201bc0169207814a275209ac13514fd47fe48b82bf03121f443e7878d100a23647f4930505c60c32345cf6304b63fbc12c8e0719461f443c6868b1df23f6446c916b9fd244c62d4807312760f6c1df468b84b63fbc123868b21db0964703468b8096079419e8f6319461f2485390ad019e45ec06a80ab1f76107c7f592eb262622fc3459158a197026c04c8fbf1fd53fb650e8a07060a287a7dfd4e71f7539de2488fec99ef07440964ceb83a20322662c4411fc51f8e865812c89cb0394031801109ca077c347479383a20df21a1c0990fc61e4c44a92d3018e0d0ca5c4bd78166301a23cc1e308f236c25c7c43901a92b468028e0b1ffe3d9c55fd3ad157b174c6514abba1da11d255ccfbf1cee37b46758fbc95630b143824aaf805a094c1504aad8e82545a4d2c01f002a00749bf89a4949b44c40f74a118a3e14745eb49e989a212aa116c71f045a1b9c37285c0903f207c87b463fa67e4dd21bec03b25e632ca087cb1d0d5a297c57b861906ce057c34884a7043e1d7c295851b21063314258886f10ea44ac440879f114a287431f861906ce087c95a80df0fce451407e950904fa172467b8569013201fc087837c80e3083c0384927899e11ca491cb1f14be2c745888af710862872417c34d03811bee30b8619171d16e61848ad088a727a46f7433383aa032216dc1f1252e491a0dfc379037d05861ef84748193032452684d115722aec0b08abd01920cca0b0c453019320bc55c821f157628449128875114a1e7c437912b10f603245578abf0eb6249c4918aad0c3205843f340c9905e2ae455d8aaf157e1d6c28d908310e621bc43a88bd114a0324558836506121a4c90386bd0df64ad455640c9905e2ae455d8a1121060b6c43a879f10de44ac10f82e3155a16e430c9145119a037c3f3807f2752032407d51098c32502a55ac32706c12ace43a81fb22d52abe5578ab515792abe4178ab9043e284455d84d3289e2acc43a8081155d2ad637c882f1572087c16d908310de21d4895879f15762ab450887e7228a1a5406f85b90b6252e4a84807f23fd2abe3cf85b8905f284455d84cd15662ab4421882e9243057c925484381be18644cc482f899e2af22dcd08915590e7607090d1073a1e6a229c4d71499058695a8569043e146c1b380df119a4514a8480fd00ae164c2e68031013202042dc888921221dbc683924d02c21efa16dcabb05b60cce5268a1104422ab430c940509aa2aca16dc75f210621cc3fe88bd08a6057418483330d26494494d8aaf221209fc093865b0a0e0b6c1ad8abe88a72ab4508908310ea1e7c10f80df01fa01e4a848ab1114a21bc421912b10e6216c3af92b50c321f9c215845304fa16bc123824f1a2e1f7455a882f124149d62ee94f8a4df164c2a348efa49223ba934c5cd04d51a9669a86a49faf0a8c7eb4f8d9f1a29ba933c687126d498e0e88988975b4af45d65257a11a03e24e7c57d139e4dd21eec59d07ba537a886c42d190d0ade01a910c851b0adc146525580c603c2549c03302a50496105812494a329442868a92866b1d7c19a5237809e518a597c357165d48d626083b8a45323cc25252138ebe484a90cc49f0891485e30c86be8bcf179c13852138ec22dd2906c7372221482e2c08398a413239c0da92cea40b53141cc43c1877a13241e0515f8e361c543008aa0902f16cca018817079930be2608c2e92bf457ca1c895ea3f7142450251f7894a12cc472432f8ca20cbc292496d92da11228f8c593049d47be38d860a92db24dc4b6871ea38f472c13051858aea46a493250db8b420efa66dccdb21b51b068c286c0841b02cc8e3820ca3c7026ca3051dfa09e39241e3905ca26b4a241704c1b983644d28edd3a1219d473e33f8603238917a631285e8a3931c6c8e451cba88645e43b851c98faa42ca8e3c4ef083542ce38d87152165471617389431a8d46fe5b785b316e146d684c84bea357531c8d5904d0ae2412a8d5c5690ad6413a8d0c2c5258d21b6375886ca33310b454551979bde) (ReplayFast.packedGroup 6 0x3cec2b78404887710ac04d926512ee172c215837d0a0a46121fec8611081062e79d83fd1cb6062c79e8ed510fa328c3e490ad0f860f2479484410876237c8b3844b1e623f6477547c383163cf43e183dd1e611f0e1fe818b1e7a1f0c22083e516711f0e2148e5a856f0f2415b418b9e123cec1fe8e5b1daa15a40188077195a32ac117887d1946091c3e48827215a16e47948d1f00b20f248c688bb11724b2c0c5818301e61acc25783e50fde44e457e43fd9e761f0c76a887d046e0134221817b13b2034c06a8265161e3cc477580a51e7a328c3e490a722b20c54a8582251372428c2a4854d04ae2abc1fe82dd1b151f0e79d88dd16860f2443e8f290f860d5246ec8dd07aa3ca246ecf3b040e3b523e1c44314050ade02c8035056e41d446e88bb040e08743e4875d266e51a23ddc2591dbd1b8ea5088408b73237c79884058856172c04d837d230a141420243fd85e60ff21fdc2a7021d06a622b933081b3032450291fb01b105de52985b9039d044e105820503d103de07b84c3009605ec00f849502ee006c4bc83c31786133405380a513aa008c08981a901aa055423283fb06b60d340648fd516da085c5b98b7116ce28b45b08b5916de2cd46e484bd0db603840af86910c2e0d8c87843fb81ee012c0bd8177035237a4266801f092a006c4bc84a10e4e2a9a1abc3fb15dd06a626680a503ca032c5f88743157503de0bb80a7014a27543718d7506b605dc05380a513aa1b8c0f280d50f0a0cf4025817b003e125400d89790226128424f80b9024e03241ab90e109be119c2998a9702ae06a407b8a750a0a29b20d4cb470a0a2cfa07bc2170f861eec0eb81a916ae2d7c07b8a2a8f871ecc42d818d0102289c518923b14510d5e0648b6d0f8606641ab8fd496db142c27f8b6c86af2dbc5b88a2d06ae2ca2371c177014e02944ea804b02f6007c24a801b12f2044c25080b91c3637a43939149033245243718b7716f22dcc53a8a330eba33ca371c0c924f21b8a70dc17701960a6e8a4847482ef05dc298922315e62fc20bbc04b13a205ec0899223028a007c09e81d903be01bc56784df02ee11ca0bdc0ab1c35044e26284cf09a6135c250849505361b443648f6308ea21e47bf8113003603a457991248227007c0258979257a118c3a486211f52044c0bd802d019605549f285c09f532fe432580cb154d291e2858a469eff007c102820f014a03bc09e900c9ec7111477cc7d518410a6e26b8f631aea0a6c0ef92010942007c0258f7f1df2267c43c4f7f89ae0a6c0ef81d9099e134c00f804b1efe016c61280a501962aea7b1c4c509a612840a8922301d202944ee8ef90ed6436a77cd27708c621e271bc6d10b7a42946a24235846a4cf24e9d31d1c6e17120bac17505f5137626e850713a53a0e1f8846e97832f047fe87071ff51ca639493a89c0f0104098914f21ed34fe2c18d3e9a8b15f4a1c8c230b8921164228b109a3f37341258f2898471b443648c229a3b08241944115822a40ea662ce17056a37ea4f9c9f31fe52abe6b88787155e0bcc3c44c9f80764c8a1eec5dd07b92b4e1518ad3137929de62b89bc910b0af45e48f1490bf435c1618a771041211e64f8bdf06011f6e49d835482670afc09946978afe4d42322c579006a4d322fcd3a526be4eb49658847265d10ee1ed945e87b301a41ec809287bb161421d8608821f3d8c3ed87d11046043c7f188851ec6043c7f1885f1fe21f6c3e490ad07ba3a0c09783c3276e3fac2fc8e070c8a3fa41e2825f1fdd19163ed87c9215a0f747418f63021e3f8c42f8ff1025e0f0c9db93831fd517e61e183c727063fa21eecf63021e3f8c021885f1fe21f6c3e888230bf200440228e0707ba464c7f543dd9ec6043c7f1804310be3fc42ba87db0fa2208c1c583cb078e3fbc1ee8fe88bf3043c7f18f6310be3fc43ed87d110461f2485686b51f7652047f5842319264c4c1e190de821f043c7f488df1fd61f6c3e485f91d06110c02686b51f76217c7f883d3215a11bc22584272625043e087849f1df1043e0878fa90fb61f2484893f30bf23a0c8498fef0fa21e347b186451c0e22ec125820711b21d743498d4524a119160878fa90fb61f2484893f306ea17e474190931fde164c2218f6310be3fc42ba87cd112a42b41178d1f1a3a0fa46628feb0b96109c85b90fd0f8e1bfc3ac86270d2e220c23786451cef112c56f4cc5888652322fccf6310be3fc43ed87d10f2e1f24856803b086633142fc8e0707d24edc7f5849f1df2074496b8fbe998b217c7f884331ec615d43ed87cd112a1f2485684351fd6026c85b837d0a0a51822fcccc510be3fc43ed87c9215a4edc7f58fbf1a3a347c7b187db0f9242b4662885f1fe24edc7f588df1fd217e47f792fb1cee3be242fc7db0f92217c0478e07088216149e08fbb215a2c3c7418cc508de48dc2258ef91cee3fa446f8feb1fb310a49894e77821e3ea402b8f63006a0dd4a5a81091ced33167b18d1f1a3a0f4c1f38fe91fde17e62fc820690bf217c7418b0f9bd2542c945485f9fc61f6c3e8882310bd221620f891290bf03fc7b147db8fb63fbc7b1885f1d0649947f8803b271a08f47f183e7246e3be415f8fd890bf1f6c7f78f6321264e347f14753814a1d4a3edcf630ade4e3465194cf277e32cc5548fe31c0e0a8c0178e831df20fa422180d109ca))) (q (ReplayFast.packedGroup 6 0x1c1c85b8f0f11be10f4a6d8f0c96a718241f28f0a958f2b1c76386091e16178c78a8443086a393c21d8f0e958f18247858c6b0b0e062c2f18f150e4e1c1c5638e4f08662d4a563cec7045e178c78a86091e1631ac2c3818b158e3c342c8804909223c442a3817b1e1d2b1e3048f0b110b31ac1ec83e90a923132304cec7174a18246df888504be3c4a442cec7078a3c345638a8a8c133b1c3048f130796178c78a8ca32562338c5638f0c8c1322142f18f150ae60e0c1f88efb0c1215fc367825b0b8a3b642ce80571e1a0f1c64991d310ba206c1829526973b0f1c9ec4ac78bc63c544428f0b11be109c78748858bc610b478a45e3958e2c3c442841f0bc636fc63e8f0b085e393a563c5e307e636fa442c5e31b7e023c7858a8b1d8d182678588851d8d178e2f18b0f1c9d178e76380b90bc63c4c563858508822f0c30491671e1e171c772809b095a1f24856842903de4bac20184e108961fdc06c4ac78bc63c4c78583cb141f10bc95845e3941e15f45e1825f04b62c3c7858bfb0bc5283e1f38a0f0a5a393c0f784411f99283e12f858507861274296825b1c9e3b644de8a0f08522f0c7874a0f878614b477d8dbf1d8e062c17086450f92424450781ef1e1a4fcc17182e51dde11040f882db158e3c445ce850517fd283e2ce937505ce251e2be8e368bc736fc76c8ec70bc60f0c1e38f0d0b3a4dd43678885937a321a2f1cec70af636fc02b85ed1926474c42e881b0546424477d89bd060a1b3c9f988851e1a0f8469f4329aa1637a217cc36906560dac3218a0f0ee237ac19190e10652251c17c8e350bc6119423384de854b0ae415282bb1d8538ee04481a09c370c2c87147298b261ca26e6cfa322b23eb26d9c9170f9e227415f86b70e0e19a26a4c6b7031533de0c48cf69a630224046802c9a3f15b490e4d1d87e64dba686c57b008641d4681c7d110462352656d311259132ae15182cb056a39346c08e7c98eb0b3c85a4c5d8d6e4e9262bcf2703a23aa23b7cd03025502760c2817f21e1015602a809d0edd30be18b80a324d130b60f780c897d7074c0e88e9697a304248ed40bd8ada02f25e1c5dd086e1822108c37504212db68ec8cdb031228525abc21f28152bbe9c38e3480e3539c0568c51270e01c42924aaf8b0a0f7424889a084fb186413e4aa1a39e34c2272c4331cda139424f8e5689cb127475e88b309ca124475a44e58f9e2274165863711b5128e1688c5681a303442724083a58e00240414499884e12642198eae8933126421690428933107c5508f2d09461264831905f0e0e3e4457780d1155e38ea577c49920be128c8318aef1c7613961f4924325f205442724aef8e0e2abe5ff901495433e449bc81c3154212748314aa18e0e2fac248905e952f433c42b87d3116508d61bc8234887715d421d4a0f84163472502c56d27c1280e1ea8c2e8bcf179c8dd49f98eca24da1ecc04907b101c63a6807093b30d448f246a587061a92447c21b141d0c6e1bb8d4883bf077c44742eb86360baa0f6c22503d90bc618482f093af0b9c82c497b8b0636ca4bbce6125623a1a4b4c3650eae1a4c39e48dd956649aa43ec3f126e921863ae875917a11dfe260877e905f42644b484de89931d9426489f88f87180c4a18aa08c4b176431247bb86b220ba3bbc04907da024a0e2c4210fad033e0829385038900be01780cf20dd106695b9508826f0b8409b92428337160c303418b83163c840cd8f3d085a10622a1c057006e15cc22783cb0b26206c6868d6d10ba150c8488629043a4da49d444ef878a4ac220cced503162a2c79043e3928614a20cdc19b161e396a0cdc3e31b9a3b54277818b1e4215ec021819b0afa4f0477590750f92209c85683f103163c84237825b0896106476f8f29078e1dda0cdced507c6373479d818b1e420f2c277860b0c7e542c0c58f211e760f2c65192b101920f6c3e880bf1e521e340cd463f8c161696a858fcc89df3c242228e5b086e3cc404d841f1daa13bc78b82bd03aa2622277c3e31b9a3b542778f3b0afa107c00f818b1e420fc46a286f30c021c6c38a896925620f1c86c8f2889df107c76a818b1e420f2c95843e3803e062c7908ed507e62c3c72d84ef1e5201a4840863f02c211cc20f843708963cc404d87bb0b4a50e41f18f3701fe138c8a645a58c0618042d281408f77396c78b81ef066518fe84083f3003e18fc23391051a2a0e9ca1c915f2a160ccc78b463f87e64cfc26092ec89df062c790825f1e760f1476a842f1926206c412881d21221f4c84e8f0918ea097c79d818b1e424b0418393f30f7510660c58f210896115c79884252625101630582e926fe4ebc06a418b83160f9c76a820d086a3cc42208f3d0316424c72d897b087508362dc84750316083479e84cf0c7d08360c58581073200441068f290b3a13041df420d9daa15d40c5858107320054009801118ba396c26085310a66133c3c585c52986167c932843b1dbe1f247989091083613bc20c93f308b60b8c4eb418b831637341068e5b080a110c9be820d1cb6101422185b989a211d2202c18b07e63732106c18b1b9a3b5479d856f0092023c1f48f3d24ca1f2484890ad080a16e47988f29086a4b8c2a4854b0a9a11bc22c84750982133c29884d10a66024c12c868f1dbe083461693f2880b062c6e68ed5011e3cf493287c9215a) (q (ReplayFast.packedGroup 6 0x5846258031111203446ce923711be062c6bb837500b21b8ca3881090721113e214820d1112113c6b180d11b3a48dc0c5858502c2312c018947510824f043cc8d0b03a24b5a227c20d02c2312c0688d9d084a51d442090ad0fa6206c2278d990afa4f0466c82411a15083666c80d11b3a107c2208d63086e08346c2416181a236740478d6319b2271c6c28161083e08362228c7b28ea42b4a92416182c2083463d41619112174c03489e902c108360688d9d1112174c4e38d85011e358c66c857b00d2148428e809b084a100442087d3291208324e3c5d301a236744448733886e02ce3998457015e02cc4e3846c8ba733642e98d7701a236740478d63078a0ea449cc82710364a02444c88907e6312a444ccd9078622246bb83d3174a358a444c9391b32336401a856f07860ea441888270f1e1f4c4449367261a4e941858d3c927324e46c28bbd01a2447c6ce4939927231ec0688b0f1b3924e666c83c301a2367449c8d63011e0f4c1f38c4b1aee366455e83a8977b33641e180d11b3a1114220843718f6358c6c289398af624e25dac43915e103460688cd8967700f441bc5732739034606891991ac50eae290851f00b20f1c1d543ef884651da106c18b15ca34f2068c0d1006a15d41068c7b1bf2424c6cc8521104e42b49d68d7711be36142139476841b0fbc6cc820d1b0a10d497d818b24ca1f2442694710dc712446c843ef81a2148465187c9104e42b49d693a31aee237c6c240d198960fbc0688c7b0dc6358c21a843b1b091b8e0688c7b1a0603449328c7a87df312c1f785d384be36621f7cc4b01a231ec1f78d63086249943e487d1215a208ca3a8c931b0a0f0c1e28d7715e20ff60578bd687df034463d803b0aea0fbc6cc83fd1b0a237c6bb85d304b233e22e9c5910a42147c02f90750ba60ec21fec0d118f6083629086e32745034641b8d630886424c1f480d11b32083401f8aef1b0a109c1fe9476906f20dc6c28aef808a05ea41bc5210a3a172c21183ff106e21020b7c26f15de02b42a9855b02da05ba58bc1c927f92b5e3058cc9197509c66c58b1c83db177c1388ac50026008c05889d503da05520f5c1b5069e07aa365c01f011a02243654ab9803e117c03486ca9477016c1dd41918102087443988750f661e7c0c881fb17f527de1599154938f14cc4e349a98aea46a483a493d94760322121c24312790bb60e88ece856b2b5c15a818b0566043a15ac2b505d921562ba885492db069c18f48558ae23dca351c2590d451fd6986803526891a8e8dc809287db04a430440a187da31f2017c02f093e0282128c05910b903ae59d91f915f90286a85914906b600bc60484cf08ce11ac3b684d1094203dc2e7896d0de6039400f82610e2a18048598bc5136d00be12880a1005e1db4115846b08ce133c8a480eb0fea0d6c35181af9246132c0d746a3aa160324233841f28b21a8c38a8a8b09a213043be8855088a338c4aa46a38e3e27e43728fa684a302843b6822b08d6542c23384cf22921fd41ad86f9088210d4221871f0dca1b9c064832b003e107c26883950726248c35182511fae27da050c49d22921c4c3b6822b08d6542c23384cf01d61fd41ad8351083e134426084930efa03240d78ab91a72493c6268b17177a2cf45118b3b166229944d48ce301412c5e58a8129162e32ac6c94b1793f62a2c77e4b1594e616cc5384ab98192124c6d5837f177a2cf45118b3b166229944d480a182be086407083630141283615382bf1dea3bc41e28ef29353068c85e8bb4908b1a9c15f837e90030a9c15f8ef4835f2c7c5888b1d162a488458b402f8eda08ac235950b08ce133c8a480eb0fea0d6c1a8841f14fe20044228713093a11241398015093a1db400e8a0d2a1629fc011801f0df213442498093135200bc20e85c70192248c6d5837f035e2ae26d5ccab0d86338e5a2830b14c932ae54582a7057e3bc2626ca1929de2a2c15f8f1c908b1db4115846b2a16119c26791490fea2004011801506b61be438f917f249229f453f801d00460054233841f10892b2e160818a93ef27f44aa85cd230a32ac749484589a2024c260802f019221147eb81af04a1200600e80230e3a110407889f68feb0d441ad87e59b56008c73340eba2920d6c1a8833d099e08ac235876d29ca1bcc12d8acb0e3e2fe48bf80eb2a621fd408d830081d71b548bf825b08d6119c17e80eb16222d145a18b3b16622c8c57e86190eba2002075c46b08ce45fc12d82fd13f2097ca8580c909a203aa0d7c9fd12aa15d483a910b0de103ae49190eb01d602045398a6314e229845368a5d0c321f92075ca21140e289c5158a1b1462287c0d782170a4203ac1408d0e80db083c0364bfb843a47725a9c0ed02792b1ea0285b3241925c613f8bcc8fef1fdc23846cb844625c2228c45708a11b162c182370c9a4fe42b287110e2e190a00cc57d0d961b142de87d500322f82304c6091e162b1c78990931c9e3b1c2f18f1524ca18247858ac71e260f9c3e688950fa221a42f18f151d8e10cc21d8f0f086a11d42958b5303161c1c9b5850f29c63b925a9c609093a3c2a563cec70c123c2c2f18f15158e36fc5fd8e4f24ca10ec3e48b531e1e209c21a88df1e1a2ffe86f93ac97f73b1c5638dbf006a178c78a85750c123c2c22193bf0f921f345a98827112a4314955854b0316) (ReplayFast.packedGroup 6 0x158443185d28ac3047463280b3018a357c1778d510e0e147428d85610ba7144c0e18b8e8ac302cc0628d5f05de354408e8c65032e21ac43487d3116a174c2b081e51235174e059884d28fa3554413811d18ca03146af82ef1aa210e40cb8c910ba61b8c6a645d38a42147c02c83b10a7a236c1658cbe832f047406280b3032e31946af8c3305de2bbc6a842ef884e52420efc06500c6077a0cbc933018a02cc4588041103e311c06280b30082207c0cb8d9504ba33d409385771a760bbc6b9883710621f4c5728cd485df0bbc2524197808a02cc020881f003e03142e98d7307e601a4049817d032e067c3c48d3b005a0b0c44481011b1a1cb402d893e916324cc4cb80c50166335463f8c1d11624ce49ad886300d232c441388371985265e06280b30086207c65389d1188d24fe2108d829267047444b804318a5246e8a18cbe903f15dc40f48b1885a51e2457c3c70756441c4584777816615dc3bb4897816615dc08e80c518f2207e2168777903e51e2218c42d188d0a3605580a9051910961f788392325104e0e881c591660b2c4cb411d816610942b8811d007a10c487b882110ce071208ec897092222bc21280b3023a24fc6bd411d912e109408e80b30a3e146c21a88df123624cc209877708662f623bbc777127f51f4428886503891dde26384c51ad620dc67687771b1216042cf85c48eef148428f859125960ec461f80530eed104e26080c513f210d421280b30a42147c2098bd317ce17d45f24413886a237c05c851f082624fc4d58a41148a17d452149ab8a3e26ac3838bda935702fc57485f515cd24fe21a907f044e5172499c51d0a3e2d7c21a84c10a3a146c2198bdc923720c441687d310a64994a3e8cca912f10940598cbf0866225c6058d54912f1c1ca3c886b10ce21a43e98897116a4674497936b11c20a8c6a08cfd12363442457c0b3084a10ac290946d274520de290851f23a11dce41388df259635aa13ac09b0a42147413a4425818a10946af849f194e00e40e8877284eb10a4a3782748ee7031424f8ca70166124466a8d8d059613b69e5947c80b712cc22b83bb17c60484299805a884b02cc06284251b1a51f442988212945109606280b30a3a146ca51842f1042219c28881d1092a329a0e2c43328f104761e1811d07ca0fc41ed83f31a9a356461983a910621f4c6518cbe823b04741ed83c3016600f406281c50ba635ca0e2c03d086220dc410886728f104761ed803d078603141f883f31ade36546218837220e0eaa062c0b3161e047421281c509da15dc28f8c5f07e20f6c1f98c7318d2031460944ed816610940e2811d09da148428d846b095b11945ac442587ca0472146ccfd292e35420e2c11d0166147c1f883db07e635646a68c330ad60314693411d895a0a34059811d161e31940e28c91085251d441e8853092a521a146c11d016615dc212811d038a2c3c0598c4f051a206c426947d092a31ba146c4211226314a08ec1c5095a047458780b318da35441468c988a5315f4305933f26360f8a146d4a310362134a3e84951af50716256811d161e02cc28e851b038a0a346a894a3085e22ba146c0b3161e047425681c5051a20f4445428d838a219c13ac51d0a3610a4a3941c58a52148428e851b18ca31b40e2841f21ae206c41087f3215a219ca4b840107fe144462c80950b8e074c13a8c63062a0c8c1468c5a838b058441081c482c3219c30586f902c114a63b98c6518da31cc2be893318424cfc98d85db0a5124ce20f90d7103620848568867292e058462c86f9153d1dce28e851b0ee63544276841f21ae22be499882089db182c37c84ec8ee71dcc04d851d0a363564457841f293d24ce0e8949c915f148428e860b18421be42e394c3080e1ab441e8d27113a0b0c33447738aee1092256c0b3161e12b408e8773284611044578ccf1842530c2ed85fe915f0b2c45987cf113a1f2485684410b0a273430593c10df219a435694c31afe525c68247738ee648dc627477388821614290851d2232328464c8c7f1842026c2bc85c7080e449c42044ad823a2c3c91b8773193231fc627842928ea21043e984ac8ee702cc587811d08821614635851d0a361dcc49f88af1266331a49fc51d0a3630ec499c429293d22be28e947f0f92213486788af092235ea457c7c9215a222e21494748ee731b46298c1328fe1f2485694972782316208ec5dd161e02cc21b8c211786161430586f9023a31cc6ac84ed8a3a146ca51842f2851047621b80b3161e2f0c2c2939b0c161dcc6328d4d09da30cc1fe8475299a047467044ed879218fa08ec0b3161e2f0c21b939b0b0a1dcc6328cbf11163554305851f07fa11d423794cd0a66542c22c845b09da12540a0811d042626fc64884c1247e0b2c0e882f705ba2b22445c03b28fa215c3e989331a4d1dce44588af18d21dcc62948af807a174c6618d6b28fa214c41080fe911710dc30586f90a3a125435285d318d23254217893e8ee7010c2e94425884a32a4a3a437b8aee0dec3b990e4911351f431b884d115e33a2371c3db096611422e9c3c51115113e88383a8841b0b2c4d541618a3a146c210850e81a30f141d440b381a236740598b0f18f502ce10680d11b3a02cc6b1916719b2342c11780990ba502ce0688d9d11120584106844f1b0a02cc6bb8c4b078e18fa2e9c44f1b0a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xffe2508c9487df024c00280d1023a330c05989170f922134a3883b1892635aa08ec00707e6029400f8045016601a41468161074e4ce4016817d088a0404249811d00820ec4663842519a90476003801f008a31fc08e8c9c876315b44ed409381a200140038d6f1886333c1ed8069008a15ec99c8093003e0294650817d005a34dc08089da81a3001405983b1093a353465f83f300d2034499c88411922349c3e989171ab10ec6059849d18650eae05280d2875344bc46943a7803e05841ef8045074d0a360558bb481a3001c00f8161008a0a3406883a78d764fbc2688ab908d90976464883907dd05861ef80690955047600280070a42147428f841f0872244c40d90ad109a11f40058101080200b40348d66818b25442bf9375018a1592053c57f26364cfc5d785b726e900160598493014e0f0c0cb8005000e147428d8d55078a0f1c6c48c3f00b609746c68ced106e20b4415886710760fbc6bd843912fa070c2168510814f00140cb80a71aaa04746bd838d02c2332a1c6c007161e3632177c99d1bd1058621183ef1072324a08ec005014e001c0558439023a43e461f411d800a065c0538d55199624e41d540d1800e107c22284391abe51dc6a840a7892602ca052c0a5014e301a002c197000a02cc2b08005021251c4427882901a20f0c1f883f30719034641b8ce501a2097402d8c331abe349c0c48cbf0aea276a068c83719ca14846ac93ad04b230ca002c0051036209c426947101a1001628e851f023a51c423e847b000a14e41c583c3078a058213ac4a1182d05861d48ca100b64e24653411d909e20a408e80d181a220dc059816104ea09742508c8284eb0964678416187560ea460b411d909e20a41d588570fa604740b08c4307e2016c6238c2b0ae62b9460e416180820474427882910ae1f4c0b08ccf1a6e15ec572416187e620dc12e805b271233d202dc0b30d9e001c43e84451a7e354a003c27502c20ffc01e80b30a3a146c2178007074e0744288886310ce2134410947111aa1f5c1c383c300b610dc3998d6f0d9e0bba02dc2751ae6016c6c643a7895a09d41d483ff0166196c64a845707b653a439983a71906329c60b854319421304a58400782c20ffc2178275075202cc227800719420fc436783b1194e23542e9881a876310dc177400782c20ffc21785210a3a147c28d81d10a22218c4358867104e1e644108a870a6a0ec400391ec874f0fcc256827508ae13041d345d3904e0eac41b8c1704ba320a227c3ff0ada058401e83c5089e0e2213ac1610ba61814a3a90ad10360ea41ff891304ea31fa302c5d307520ffc0b0851d0a3632640e8851110ce20844898cc6895b147428d84ad16cd13b62c187170c0241f2256c3ff070602cc28f851b09da12b4239840908922d845d791b2895b148428d84ac89db13b40b0851b0a2741c45a644ed875202cc28984ed03de181492e80668c0b147428d8b6689db144c1ff83830892147427685130a3610245f98465178e107c30280b30cb61cec39c8731098a506c5fa45138752147428d85d30a262f72276c51d0a3614845f481b7075213b2302c51d0a3e146c5f18bd908122fb22e9c3ff085e058213ac275198d0ffe0cb83fe8b8f019c2af801929850ffe0b080b307fe357c2c185c7107a222c5e18d508b8f214c05984a1092652b464843ff82c202cc28e851b08660ffc433851103a215862508c9087ff05843e783fe8a6f06dc22a4513836e13b611281e887ff499465f43a9894202ca1c6c3a90ac2310a0b0c0b302c2128462741618166148428e819718ca01040b0841f071a31e421b8c6d092631bca38885110a620ec41083ff0a6e43da1c6c19718ca01040b0841f016613b41c6416181660584276c81b109a51c42498c6e82c3065c6328041271231e40b08c6d0166160c5e142ef8bba34fc30241618166065c6328041084a31e42c193c118b2525c0b0883c832f1274059411d878a113c5df40c58bb616da059c11d018a065c059849118dd02ce08e80c50b8e313c059851d219e215c3e988b318a503160cb9093018a02cc28f849109da144c2e98d891b1a332c177947f1af61dcc3e445d3816651f442b87d30ba603140598cd528fe36522e9c0b30c6e065c28e851f0e5a0bbc6678cc7261e237c661451389da065c24885c721260314059851d0a3e329c6508c9d0c6e0bbc9878c9911be3252276c1970922171c06280b30a3a146c2768ca7193a51f438382ef10a2144c64c44ed8ba613b40cb8491018a02cc28e851b19963354a3e870705de2144663851390ca32340e1851289db065c24883e50886031405984ed103e3632276c2cb007e14742768bd1038605f497c481f832e124402680b305de1cb40bd8d7a8e5b147454b45d3832e02cc28e948f152e30722e3c49f032d1586290851f28cd065e0cb80c5016615842bb8037112e171c396881f0eee360c21090f70ba620943e986448eef012c0bd45d38166031440f8d3a8b8f15840cb8037018a02cc2e98869115e42b4426883128fa171c20f877721ae20943e988b319a9171e44b80c50166148428e881f1b1a1b8c2598d830842525c1ff8a111a12171ca4948698ac2065c01b80b30f9222cc3964831818a02cc40f8d728e5b0314059881f19a9174e06280b3103e329a2b0c11d018a02cc28e851b18ca357c38382ef1aa2) (ReplayFast.packedGroup 6 0x2f2c3e880030f5a020409540d7886a424c06b902317962ce206bc435223d02ae1f282410ade0e1480880ab04e6328c80c87c9086a209c5ff40ab84820f942b7838520220f2402684430a5a270c811854b0aa2124480e81090b2e12340559121087a035c94b845b0386078c6248db10e0a1cfc0b890c10569165e80e9019084e138c5db84f3211e279a1c2c8df203209cc22189c30a920a1e864805b01a909ce74981d108520df2120c6811c9a090477e842f0d8909063408e4d1d8a0904783843b1e0210d41208f071d8a1a04726872308763c0446f8eff24ca1f2441382731e0a0e145ff8dbc84e709047838ec50d023934391843b1e02237c77f837524ca1f248488575045e096c9058ed7002a165c9f982871dc609cc9dc8491252d0a1e17190a70b9a4b4c3e38315050e18d41508eec84831a0472687231d8a02c42208ee304823c1488f8f010ea632cc2bc80a703151d4e3e490ad101d0906391946300263b8c1208dbd08821a047268ec519461f2441390ad0ea63c04407c42921be4c4a3a9c2411b7a110446f93bb29b63bfa391c72307ca3bf2391c3c31d8a1a045078e4c8d032c3c3408efd1e0e10b4362ca8b1d891a0684984431e0a0f94955852d0316124405ac65b1e0e110c05a8dbd037f0fa41d540b59e06062c05a8eff1d8a06fc3e48ca2837f0f4c762822f11be3c042e58f030c6e0de42b490ad0f8e164c76b8e7728bd02d61e4859100b21a0441381bf11723b8c22580b51e023b1411785468d031f246518ec484833b1412f8f050ade023c0588efd1dc62c3c72682410fa2208c543460fa606183a1c2cf07070a10d4780843b1d890e167828ec518d6161c0c5838507d215a49df87cf113a124478184330bf61c1c31b86670bbf16cc59c439d86460ad20f5c22503d500de01e80370086368a17cc2f90d0a3aaa17ccdd5188a36da11cc3e10d2d07b6864805a832f19f40cb417584a605d208cc15f043a02041ce4047808e35d45798df30ea502c692f80b10046177c137811903da1bac3b382390d0107b608c925f0162006c2ef826f24c22b14303943923e6160c362825904ae07f442581ed0c2626f4a7689228233497c058801b0bbe09bc562835102320dac30591f30d8a169c17c46c584c22b3c60342398bbe08e41b782030e461a1c2c1867d27b61b1471447d78e861d3477c47c1a4ae4aba389d2f700ca1c4a3dfc3e5099e11d23c1c3f307551de60358e848eef1d3457580cb08d902ce0598a1e8ee715d4459870715091cf65188a1f016628b239dc7cf0a821de239cc03528251c6601f87188e6724943c892e88e5b1cb440747319cde396475f906f0e323ada396ca47149213fc52547259f263cbc38cc8b30fa21eb43e4884d05964dcc867850521a512fe69c8045095637cc453868e80db12fc22f806c8e27018c6d846bd88b64952342c2bf159518166718b10875701141d545e1943a2c6c57b82211c664aba2e9c57721ed16de9c38c290f2915ce054924e8ac344ac404923d04f9105e78f84331ca10b6e38e82db082d150e4ea89bf00a1105e326925b003a008c00a82d106a249cc2b0857304760da46b8841704da150c17a93f70719150e38e8685108d0b6e342864d0ac21274224823b0e261c642b9854305b600bc239457385a20d4496c42db8ac21274224864d05a242d438c871308ca15cc96c829d05b60c8c0118cef083a20442a984c313e915ce24e856107e60fc4224857304c115861a885608ae71c64389823b0c860bd42f08f428ac31934168950b14fe0a7a2a1c95908162b6a29ed08d289d14e638e871717e114d68ba94fb13be1b2a002c00512d10276002809c895f00142574521800a422a28fc00512690bae00282ea8a3b0014878451b800a480a256c0051a1d11e600290b0889f00149e24431800a4aca212c00524a5108e0028882880f00143e041ff800a07fa1ffc0050f050fbe00287be8763001439e43a9800a22421d3c00511010e3638c87130a490a36a7d82fe84eb088c0f48c3904161b2c8bc422d8ec608b212ec065248506a6300859d139d065e4ee8d46823b293c90889b481671d7c503821f25321a4c184815d0ebe087c3d987fd117a1c940c792510d7a2874093827f0cb60b7c1ad83591466024e28580c8810f15fc323856480b7077423c4007968e28cc0408a74800b021c00283e1016615fc2ce9350800b0014661800501660ec4002808707e2016c6b980072126353421680b31226206c426947107fd021e00280070166047404394151a99021e0598493000a04746b780931986001c6b5808707521ddc64a411d832e047404980b30352097469b8d8902661284650425d83520f6c0cb811d012601dc13a8087879600dc290851d0a3e0974469872f1036209440e90ad109a1e3c84e847d08f6002c00485410a7a021c2039163061634ba13ad4e904c109766bd825d071906a60cb811d012602cc6678ccb0752128463f4197812601dc4888260823b02cc0cb811d0926355208ec1971ab2024c65f856f1a4e034405981970ac1034615f8189156d024e0688005000e02cc28e8093185634ac1f98069051a029499c8d2f074e322c22284931a7634cc8d7947081270344049856d023a307413a87d11046244c0028c37000e107c2188421035230ea13ac0b315ca09d208ec09301a20014059811d07de)) (q (ReplayFast.packedGroup 6 0x3bc26790c90a9a237c22e85310a66383497b805b0e4e423c3a2914a801f0f5423a400d87aa00342c283990022005c007860d23de436c25c82e92109003e007800d093e0284837849d00a6030408582c721cd042e0c581d302120b1409887ab0f9e0b1495640c1893a127c006800f00a607bc2f1871919d63a62029c1ef00a6398c064405380a60ccc725405383a60322007c0530922127400680a10d62127c0078eb91cd636bc75a8e5528fe1f3c44e82cb1d2a1c2c33486b71d19014e24f800d00a603240e881d5001e1822029c49f03de0034007c3d50ea6117c8be89cd0c1612e438d87d4801b127c2488003093a0034835800f110a390a007cf991d6e3cd416588b30fa21eb467b901a801b124400183d5093a127c06083550dde41bc398800d1da6378c7d08f450c6e08c402b820d02120de404d8391177100361ea849f0006127406086ef09221ac41aa873120de1954085868123021d4c22588df0396026c2718401107a219c006876f0a2100360e181d100a63b7402b85930c6e0de404d84e3001a2a6420085d51dee21047748057045e1e043e9800f275224bc08082e314023c52085c49f0006127421488df0395030624f8491000612744428731093a0f540018491093e1ac42538885021641bc26384c10256237c0e5809b0852138c1de818b00a604240e8908f124a2edc54a8791010203021dec4e30852026c31b847b10a220ec200844b08d9072e39290648257372c72482cb021218dc4c881ca821741bc8c48e6f1f3a3b4c6f18fa103a2042431b847f10ae213c42887af0f32427441d8865039604ac0c2810b041b237c7c9410b813610a427180e70182100428a85110a76020433095070b69014e75f8ceb0315000e44283d5093a124424f8003009a43142a490c900a60834085818b11be1d4c7ca844b084e138c56f883d10ce0a1c6b48f7c8217237c1ea8003218a1524864804d050e12440018053041a0f548628567093e0e6c3a9844b0216377476689c91eed0a1e13283bd01a603540768db0841b0f548628567009a12747cd870711be1d4c7c7844b084e1ad47a59313215a224c85b405387aa000c8628549050e014a085c4270215014e24e85ed0e4e0f54248849f0d62000c86287530896237c2b3820d0bda1c9c17089bd11be43142b380530c6e1c1c3368ba3116e109c24c87d3261a371470e803f0b19014e46f90c50ace062c084805320620b146664053807e0424117804d0b96138c56f883d10a611f4253920500a6346c051837d0d6a3f0a106c20d0316418481a837d807e0b149aa420d8e0e0df41068e391b8e00fc97e420d86fa1c1c01a820d25fa417a106c37d261a1f3c40a820c86fb0b2c1638f10841b00d438382450f9e227433686690a820834788902d084e1dcc2d98bba841b00d438392fd1e56074c1a54003841a1c141ea849f20de1ac424e88df0ea6112c2018481031604240e8873303a217b48318f951c7e460465180030fa20df40408b3889030e6c2b886370e0e042c24094011e5a371465187cf0bf622742ef8518890337747668f9100523daa201c5ed073626c42018e69021639c2201c4811d6636d475e840315bd12062f689b10736042c38c865282171c1c31b85cb09c62b7c41e90ad113a214c43388930a32120423d850f0a2a17dc348810b043612c2201d0dd1945083624e8491093e1ac427287050e46100c46f8f8f1c724184795820d1945100e1ea849d0922127c38286b109ca1c8c04d85cb08763e6c17687070ea6112c201883d10ce145c3b7c52b08e91d4e1ea8a0308d91c8e7358eb91caa36cc746470589221c14213843311be3ab2382c49d093e109c21986530e0a1c6446f8e688e0b237c759465391be394a06bc65302fa035a377d2e30a924bb2362ce570e323af2272cf9709ca3ad4799841320d11ac61ea85810b3a482c2e28011098a4af2340d06d0e323ce232ace431b961c64724459795c614ba2c3c2cf1b011546102916c87f70b041fd45478a0e42e2246cbdf05f910f67bd871920650fa63858608870b1bbc2ff400183120004668437d8f2e1eb40e884330edd07161b090cd0dea48bc8de41bf838a0df47308443037d0df61f4837d08860eaa1bec491048207147468719093a02aa0e2c4910482071420f8c6b0b0e02ac047843302e2406a0e2c49d038909ce2ba837c838b09cc12c825f015610f421a8241038a090408483851ede3d047b5823124dd10f613980ab0ae2090401c80b907d2096412f8c6b0a9615340e28ce7087a25547b78f411eca1c1c06482310b2601f42a382a3056a3dac85a88df07fa359420d91a708aa27749668654887b04241c2c2cb03a233ea0e2c0b9130207147b64273811e090480d849d015605c638c8f7081af1ac423f40ab8156385c04780d717821c9c4de82e11641035e0558e1704823dcc01f808f204621540248aa90fa21e5c06b901902f63a4c5e581d125ae539c7e040d7811e408c42a8f7307d209cc22185b9097d02ae7b983e5048200cc05589bd05c23ff40e980d72032237c8088c2d212614b4810872717820f245cd40d7937a035c296902317824bf206bc2411ffa074c61640ab87ca090401980ab2042424c74981d101ae406421492e90f2242b44268491203a042454640d78922407408480d7086a424c74981d10066447c811936110aa) (q (ReplayFast.packedGroup 6 0x37640188e6484bb1d8c0e485248327064c12e448189a611d223fc25f24ed11f63b181c9126d11ee69a8e6500723b22238c6c70d9a2f8215dc3f308dd079e10687c68263007c2e040b38eb6087c29581e70a16064406480b3143604c451785ad0b66141c15d8a308167079c3ad819102fa02cc50f8a310eb6079c0c8876b0a16032475888730ffa23d42628a21278e28a20f3c75b054605f418281e71fda4a3c43a879f17f6037c57c41e78a1603243ad830b03ce087c2958a31143604c428385ad0577289442584c5092613f45148a2b09d6423c2048a2683cf1d6c040928f19e6142c437887501720324404879f17f607e40fd80df13fe049c15482bb03ce4a4c57d419183224a3a236c0cd00a110f65188b71165a29cc58f9213215d0bc659482f116e1100e33e822c88031b74450870e87d7069c91c43e9a9ca466a1eacb6514e628c45a2811916b907668bd80a903b2156447343bd8c124fb415f82a91ea90eb62f08b1e872311cc23a840d08c50dee24590d486670b0435b921a865f1adc1bd42c997de3f2a0d4c603003e1c5c38e84370cee2564231820506dd021e16481a9121a45243b3801f0b8616fc4e0805d1ce6021a164c1a922da08144868767003e170c2df805d059217647a142c9a2e6177404341a9a2da08148a48767003e06a400c8d3e835315f400f916f264a06a40864237846e0b1e2d18624846f0b1c11b85490a9a180c237847109b2452438a84c8846f08dc164914908e50b2611b82c7260a1d9c38a836915ba082c237802f021908de163950b046e1d9c16483510e2a05041b48643136e200c269832f0c0215945e18cdc865f0ba426186aa85931d9c8a4890d09a6017432383af08e10b1e12d8255058e18043fb42c78c4a08dc4bd884b058e1c544a1890d0c06017423742c7846e1d9c2928bc50fed0a1e0f79183019109c60b68d18849309241388ff9057e3de2138c2bb058a3dba124c2410c120ae4768423b817e0322119c5bd154101c63b3835100e1089e2208016841b1a3436b865d0eae0e9c68041e3886a005a0edc1db1ece3db47a98c610711076e12291d30f923f4448e900283a733146ea41cb83b60784109417180864402020c041007e366a0a9c21f0ebe14bc439885b24561ecc34891b707924442060c0c10da21b3c24f83e7212616042d68153187223d4112825f04b609d44c2909b099e042c17c82b502563fb418280811645054e06086cf093e16b40a99149137a042a0a9c0c1002e21e421a83610c66119c553410b95ee2c6c50e87e716390306367849f05ba0b8436886c9002e10d484983950922042c06088ef037a0cba060c5ff099e096c36782dd0476300419884f3018104c650d8a2d221228ba095ca71140e29743f38a6e8217133c2488017086a1d2427880c1a8a62a9a05acc3922e102762ff878a802f005c26783e708e9005e1f384750b02424c1f391190732004c237809d09a2005c2e2859b29ca530c00a85ad22920d343b6835b0e9e1b54260849d226a25840ab80c9016a03045a78a2f14e22cdc05f8109834e1482060c3670c3203045198a3114521d6434884788183030406bcb4714ea210c5bc40c18c320d9c3ac920f195e11e205acaff0a1a2c3200bc3e70b0217142cf859b263a530c1cc8017002a446424e847509a245243b6800f1bea248c7eb82b4813f0d9c30c8478813b17142a9853708aa106c10589d280fb0f9c2c08399002e14a202dc2cb0d0a02aa02ad2b91165014e1249264809b368c6d78db50e323682019ce8d1d261c64730400d87ca0eac006400f8a4a0c9c3ca400d893e035400694fb009a000c3df89b901a6089c111877725bd00368628003093a127c06a950b001a15341f5804d03c6014c107835904e207ac6c79283107d003606a800f2a160032007c49f038643142b384910a5a12741f580031b2e19548ab800f0c9241541e49066801f41b41e4905c801b127c0e190c50ace1244296849d07d600340078dcb1c9219246f1400f87d6127424f852d0922003400786811f39003e1f5849f0a5a1244007800d06f2127ca7d81c3218a152c2b3852d093a000c02d82a306a6301405a8ed319a63e847c58f4f021200cc03e863721a6164402c82330e061bf465687a502a6350c25480550f8e027c2e8809c816b00d498687c90f9e1f2c413889d213a4bd40c58ca51e4e18dc9b9866b0b2201641d6935f0e061bf435786170a35016e24f90c50ace14b424e805b1f42062c068902280b7127c248852d093a016c769802902e1016e0e190c50ace14b4324805b0d0a02d202dcb95173614044cd908f1731003e8628567092214b424f849d07d6013400180d50386014c095905520ce390c1e4800e80a7078c4dc400f825600367cc8f3520ce390c5d3901a80070f5424e80030922127c358800d009a14b486285490ace4324007805b050e2214029818b2072074c060405380a6042c09880d703a63b4a098c1d31b95035e02982c70c6e00d412193730f920fa4426810901ae4682095c0c100a6042e08582c705923b4a085c10b1da6372c1f4891e82174bd44e48de281833e840c5903902122ac202dc3d5001a43142a484c104ca0efa029c43d0c11003e1ea800d0a5a1244001800f09820d547da86b120ce1bbc7218f99093a41ac24f8f3511661f2484893a905c6280c8628549077e) (ReplayFast.packedGroup 6 0x3161e383cb1fc900661f88019080e0faca1c93750cea03121f5c5c705cd00661f585c707d6101c00c83e8880f34fc38e801985ce00621f5c5c315c2021c5e443d98d66163c8fa426584ca27a21d1c35b22910d9634d8658868303f43cf8406867f185c3b092408017002c93440e5a91206740724307a99e4e449568f1c85ff178c533415d8eb2288c5328b4516462bf4598821906ca0574349861901be06c60d386dd0a3906469b79243214223aa016c3d925bd006e7d0825f032206c41f981670036012400f9489005906c60b38191092241ac75f849f0316074497a8685204506460d8904f00360fcca4481908363006c1f984ab07e6006c0228c1b033a007c016c0a50316408c01686850bf5006e12f906d0362006c0c5806920ba408c48b87d1104615ec5df904e83633afc00d818b0362413c0e890230d0a124483592f504be059a0d8c01b0323062c75f842f11ee408a00dc49f209e006c75f842f1515006e03180650036192a0b3c5752839054e1518af4829b0b9c85241099a2a517c1304097829a070c08c819116c6025c538815f02ce28bc288815316ea0c2c1848b1d165607f459b81091611054e0a68119169e133c0a9416782ce053408c8b4f012e29c40c88b63145e13345a1808112421ed43cf908682cf053408c8b4f02a714245b7414d81921ac4064814d16ea514c58e84cf03622dba0a6c0c9029a2dbca858b770eae04645a7809714e206445b181530a022da451784cd036e08745a1866501022c7433090be82a705345b7876d012e29c418586a4829b1ac408c8507169d04660a982ff16ee04645b78167012e29c400f830b06122c7459580930cca51441ac814d03662ec217fc167012e29c400f815306160c2458e8b2b06b6269ca168bc522da1b9c301820312c1054e0b3809714e204645b7819116c60bfc0a98b4285ff1d7c10f815f253635845ea81270cb611dc33d416796ea0c1c5bb8167166e0bf61a8886c82cf0c1c5bb8b7502ce0d0458e416796ea0bfc064811916de0bf43d981670a750bf65ba82ff01920cfc1d1872b060e2ddc08c8b6f003e203427f83eb12da2da4595827f0cfa11f417e825b0d3d0e8e5ba82ff0192025c538811916de0e8c58e84d31686059c3d988731d61059e04b8a71025206445b1821f02be059c0c643a396ea0c1c5bb834186b6065ea198087032d0c1e5ba82ff019204642858b6e85ff514c58e811916de542c5bb81b1812e29c4059853a823304642358b428233025c538819116c6119c517811916b5059e0408a2e812f134404b84d716e9025e0d88b1d192e2ddc11483410d9a28bc5b78221255e21bc43a88090f3e0c1c1b78741012e2cac0b694ed03fa0bfc03b8b3704fe19ac07e409783622c745178b6f192e2ddc0c88b63060e1b341a08609255e21d43cf887310b621bc110898b130e0d940b391c109aa2d0c1d18b0901be54241ff80fd0062025a183cb1d06b2024a0d8cb6f03222d8c26b8b7524261b345178221251e21cc43a87fd117a1e7c0d88b2b29da01dc35a41b1860e09040d8923086830d0458e8c9716ee2dbc2858a2f16de0cf4a558b7506822c7436680c927e245d405c80770f810d0619e82290d9a45b45bb8345068203240f58b368d9b08a40a58b1d028a03245b7819109ae135424a849f033a12845a184ff16d2142c2848b77169e1ba49e1876722da102449b86f30efa35f20c8c191098e29c20c8c4c3145e13045b781912426087c5a18081251e21d43cf86b581fa037c58441918982134c5b78b430322542c5bb80b328a62c72358d50b16ed1a96a288b1c832313045b780c90322142c5bb453b89a62d0a0c8c53b03222c7406484ff09ca2da229dc4c116dd064629d84c1032114ee18584c516e906465178b6f098a484c0c884c31685144611d8b4e856b144458942a9856a0aa4160853a8d1b1a3435b8e4503123ce2346c18b03123922340d26d16a119b63558be08cd707e49494655919a487c13d46538d9e1a5c6d6859b0b320e322ffc9510bfd193e1bf8a0d0d8519261688bce884722f42114275828a09d2213c42728c1191e3a2913e8c1b115c22445fb82024dbc0be92c68bef016454945e3969e289459c8aff10862d422efc35b0c150fae19f83ea84e710ac139457b888600320b5c16b1c7508c62b58c5c842308c410845638ac615ea23dc6a508f508e616d8c66819f167411c404380861ce204bc097019d148e32785228ba318043e145c1a31e13ca2dfc3fb1a4116d6301915e8b470b9c4d7458d854628fa2bdc54d19b90e161c28b810bfd15c61b09297154d0e761ce89bc8a9325cc17a800e86bb0dac1ae945111ea1e5414f854d266914ee15582c31d8514b60f4836085ef0bdc10942a98316043c15482b48a33296455242498b660922253cdb90191009601283fb094e39c228ac23b1461144611d8a1c89d728c41838a1e89cb1ba44d34399909644d2047c58507ca11d426884cf0732005424e849f0006005c04784e505ba0b84174925b0c1513968a48b390c160ba492d928314722c7c5d08a8110862df226cc2c305823b4a0efc0450ae62ecc0ef81d88993037c013c7e7289e16b4437912b004e0982258c6190f361e8489588a904fa18c41238858895313cc27882092489129e1558e5e893315ec5ce448b946629d45a38b77165e2de201bc0370d42)))) (q (q (ReplayFast.packedGroup 6 0x29dc087435382a20b8416e83530c9105be114816e86470c8c2db441583be0982111c1450a6905e668b8179028a088ca1740b5828a02d21dec2bf03a21f8c4594389a71a08f4a67803b1d3d0aee8218e27174e3c6a157c44515a90a9649d918a837706244fb4109893e0aa408483bd0e3a19ba087c3bd02130a9412082c5055e3d4a05ec109017a0fc47af4109817a3d7c6a280bd1ebe01d408480bd1ebe10dc88f4109821e1be400f80bd1ebe3d6c1138f570aee10840848601088a397c01e94a3104a20843cc889d05761ab41f886f31eaa125c0dd8f46857715f433386690c6a41cc1768564821302f41f68f5e817b169405e84411ead02f62d284450ada169405e86030c021be47a98e5f02121c6c38e8715021e1adca518821103a227484e86670c6a0aec173c01f0ac90aee2d685a10c860aec4838f3e8213397c2d280bd0c0618047a98f5503aa042429c80c882130b9c2d6810f05b241cc6a5932c817b0e2405e810f0ad616942208437088a02c47ab8f5b1cbe3d1c54385d5103642b40738108871334a405e810f0ad63d4c35b85a5082a16b476182dd055246444ee8441086e11147ab8f5b1cbe217c4ad81d10e163d747038f55020244ec262848e821312547ae40bd8b06169420a8f53088210dc2228f571eb6397c2b6803d017a0f0c1c48a9f103620947a390ad0f1e22347ae849b1d860f6c7ac88d907e6374a05ec0bd08e6112c2d284411eae111472f803d0ada10dc7ad8583082a2a7c7a38a55262502f62d284411eae111472f803d0ada10dc7ad8583082a16b465b8f530bda14ac8a98467153e3d1ca1c85c50712206c4128821215a1e3c433931325d622342738f5d09363b0c0e8851702123d6446c844d1ba602f412c8f3e817b02f428887590d66146a2e2c5ad07960aec68a8dd28b4b182c20a85e9161e397c0478f570b5a3d4c37c950b0b4a03241e582bb0bbe374c034810f267217122f4c2ef1cbe182c20a8f532a1603242ef810f0d6e134c5a845df8e3a07547aa45c58d6e217c7614415883e2c3c72f842f082a3d5a0e4c1c92869016e02d824082cf1b6428d415b8af2059a026c49d009905660ac815b0ef507fe0d381fe8b7b54749d14011802204522ccc57d0b7a1b242f4453b8cee34a2257d11718a902de4a280b6882b127400644059cde10bc7c143fd88ae48620f2c1e522910f16040853a874b16042e2435f8b2a11e2176c59b0b320504a1c42bb9ebe0f147ac41cd907e16cc34040e5883e3b046a785dd18420aec1e180e5039a10bc4f542bb85762b3c15d8ec11a9e0f6c2ee841f18420394305823708962b4421782ec8577353c760841f08de112c22b911f01ca07342178e611d123a3c6d2861d2719039620f82bb1a9e3b0420f845704be03941af842f0ed10d7e760841f1a9e03941f9863f05db2e9473040e58bba0fcc743847507fa106c3059275133a338406485df03a2039412041cd9a9e3b0420f8e8708de115c1bf863e815711149458de906be1012050c9011ee101f615f82a71ded018625788a8809b1104006c07d0142127c00683e50922518c04785851786013421480611c7101f600b807d0142127c0478003001a161424883e528c6004c34b906f05da02ac7cf81cd1ce10bb67258ed1039b10a45e1869e8157062416180ab1cd63e5c7c382ed079217da055c2c3031200a45e884e109c653347c8407d892202ac24f808f001a01f41ee86a48157127c0478003001a124405540d18ade0e940e640ab8ade02ac06886850c8a1adc3e887cf0f961eb444e909d082a08c47918cf71d4903462b78035048222cc16587190d621f243e887cb20160fd4413878d213a0f242fc910e815702ac0c5856f0d0a03440c4905707921fd2358c24100661c6421490128d4b1a9421486c51d691a968318f2d0e32417a34fcf951f1e00a47664697883e0034730843308523dc41ee8f6a8cf70b8416e834d25c9080e8a4807504060b844de85ad021519d60438d448cd7010c12243858816118a101c76b06de080c8a4807505ce16b41f8887904b611d44a388f901ee486422c83851a26042a32cc1ef1279194e374922e8b3f0b4c3a5415d89fe2e32053c89f212901d61f880750d2e167c00f86cf2986029c2bf865b0eda00bc23383e909a24524a2884c104720d346fa83d50232032424589ad02ba194c30b92210d7e0c24593465396aa23c4580438d81c20a6a067c20f129a46d426f407580ea124c06786cf0942007c2bf931d298611cc2318205041e46d4a2086de80eb029c239840d0872116c34b86cf0942127400f825f00a201d435d822928810a6e30b9129236101060208ec8814f0fc414d865306b20fc414d84750d2e16642cd838d09a2097c053849d01aa196482d80070a1a032232cc3f10d9e11d426882fe85370fc414d464b8c321d7431840198032196421a864b1c1d006600c80171baa2a2c70540198032385420f8017085a382a32cce0b083e2a2c6ea464b802e424c2208da51c2a10ec6ea45e3a21609120ebc0f303ad171e10c91e68abf037c4c6453b84423ac455989fe80a7020402940ef81de2d4c0894529933a51aa28ec60b0a720352288c5931a3d11f603490da87db30842af8528868b0d141f64477911e250450b43d78b020f5c9bb4407828a088c0b589a3011a25d21f5c959021903160628dff1c05) (ReplayFast.packedGroup 6 0x21e40d7410982320044237802f0022046409b82a920e611bc21b89cb021217b4260887909a212540c88d45287217041dc8d7d168621840a083fb1522282c05e826101c20aac12394271f2a3e6c2718b8682830aa48398191024e00940e98a23168a299459e945b01ea4cda09bc4a1021e1c7443c8162823311cc008cacf046e50e426680d9023a134c30984c3088a10dc1b4862506d604dc24a85c1154e2b3c08e84cd09a6184c06c8437098608dc2228369287218941b58137092a170426a80110162091c2f685e90396036c08c81410df62dc43b085d7284e088451b414198062fdc5fe4119899a036425e8119099a13542f69427028228b451a90971411050658382210bda1ffa09bd2910a4618cc866852c823b0474269853b075e2f2208ec4cd01b1004612b80110ee1044e3ed8260811b4c14130406380424dd41304021804202349b7811d04be013406c8063022611fc09b84bf03220da41b5884b14f2071486681e8826f097c010811313ba11fc06c84c50ed611f41b782050219044e010811d0859018e0108683004202349b7811d04be018c9218d290731018e010847f01b2018c034810c8043023469c80d909be044c0a0802105c2067409b402182820234089825909be345c9b7811d0b06128433c8a9f05ae0a84a1c85a3023a096404684df022605042c18a9f26de345c25082d700422a9a0a0c11d033e2f240a0419f811a137c06c9489033b12540ce4141811a044c12c84df1a2e01dc4de8d868227050404684bf04b2137c08e804d01b2067c26f8d17096e475c24a8aa702260d4c1b486470552248a0cfc4a5291206760318069075a444a0a0c11d09262b84033835929362a9a046c11d04b202342c194391a52135c263814104720dac8c3866c8283047404685830c0e124ca4d8223154d048e2048644811b06740a082dd011a0bbc09189450d6102360a0819d05c20d3416e811d1a52067c046808904b203643c394e10d460eb63a6810c85df067402684a4828304746949439033a096402680d9028226f4154836b216a26fc252819f011a048c85481f10d62190c1938d17245e189429142e79186513a0a0c14109ae2c7a0a0c0770bc1047612c825f00ee036430186010ece04740ce819f0c2a243464b88e30e3a426c33b82a90759047606c847304b21d9c300860304be013434c811d0e2243640d4411d8d3219dc26f811d0b561214173411d894a444ca4440d988ea0fcc305933f01b204742be83e2823b182c08e871d0aa2047406c92751575047623a84d30c16542c2fb8475001a0bbc1e186b50c1611d42f2835b0bee0bbc06c814104c20da44438671004a2c7c00683c3023919c63a082f5213517de2f680c90a26025c10d8695143602fc57f414195ae33240a085e481b3182c23a87d70bb21d34664933f0bee1794a85942105de0ba41e182612392221c1b4835b08b211846c780d92786125415482b50ce21ad607289768ce3047458f45158a2a2d42276d0ff021912ae338871109da06a2238cbc9085b160c2384423a9ce10b21bdcd7906f50fbe3ab86910846386a1c2cd49048105c6173856b0709010e1b380df07dd01060b8804300810eee38984aa803f007c1dd40ef803e03ba0a4c01f0291072600f81c8819f007c06746b1803e34c21f5c01f07d517fe00f85fe84bb007c12e4403803e100a246c01f091913b600f84ec8d5b007c58b422d803e08b2352c01f2055174600f85d08d3f007c5574699803e20ba09bc01f026d0f8e00f83e28d2f007c4234677803e352a2dac01f0b6919ce00f8d2c8cdf007c4af4125803e049209ec01f027919a600f89ba8ccf007c6fa4645803e25e2321c01f133d18fe00f9098827f007c09f461d803e409230ac01f20a517de00f8a8e8bd3007c56645e7803e2b022f1c01f13d9177e00f89a08b8b007c3ec45b7803e19ca2d2c01f0c29168600f86ec8aef007ca4c456f803e25722b5c01f12b114a600f86988a3b007c35d451b8bc61bc2265ccbd16e10f061a7907911e90ece7b382cb20110d8e8c5945f07660f020ffc36303fd02862198a5a80fb27f403e80a0877718843118d5685830fd48fe42878776132c23940ff8a3603fc70c849f050d03fe6eb851b0582076429487d1104603fc6d3451b81ee2c3c7108dd70a3638221eec4450a390b066eb82c107ba3862160cdd700ea388c2b58da71c120b049c887d11046528a2b5cb0f1c4201d47118dd71c120b04886456585ca017c8f8453983d64b3a29ac373222a2cea294c56f194632cc6d3451b8c120afc886857b1c310f76849822703c6369c1ee8e20818b03147ef8fdd079237f2288c8dd2105139e7b791d32009050e1ac8142895f01d4130444789a627820f3c5ef03cd0e065458f6e814b029492740099cc6107c2208f750c123d940c4800900ea3df44de84ae80133d940c4807703b227142b6838100122172216c6330bce314491643dd887638720eccff903b20f74273842d204d0f761ee903683b3139c81381d9088e18221eecb0f07b9139e2bd83dd83b218245f58c2c83b33de428881d907ba139c8134511961e40dc288849f204d14468cc8f78888f23dc7bc43dd87ba3a5c223852887bb144421483dd205d1446220808e89cf2a2c8cc842f206e2c3c74b41d99d2e3de481b849f1a1a409a025c04b03b11136218886e8843)) (q (ReplayFast.packedGroup 6 0x3be8a9800881b30f242fc40b795a60aa2045c2a31a2501561658054810f3a2c0e9406d841e01b2033c18913b5006e00d91de80c7051435240218aea467439d91ac802725141c840098012130c00484c50026032402e8097001217b426380630d2a2bf42f680970042004c064805d0b2e21d4452862d0b66132a031c097168229bc5b88a2d10862c1a02ec21b043228b2009c01301b20d64485402180260d6c8b6820501b2021c3568c970ece180c0048021029a4c9402e810d076a11ca010c6870027002406c801101161d9c03181a900120364008808b0ece018c30180670ad605cc3a484c30c0218fc44380210025019e06c80090022022c3b38063098616d42a8810c80c70ed422e85d08043345c87093f50b52367c4f240138532431a004c0d90026022c00480210026019c553402186b24ffa004c01301b2160c34184a1093a2a7c004802109be501c54e8de9008603bc239400987e61284009819b28721354341806301b212bc123800904a6119435584450faa0dac9f8893d0026019c2f68357039e05dc05b84772a0d002600980670012240c1ac8aa6816f004c03385ed14a60d5c39684bd19be2e2c0ae8ac28013127425080d9001211b46f4805080e314f4a844009802650e42c19335095e095c4f2836d05e60bd416881fd05c61274250804109aa0f0c03a82a301b2107c4a484650f124fc400484a7127a0e1c4128807061a11dc2f680970ffe43a2004c41f01fe07647008609174e0022031c0131a51010e0a38050802703640898465026e1c5408980d90026010c26f846104b9010e089801300420522009c0b701b204dc38e88872a160da430186110c02019c0318013002a07041098157088211142a184df0cee16b42f68097019204ac316888f16ae22ac6e480431459018e08980b70c4605041df80d9026e1c74a858611027a00842f6844100e21bcc031824702162d0c5a087610bae07d4110821b284e284a085cd7d06fe391c58f86b7021501c606c8445086e044c05b81370e3a221c1b480710c0604f430086770b5a096c334913f027e19ca0a0c0d9022602dc09b871d110e542c1b486030e9a04f40108067003a200c60c829904c219cc2d6813f892a0aa408540b7804204dc38a871b01b2180c04e80b6827b0d6c09bc113026e03642a886030c0212ac33b91c5264a16742dd810c826f04dc48684de826f0364232811382261354239411381b218043018011022604dc09e805d08e504f63438010826f19fc119867682270d6c008408b826e02d2033c0670116044c26a84d300b9044e033808b01b2044ca1c8d290b0615dc24985de8227044c09bc4650021044e34386e91a8e184a045c06701b21194008835b00ce0364232801106b2019c1f8806701b210dc3198acf06d250e426a808b0ee2068c09b408b80ce0364232801109aa134c21b836b088a110404583f3006e2b3c2c1856701620a8c1e184e1083e0b8c129813d027e044c8e983871036209485687af1cba05049758ecd19ee37720a0cf4d065e3d42089c0d9083e044c12287c90f9e42b440282bb061e4bac164413f848233ac5c9413d892a06f409f408ba87211943128d29002210dca1b866f0bbe2f8491781b909a6022c355826104a6279409f849305b9044e7c08dd91f0a3b247b386b703121462033c0d900ce15f408982ed0b421bcc61186010bfe12242cc41138cea019e01080d900ce32d408984e51a5250e409e84df280e1a7c2d2814b29da465209ec76b06de08042d2884b13ba1a7c8ca849509e9044e06c80b5121a072426f406780420364033871d0c02180c1ad86770022137c204848906f6052408983ea826f17b404b80c91f9e223c30c85d716e62cd45b08a2d16521d6436e855e80cf036403385dd0bb613dc10585d9004202de13083550219019e05a943906d2008406c806704c211cc05b84df0296472a021c043160d047e0088ddf016904762938587001e31d417b40ef845245e40d091a50a3902d623880b5099e351405a860b2872004405bc02124ee212c262826106aa13b205ac0b50022182c2338b4310c250e42f68afd00c61864123862f284e337c45481f5147a21dc2cb40b58022182c23380b5004211046a280b71afa2a8a05bc0110c16119ca1c80b706aa018a05bc0b7092a00443058467016a10dca1c8063260a24ec08b84a9154d003e1b5800e816f182c6a280b70022119c0108441086e47dc08940b7816a00443058467004211046a28e4706fe1a9c1618aa2816b004430584670042110421b928b1a8a34a405a84df01de02dc086874d0e8608945768261213e2fc46c793f50ea2072c1548336816f004425983b7094a04f40d980b1016d046638e81408023047400881190e3a04da08cc11d02320dac008811f022e11cc56782c70a91047e08c80d9086e11cc00892910986239208cc4cd023a046449386f28233004408e89cb023211bc0178361064e047a08cc35d022e046208fc01108de10dc08e802f1a5242d427b877f0a6611042988163033a047c130419d85ea2b720b1c46f005e14c45f093bd0a49047e60484a4823b4524008811d028234a423980b10c260fc44ee884b023d04768a480d908e6180c30083f1159e047433b861282832ebc2c1933510224fe209bc87927f10466299950b1a522932084c3812009004608c80110212) (q (ReplayFast.packedGroup 6 0x29d421f84fb14d907a628480c8833b07a426681e9033a13440f4c1e903ea542c19b41f5841e07a450e8097163610fc4959045164202e428380711626036c0fa420f94be07a44a98957143a025c58d950b1642141c10741e996360324551850909fe2c64004876703d22c7c49b865b143a025c58d82112896025c2d984d5162108464a98957143a025c58d8a5f041f056457b420787e6096468b84de83eb18746d841e98cfa24da0f2c41f08e9077e10c81b0833b133c491419b90961ea20b9cb810e41026e0b986c2805f092c7ff4003899a000a006c43321f5000e0178003001a1c748a4400d800601d433e84d122920b6c17f84d10006542c34384a10982127406a867d1d3a1144006819d0023035447485b3012d003606a8b1f0a2a066c5a24003aa161d94268802f001a14cc26784cd126e11bc38f86e50dd61b9c5fc872705fe0d6c491800308b6106c6c785cf0551000e4918097019211bc06a8e9d002e000c0ef84630136140c12380db0c0a2dac3f48b04801b0e8c00884d1005e542c1f684c1099e11a41748887001a248c0efc2611a3a302414f82a8801b00341f680d504b20d540ef8d7d0339077e06a82b515aa2c420ebc2a905460e749a941d38822348a0e7cef10aca3c6202ac27d119a414201fc707007e01542a089a8839716740f680e9257d036631b80d8839307940f541c58f7a069c0eb81fe837f11242048472837b183423a41b980ea0aa20d9c2c10f6106a63a0856e82cb08bc2c885691946081c2f887c882a7037c10e84ac826f08ec5194101812e2d3457f8a2512d6056453340dd81be037413440e78d0a13647d040c7894207ba057d0071ee2303c90840a1815e03c204dc0a114b610a480b4091887218ca02fc2bf24c5011e8028f6f203e04bc747403d807a320201dc03b04be006201dc1af1ece006480294c901ce401c023803b2002017c743809b037e15740ef80911f7a1e140a9409ba992090455487c9215a026c11280c721f2107c29c81eb06fa3ef47f9931306d60d6422587e4818f032c3c1409b8f9a22543e490ad0192493c04a81a880bf00ec00c81af01ce41ec80390010b96011c7b394c9200a0964659827329761f847d587c90432164c84890ad27464544868805f239a059201dc047035e006407390071ece53248028aef1d0e00ec04d8fbd0b9a04dc063825919663eac3e487cd0b26429c1a1805f22ba3fcc7ff831506d60da484083df08ae30f486040c795de039202fc375007609646598fab0f92017c10890a7212252d4127863522ba040417193b0813706bc00c8aef1d0e011c9e68ff303aa06f2023c1af0032011c5778e871fa2039c803900501361f243e887cd112a06fc3cb8aef1d0e031c12094e703663ef2063caef1d0e539c7de85cd018e0de45d540c7a006126c46b90088137039c0e29006808f06bc7e880191ece5324800809b1d0e06e47de80c720ea00fc120823f05460ab40238ff2818f028c0d7801901ce401c7b394c90f921f3485680c7112a03240d4d363084d031e0d790050032039c80380970c4e18a40df85cb06ee3d9ca64822f1a4a429c3e391590c76190431e82831fe60e9c3cd835901f2287204dc1af0032039c80390010b960ddc7e88f67299240141178d25007641ec04d81c50f921f443e690ad0f2e22549d181a9018e4ed487e85fd01c21b6c10c80fd0c52189c8a8879b074e164431e87c6838b49947b341bf8b2609647d541539fe6401c3868f6720023c941bb837d216e2594881824111360c5431a85450fa6054ca6741bd835e006407390070e1a3d9ca648cb30f9e20541a58349058a2dec1568315048215147e840e79ece401458780b11f7a3a1c04c81bd0192039c1518c0903a20902073ce87013206f4064803b11321f443cb80e70c160ad4072849706b63fca073c7c9215a10dc80081d10baa039c1208495200506f60e1950b01de02d430582a3083e26220dcc1df0a7215ca0d7c019093e06fa047c2cb0481006600c8e0b035e38542208b0f011e36940dc84291c1d06e62c2911c835f375400c8e0b035e15ec6d241b3886600e20d7c1af0032127470541af9c2e17b400c8e0b093e373c17c8433004106a621591e28073074401c92d6834b13340044019834a385400c81a90546182c20f8c871ba906a600c81a5023e385200cc0191c2e069470a80090a560e0c37c950b0352369407294a31042227443385170a1e45940ea84e1048203fc6ea88e11bf60b3c008877f1c22138c70785dd09a2173c233841a835306941948e14803300640d283dd1c2900660d28e150b060064709856d1b4a2a1c41287991042219c0d484a1048106a61c180e51b4a069470a80090a5645940e886f9153e24a46f641a5870637548cc8e0a833f321464f892901be09f410c94d0833b0bfc30280e4833750ac5068a9a832b4e8c71341778c4217aa0b9c2a70189058e2588bfa806300c403c877482b3186406f83670442489417386950fce01c4437887b00f201fc8959145119a173404c81591a0e058c1814159889e0ffc9d481590fb9058e06f81a7034a19520aec5af0a69053614592250e6e1b020a3c5b30eba051c45588c528ae500a0a3c7a30f722fec0fd924a8283036c173413f8d4e33ac56a413d80e60d8a09bc0af0d7904660a2819482270b4408c410d80d2522a085c17d08ed) (ReplayFast.packedGroup 6 0x98408f849f0119047ea2f845f08ba04743ed408d833a35f4302945b01ca0232012c49f004a03dc08f83f1099e01d412f85ad033a04c46718fd7228e0684233812505fe0c2c82d80811461068604b837107aa0fd43ae830b140e0e34534413180060064072800705fe119c0988e931ee6408c68690088263067433084c107a902369f58a88804b06740128203011a0fc4a72408d840601d42c68087a28e1b7a012c49f01ee0fc41b480750012306c12f85ad033a025c095814908e611d4224808d08b2116c205811d004a021c11c816b080604c47f38635150e020410e881b1682258ca058373049905ae04b819d1982335c7eb843d028e1cf208ec36b0ca20472080c96f020105a6534833f140d05261ed81bc80a323b43458e9c808701440a5804281a7025c5bc8b7314661fec586404380a20f0c8a48473045225340d0836f0e8645241e180d308c611d400984350872010c28e40d3845205ac1e184c717590146114836f0e860f0c8a4890d02920684a2181690f8a014486485551b5a0a740694051929a0f0c2318475002610d421c80510a3905261e1914908e60f0c119814504520dbc3a19149121a0524231808d154d08ce1e180f72292002411941ab8356097202dc68500b509ce00481bc837f037c17341ad801206fa0d5d43b019900c60fc81ab035a01c401882e6842f086410b8a0684d310cc209426386b6067212bc49f023508e673f85bf1d4d08de1bf8e4705560312119c47307fa11d2104c34d033907ce4ee85eb0bc507c6341819c81a70ac406941ed893a127c12e41dd85b241cc0ce41d782a206720dec1bd08e50726a18819c837324540ce41b5857e1822073c0e71ee2023c811411f8006047a0cdc2d5229106661a68dea82f7127408d41779cde3aa48ad921a821f135423a40cd85ae043c0ce40cb819a032c6914029a09238b48258f1f0052413a08dc2dd05520672069c2df033900561ac8014816f0024001860a811b13a42394063990e401a011c76b24ee066a00ac0a900ea029419e950b044a067400780b9011a09fc25192d91ae2046c06d8015099e1dac26b84d311f2091c3f2801f10221b5404b802314de2d045838a2d166a2fec2b0879a8047025c0388a07146602cc5114015811a089405480a5001e128c6b880f7134a007400a84651d09005611280a9014a003c04684a301ee2694a858dad1ae24b6432d80b903da4fd400a876d08ce1f9200ac0db00460054243806300ee02dc5a08a230f822d1205bc097016e034c0388b0711e22d82069c097145223c450d40b796e228c45718418811b02a403a80a52a1606742bd808d1b5a02dc26884cd03ae07b404d8604816f067407b80a501520234570807d2a1636b42498075044a02dc1f984d501a60334340830b024b07a453340d3833a542c0bd908f01a6032c340913706161372069c1dd044a034c23282610ef2278a05bc1dd08ea11cc06680cb024a084c4f1861d04650236249807501ee133c36384d709a6075c23a80cd019629f421c8879024a007c046846280d701ac12b40a9833a15ec07b800f173e0aa2052c22501ee003c0ce9201084102461f980a4801f012c1a7834d14fe05dc9a3800f0ed6067407481d7012208241968325298226dc0dc82608123012c1a6834f14fe003c1a8819d02ee4d1c05481d7016e06642e1809083331dac42589dd24ee25cc19d40b780ea012c2bd834f069a29fc0bb9347001e133c0ce8351095e02dc37a832709a6111c3278198816f012c03a8369095e0d3c1a8834d033a003c53f8177268e02a4074833b10220a5c00f81f28153241405480b7279220420bbc4d7001f03dc007804b069a06741a780e901aa05dc1548327064a1194567836906d626dc17981f282ef003c048c04b069a06741548327069e0d4405b857b016a29fc06a84390122129488d8657091e12d40f88473096e0c0412a81770c1e096c2c4400f80960d3c0748a7f069a06d4192823927b615fc0e4826105e60bd41b4800f03e6118410941c980960d3c1a681b503ae29fc9ed822909aa0294a2141b580960d341a88dad069e06d411484d507d2135405291c6836b012c1a6819d069e072412081b5019107260258351069a4cac4248bcd046e0d340ce834f01920724185850516d508de0258351069a06740e4830b16f108ce03a826103af0fcc25f41b582520722025c237036a23d439f833910921d041e091250466098c05481fd18320a540ce932b00960af40eb4263846e06d447a873f067221242ad854b0aa60f048928233044a1dc413184150b3e3604849835284c707ac11b425d937a08ee170819c846f452406a8cb5154e08ce001800913b107d60fe819c839302e40f48a5d14ce07d4537800314ea07240648505012229b20faca0701be025c30c852b2a2600243cd89d9225629d413d84fd0a16098c536861b019107a604b81e90466107c0fa8481154907d611981f50006133ca694233846607a42fa8a6f000629d2119c75d140e07d40f4823314ae47ac53d4233940e07d411d841f01aa000c30584cd098229442d98ebb002e097c7508e9d20b60f1c2288ea8843719940ce4211867a45220fac1e914de07d42678a7283eb07a4537914903ea083e1ac819c83eb07a4537800314ea198419e81e914de000c53a85f50eb20d3c52e8a630802198a0f4c1e90a0e))))) (q (q (q (ReplayFast.packedGroup 6 0x1f243e79091100a048e0189029083e000c54584c107aa022417183091359022604b875d0c320d9c1868089168e288c59e8b310d22057c0ef40898c32205c9f987e8808b01dc0a6402d899e004e23a8013093a097c009802d00920b841ac800902b6022464b817d00ee06bc151823f0f9e201418682e30cf611cc0918aa6805b12748968d3926de0b8408d836902921a3c01687ba8027004c0228147044602420a3c3590121004e0228c97028e107c0d68013080e2a9a009c25905a2004a0a3c045028e046a0a6cc87007501169b78d39029a011492784bf001e51440d481aa829b05ac0a7825904be05320b5c14f05c212fc018800904be0a8c23d82430fa2208c20f80771226081c01d81698e7a3e340df8096829f1a0c12f936f05c2046c0a4c34d0045004e151825f060e1f248488009281a11cc03b86890cf2321c2b581490076004c35885fb1e3a073c76d414d88e600243db85ab02921124344867908b605c20a3c1ad098e3052032c36701be0d02016d12d00ca00b426f839309061a620a2ca8b0075050e3598430828349dc0f9411f8d0e067203cc4d5022a01e4503809714de0fdc09287670012542c06484ff14da119449b8a69233e0fd424993c2822b01e400484d5024a134c5378a7514e6142c064822509fa29b41c7923322ee06dc21191d50cca186c0ce829f14c607dc53081750196074a067c229004a510a03cc07909b607a203cc46b09b6299a018c079099a00c203cc031019e01e401884cf161501e60188079022a025c50d814715f9045618581b8806300c403c8351161a045426b8a5d00f200c41a6819d022a0514583403182822c1c08f814314ba06740a28030828705040a18127160e047c01884d30eb62bf452e83c51435050e583811f09f200c20a0cb07023e52ac018411f80f2045417e8b0c822b05045834079822a297426b811514ba047c03c84d1160d01e603c8142823f000c0048b070806050208ac115161a047c0018b06823f05042958009022a100c5864115822a047c583803128a606740a2c0b309a62bf208fc0c91ec2045604b84cf161604542fa8aff143611ac2338afd160213041e78b02822b1d6457d82110eda13342608115023e286c57e821d0dba16cc040862d114622a444f87b3106a1e8440483d117f603e40fc8145118e0c7a08fc4cd01921d6410886dd0e1e2344452814d0a1a49ec08f8b82822b286c08a8afd160616cc04090c328a20c2c0ce414d91a2229446788bd0b6618aa0a2c1fb01e606320a1c0311721050603c8b0a81c30674094830b027101e60188b0d01c201e40ce40e185460384185950b019204a409cc02504810386070810faa160322070c2a314ba038427f8b0481c31d9c0e1852b001224dc0878653004a1354249849d217a06b492791788127199c207848c80f314ac00494308063286c58580930062025c03c814503d62bec57c81f700ff050c0ce4079828a05b4a76807702821b2a018c221012e00c40ce866114ba0c2c1d08ac71606130c57e40318126297404b82210eb614ac004908310ea22940708ac7029a14442d8807900fe2bf4018927b07ca0f6c8039349201d00c6386803081c3025c841886f06b21d6c09c814f0e120384a2581fd0c4e1acc2188afa829f420c43a88a50eb649ec31685b30a0e13f433281b717162e242328b868273025c8418875114a21c4456875b006218b431786b70e6900c604b908310de2024112835906de1d040e185f5129e252c07081fd15f600c4949827f02a20a32070c0e114b904c6a29819c823f119c5c2411d804a097208cc221043e281a08aca1b0442087458380cf89a2297200bc3e7002d03062bc82450f9a22549b54017802e0304a6183d7093e160412f81e308e6274c24880ce802f01d424f825d0182046c00b94e5216a000c2bd849f0b0214c422a8ab50f15005e00180c1074a166c03a849f04ba1bcc2c0931d2986539408d857b04b6078c00b85310f160c9c37b8e35022a0e5434b411582360cc433d84f2818301d4113822d0181038619a8af8816b000c5a3409b8012000c05a402fa56200ba045c09b06fd0096070808b004a04640a2849f09a204e40d68009243211cc206845b13aa070447e8aa681c3022c2dc802481171354012c08b093e03dc26984cd0942009400491ab07e60f0c0ce808d01c2107c90c846507ea0454537830b16e1045604b8169012e0c2c4c9898f1462056458540e1833a3f5c1718009012e0494820830b20b623a45188b0b16e21ca4a2786192155023626684d3098603dc24f812701ca0234232812516a22d2494e8b4c811b002407b8097024e02345378a2d16c22d345ac815f043a486430b80e10366063a046c0f7024e484c04683f52432049432f8b48811b025c046865f02d1023604b8a29067e2d52045c49f011a009424a84a1099e13144ee800918e2022c10584f5040a27740ce876b10961b4c1b790770d3606446c08237168e2d0427e8b3e811702342678009004a12844ee8c71092a04542b8808d09421dac012884b24ee022c0ce4115892a009404684a113ba31240a784cf001231c493b84c5093e06742c4811f0322078408a876b023a1b4c56c83650d3a35f4879817108e5047e892808d811a047c660816b19ae2c54095411f811a127c00480f7037902368a481910006128411580f7004a) (ReplayFast.packedGroup 6 0x6741e1827f007e0d341b4835906b60dac96780d501d203240188619171e01a432482e329da001c84a8c0d113e4fcc4048c9b1b9901a60e5859d103230948a384b900da430201fc015002238b46e08e2f06b2035420f803e8043020c0ce835901aa107c010806920963c7401f904c80d30f0c914801100d227c2047c011003238b40488e2a80430044130401580420054033c3c31749008600a81a5002a0fc460d80110082020c1228015078600a401083db00ce306c12287cb213a1f443c687c9104e401c8048e871ffe4f7c215837502ca036488740218042020e342808f29ed008600a8011008200a460d90750f9642743e7889d0f920f0c11783db00ce401c8048e871ffe042401080d106ea04d42c8865d1259019e3e7889d0fa21e340908f1d00bf162c81e40298786004400c8e2f1c560ccc1ed8e24802b005415186850136090407382cb02920eca00fd05b190d005600f807d00ce484400f807d00ce03040148015082e2ce200acb43002a2ce42fa80b508e900a600f807d0022010460d82450fa21e5c20f8449279a017c014814d028901f600480031a89019e0088041183609143e8882300fa053c0338913142a416c1e3846f08ae46647934067829e01f40088041183609143e788050fa2208c3d687c9214e244c072905b1d3a0f1c0c48067279a11bca918083025a04140818457043202fc2128c5701ba39ea0a7c14f1ca23c7c014843b279a3c6a0a7c0c1002a01f40088041183609143e788050fa21eb43e490a708ea053c0728e9d03124f34a918067010604b40828103043202fc21280dd1cf1053e0a284a50efe14dc6754145807e3a8a00ad04f200e0054750407d8022010460d82450fa2208c20f8449279a244c224841f0022010460d82450fa21e5c252807d00be00a40a2814d84d200e47e54145802200fc541405fa00e3c7c7508fc900bd03060088da91c5a37041348e2e80530044020818b1ca20304773401f8022007c2f680090006025c0148b4714461d641308247024b337c0184029803e02dc20f8a8b002200a48268e9f1c56401400a8f1c8053007c05b841f001200441c487d10f5a246421b846700520f24130945f15aa1a9c67b8ffe805300446d48dc10f26389a00fc01f2422007c00883890fa21e3448c8029209a38ac8028f1d19a206242c58057119640f47d788f3208d00a600f838900520494804824104d23a1a092c0290f9e22740488121974e062c1c280d0812300446e08db31c5d00a600890071f123c7a00fc01f005223a4643402980220f2c82d8a8a803f007c826904b1d3e09a478e401f80220e243e78805003e00a40488011094a23cc130402993de413c8038f1f1c5a1adc014818906221b8c25982e310fd007e008801f08920244345826081230044034c06906fd01f61398457096614cc0908a3a80d300447238db30d4d007e008904f200e3c7c7508e2d002b06241de401187e600440ce8077003e157400a81af29661a1200ac01f0aba0964008809b033a01dc12f80150092033412e82410076193416281d915de3fdc2778ff502c201a4a70828708be09c49ed86cb14fd005600f80770756024420f80150289007e0088025003e00440ce8077035e1274342401f8022026c0ce801f009209041628c350249007e0a7814d003e11ec26881e504ea004404d825f281a01dc83a87cd112a051400884d10136097ca06819d054e0afc0af86f911fa0b6c0b7807d29723b820afc011092615c20a7c011003e053412f82591a724dbc04d819d029e181415f8fd71a2e081c24980031b5a4cac9768a0d09464a5c0af82ff083628520afc44908ce10720a7c0770076004404d8fa515150536008809b033a01dc34280e7048200ec16581499a1a3a4a00fc4d7099e079412f8259003e0402092c0770289012615c81b4805b200450c401f883e004404d819d00ee21e42678a8b003e06f4224803b0a9e102c2db8684802300440a583f30092000c01680112486133c8a482cf06b205d4049c03102920492024c3f308ea00b61f980110aba097c016923705460e243e788050f9242440248467083e01dc0a88879190e032401d8915024500b60089243009214cc3478467032634e49b7825904be107c151807702a221e48f484c1190e00ec48a9149006202b40e082cf0126025c1ea89ad061200b45914049802215740048049086a4862024c011002711cc00492430aba064c12f8449081600248f484a10d32179c555401187e6004c268801300220534971854d0ace01246208077070606bc00182a326de096448a876d28a244d401882e31a2e025c064823f0f921f3c8488805061e022401680df14450536009801109a24dbc69c912d029a119c21a822b22921db4347849d0f7624c49b88562829b44b469c936f18321d1c21a822b22921a3c24884f10f7500b630c85b322d2500a008c01309a200b409280130006133c8a48359006200440a4c2ff012e032424586190bea483c5118a1f1ab628c2008c01304be00b426782590006182ca0682a304ca11ec12287cf100a1f4441187c9104e0bfc69c82650006182c04b8e9d15e211bc22582e322920d6423d80030c16503415188e901ca073418780110716503a0a3c21d00c901163ae8619283500b600984d10026452412f802d0026119c151841f008a0d6448a83070192)) (q (ReplayFast.packedGroup 6 0x16b41e483cb04c21f6c7238e9b26d6243a024c49f0001002e04b80310c32037c1ad88cd0fd244ac0538b78800b0d6406a400180460a8c008800f023612bc03a8001000a0124908838300220f0c89983cb001627c2024c00f0236008c1518001000a01d43978f38801723cc0999066800b003c00080491fc23c7c0dd90068003000401182a300964842000c011001e046c01a8023054612bc11e87d10f1a091c0668001000a025c2fa803100420d641ad87ef019228cc3d080bf0b8d0016000841f0786025c2fa84750006134400340018aea0044007811b00ea00d401182a3095e08f43e8878d0f5a091c06680490096002c04b834d006237ac1b3861900421fb43f880010aea008c151823d0f921fcc00790051fa23ef431481070a360e5c1d4858f0c7a304400287a680170124025800f023601d401a80230546090478e83d9012e18a43138c8f001e3bc42ba803500460a8c008811b095e08f43e8878d0f921fcc8538247019a0d340188deb00423b9c3f6851b07620c740058396809700d401182a30022003c08d84af047a012402583c30aea01d43e788050cb6025c01887db06fe0624189830d0d260112025c3c30022003c08d8075095e1f6c3534049801e05ea016c00f0022381471e863b1bed008e0ce8023004a00b2011c0110b5a0984011819d0b5a015400780250096013c02d805f061622ec898804880bf012c0078ba51fa1016e027804b001e01e412587db0091008e0ce800f004a008a016c00f055201d40164055801e00441e187db0115013e025800f0022006415f8dba80970a9c15982408093003c77982bf1fa5008e24e82a8801f008c2bd800e8047008c24e800e8047008c08e8023033a003c00b801106d20dac130913d00b6033c12982f3009e045c0aa85590b8a2bb407687e48047003c01181ec8067037c07180c28047003c02682d1059e008c1ac80c90482003c2bd849103a200ca011c00f002e004413082d1059e0a8c024836906d60d341ac835b1bd60f94018800f002e004413080c90046056c11f87cf100a1f24848804b099e024c23381228097005c008809708ea10d48f081411f1a132439e4049859e003c15182d1051e0d641ad83e5001e005c008826102b608fc3e7880505c60c34064830f0d1a53b442582f30f924244171830f0062025c1c180490982022406f90291466119c2fa82fe8093004404b80310c320e0c354839b102e01b2011c94d239615543c340218c320152007c0210046003c0088bf1224a0894a85873f0092047425785450fbe4cac17992590e89012612e8075009100860118151004608940f5800f2292097403a806f004204ec0d540218046003c5f8873f22920a44008825d095e094c018802105460c1c3e788152a16070c24980c701963124080847507862e942ab834b0a8e14045b3403f9e3a017c715402780ea0472011c03f004a008c12d803f004e1f7c0078203229201bc5678009006250b40048011012e1cf424584c91f1a2f02011c00f2292004413080c900ba025c1238027007e049c018806f0042008c39e84c905e1008e0079149007e009c3ef800901ee045c01189dd0ed60dbc10084d30672539c4604027804e003c0254069a2da2ab49f3404b840645240378086804f00fc01382d30049009e48c801104c20954171803f0062003c01282a329fe08fc3e887cf104620148a480f70012025c2c48069004e012a034c76713ad012e00881d900960c3c10a89f30b661adc0979038809703fc0ec88d31fe500fe007825d00ea01248a480c9012e0a8c18387cf102a01a4008803104fe01bc010804b007e1be433e83470e7a069c2648b2902a62dc2037c097006200440be94ab00f2010c036ca2309922d02025c00f009245241518021007e009c025809704ba0044341873d0cb213247c6404980220674024801904820b147f981d907963902034c28f001e097403a9149002253b412e80310546008401f8687004d00fe00880ff03b21cbc2ab4027812e004467f84c921d1008604b8011002b281c2648a6e801f003c1678024801f003c0108ba4801f00541688021004e00fc1b4836b001e128c3f2846526fd00fe05c82d10c9a2d0c511836906d6003c2518d8f0fca4dfc06d846700e22d02013c01500ea044ca0682d10c9a42d416d80110082009c26a9075095e1f24853836906d601bc89e8323022a0bcc2298213007e1194234845b16da040201fc7e5014203c418a9161012a09aa013c015022600845a182d105b62d1c3ac80110c9a42d4257824706d20dac0378a23006244f406f8cdf05e6009c41f82131682119c05084488043005403a82d10c9a42d40ce83c3004200fc47983550b5212ec25c806d06d2084a01fc011095d00860088844802b00540558021174a00540108c1b00220104041819d048a1f2484890ad007e096c1f8836906d6003c1ac835b259e03540748a7f171e2d1c20f80690c92129460682e30526345c24793f309c23e8c9758fac807f306c0088041010609143e8878d033a005401080b904fe09841238097011e0dac007835906b600c406a80e90192186402a85a70fde1fac43b87a1101600fc08a846b08ca042c814859701f628b201fcb3119362d1a010c021002a02a4151835926f2321a010c0150042096c0088c1b010619ac3e49091214e005404b80210b5a) (q (ReplayFast.packedGroup 6 0x243c02f936b033e0b54717402b804200440008023001e0334015802f0072416c2668b3880730044010802b0002416c00dc011012e2d3400d8a24805f0d6409f402b8022098401182a300420e243e88797048e107c017846b08ce11241fa94e701d62b5401586a6805f008420f800f019a0044130802305460e243e5909d0fa21e34a068001003200bc1e1846523a600fc7168da91c4a4d7c314803120520d341ac80791bd612c4229810b01fa1b82017c021083e003c066801100460a8c1c487d10f2e1e343e490ad0d42000400c809706b600bc8e98b47007e2d045118e2d0c4e0f64110834d16621d6401ac44d0a5d00be20f8ad513e21a9c2de8e3129ce00ae01c890e8043127400782568037132401840018002006c12d8acf00f9006e000800900064a2c00882610002002405b841f00420004008804d003600d401182a3047a1f443cb802b002209841238009000603bc5a18b470eb217b40928a22805700240018583153e2b5448792d703a2075435382d50055006e008826100020024001860b00360086233813c8037000400480030022025c13082470bda006c01080ef168e288c3ac81248043000400480030022003c305841f012e013448c8261048e00d401182a3047a1f3c40287c9214e0abc062843701620c6c48786e1010201ec079830d009e52d414282668037000400480030022003c305841f012e013448c803500460a8c11e87c9104e17b4117837f1512474c2738fff1a4a3f4401783750b224eb490d863902fa1f1c30b875d0d5e03bc0b380068003012400d80010042012c07b805680970044130802107b6011e00787da804301440248021006a008c151800f008e096c03a8c1b048a1f248488ba500c1011e000801b083e003c0238df10095011e00d8023054600040108049006a503412287c900b60154217802305460004010801b009200d4a0682450f92016c02a80510cb6011c3e5909d0fa21e3441380111d763aa40bb8499140a4cbc9d686b921dd015601a800f20963a8481f8059221e02ec24d8054808f0124a0680210002049c02382b7201d016e01a802305460124a0682450f964274028802100b64844825904f046240fa02dc023054601240088021015d014600080490036014407b8057006a008c15180490002008400d805100ea306c12287c92122003c07b825b00c210bc02d40518022098407b80508037000407b80490036096c01a8023054601d460d82450f921fcc0108001001e12540318c871fc2413c7d888ff2091018e01182a300c5006e00d80490042000401a80230546003c0088261281a01cc2d482450f921fcc24a806f23a63f848249395022101be007801104c20f0c3ed40559fc208d4824401b8092008401a80230546003c02a807504b6306c12287c90fa2424441180610036324a030d0071fc240fc47d8fb0803700d401182a3183609143e888230f92424400780210022307c607801b1f660b949f985d3207d016e75f8e751d423a0463b8e91010a3aa202ac021006a008c1518011045e50344f8824523a61f243e887cb200e3574750903f2096209c3c6909d00b2443c09a932f275a486c96580f501e60f640c1861700c22dfa027c0230546013a029c41f0106000c23a402180aa014c007802100ea077412d802306b62b3c0414057883e3edc74140558786014c007802100ea0774011835906b6025c06485f50a12001c2688b7280a70004010804900a6008c007807503ba0d6c1a6836b006203dc19e825b00ae0fc4037405380460a8c0008049004216b403a8031001e07741e1836b069a01bc029839b012e1864643800f03ba03dc19e803500460a8ca0887d10f2e01541e6803300b6468c419406f86564e1c137854b0139014e011802100ea0004018825b0b5a01241518c87001e077407b833d006a008c15194110f92424402a805b1f463ef47e288fb1f71008601080530001017e00780110056031456a92d5121d014e007804b89420772010c097004217d400080f700460b54025835906b604dc0434021800203dc01182d5067a00441308097048e012401a82a328221f3444a87d10f1a1f244138031069a0d641ad8deb0192012c02f91d3004201c43f7862910ee2ea402983db00de1334289406f8092091c01a8023054650443e688950f92209c03740538062091c007883f0fb601ba025c00100220984011834d1bd603dc16a80490096014a044c5c90e0226a2043c083009200d401182a328221f2c84e83db24223a8c7438e9f04623a6a041c813168501c602d8fc680df11241fa91f9083e01bc9d686f11f8901be2248c0d07ea47e455f405f84b6008c15191d3006a50443e5909d001e25dc74f8ea3046244c474d405780460a8c8e98367006a50443e788050f921fcc848800f002209842d6805500b63f2c7dc8fbd1f462b3c31c805705ca2d0c5a38289049e52f430c86dd06bd015601182a300a9016e01a8023054650443e8879700660d9c3e688950f924244853857525a64b5c87a851b0dc21b740d38619212a1d6407a889f08f244ac404827d25260bac2ca924c80ab15d47518e790e0e146a029c0310786012401a8023054650443e688950fa21e5c2ba800f0022098412387db06fe243c56a88e9013200cc87a8053009f1fa4189404b878600d401182a328221f3444a800f0022) (ReplayFast.packedGroup 6 0x25c5a08a6f10862dc200dc20f00ba0322009c0970c32137c68b873d002629bc5328a7302325012009c097043a004c5a0896312ce1a54029815880270874040801c8017006c018801302fa01e403880970c3200b4130806b048e01b40698043212a083c00588a9019228b443b805d244900b60be807100ee00ac03f80c8805701e402e801d1682142c5a3401d812e186400e8a2d280a28c200ec0970c32037c173899516e1006e26b8013802600c400e802b03ae00ac00d802d04c2091c04680c9002a00240c18033145a142c27f8a3314561d9c0434033802a042c06480970c32132406f88cd1f1a1fbc0fa81ff166900b600a80970c3201ac0eb806d0102042ca058a2c803700ac07b8009003200fc036806b07ca0f6c0168591006e128400d402b802a0024010806d00d600cc1f283db281a010401a950b00fa083c3aa823b0cb600ac1208063030a01245168a311ac20fe2024c009009a025c30c83670992037c4bf8b7316e212c42f7820d014603ea015c20f047606240c180670056016410d80c72696068c05c8520806b00240e48041001250340198015004201b403580970c320d9c01a804d00c20f6c1b980630716164402c881b103a4d2c84e84c9258225fc0f38b72806b005408580c900da01ac04b80090312060c02a80670c520f6c0158059006a13246b685f5146500d604b861906ce28b45b98b711f1a037c35981f503622cd2019c015004201b40358261012e18640048019004601240b486290302061c1f282e303ea010402780332a16089410780cd01fe0bcc056805b006a4894264886f146228840a18a32806b28b459a8319028d00ce00c832f0066061c0c080970012008c31485690c320e2c4128807061e1acc04484c9144200d408f8a32811328b46e481468043017c01f8189004101b604b91bf0b661324518406b80da025a00ec09700ee081c1f981690e7a017c06f82e7237e2d02009c01304c20074250806a806f00dc01f804f20b6347a035c76b0012212c5a586d3260a01ac34d84d3013900760f8801c802b005404b401d8ed6169c00e808880270fcc055849f002502ae1f9936f03e202263b5884b0da61a6c04440a981022c52009c01308e9029e2838158814b09841aa807281470184026940d02ba017a050c04d0e0e00ba04ec47508e647840b8400b80160672013c2a3004d026e15180e081330a8c04d40258546009204ac2a30271004e009819c812705cc0ce409185460292047c2a30645000600080bc81170004a774089a26a0672043d2670339021600089fa810700044aa407da8a20672039c0010d8501c664b819c80df0b3c0ce406780023b22031c0011ed101860008f6680bf00047b7405b8002374202bc001059901560008ed280a300047ce404f80023762026c0011ee1012e0008f48809300046db404780023d4a01fc0011bc100e60008f40806700046f2402f80023dca016c0011bb500ae0008eca804700046f1402180023b42006c001001a101200fc00100323da41288f66803700046f086b71bc9004600087071bc9003e383818a800b370c000c0010012000c3058001088a006a000c01b001e000407b80cc8003000400d800500450006008800100460a8c20f801f005a0f0c8e98e2d07b615d401182a3047e1f2c84e87cd112a1f248568827214e004420f83c323a6000401580751c5612bc123801b003208bc712843906ea4d7c2c88e270c5230442e590b70d661f1c38686ff04f203fc64488bf004237ba016c011001e00ac25787db002200ac01182a3003e01d4a06823f0fa2208c3e490a7083e006c000800f005e033407f8439005a48248bd402d801e00440168033192637f48cb83171bdd00ce0078011018a243c6178e30805f004401580230546007c03a940d047e1f4441187c9215a429c20f801b0172000416a8021012e0d6c21c802f1926288c5a38e2d1bde389c07c80dd0eb212c445f402f86360044020800100460a8c007822f018a243c3538e31020e321c98980a30ef60e7c712402b8036003c07b811a803f110c00dc0110036005c35080230546007c11e87d110461f2484880090006096c3058d4507c2107c1e18c930055007e008801b002e1a8401182a304b601d460d82450f92424400f802f07c200aa017c067003f003c00d807503ba096c011801f1c3e00bc23a800309a20d642678092805f006c00f859d005e119c91a402f803e006c00b8272803f006c03a801704b6004435080230546306c12287c9212200ac000801e805700440008019001e379c6fe88fb1c49006e00d80b70022098400d8009000617b412384670053025c0189029099e509c3ac875d16f1006e00882610002008c151800f003600ac1c487c90fa242b4411802907860a94008844b08ae336c6498e2d032a36a2015c01b07a600a600d8011008e0982010c01104c20664011401b80020044010802b005e00cc82d801100460a8c350800123a6006c59c819b005100ce017802b0042004400080230786416c23a814b099e0bfa017c02b0022098401182a300420e243e887970d42091c0008019083e025c01791d31c5a30c46d48e251c560ccc1ec86270c5200c4717803305aa09f407f87ed01120ec2017c02b002200844f8844900222b541308097083e008c15183890f9a22543e887970f92429c123800129ce)))) (q (q (ReplayFast.packedGroup 5 0xcf426784c108ce4864050902907aa0fd40c1864b053622a451381c51665003e01980a10312003c02a4011806200cc0018d4504be01d40088022800b025c01987590c32133c260846707aa2e5c421879b16624d9459e40018016133404b8031001600cc3ac800104c2091c00285ed016e110466f8261001645242678a23004201cc052806f127500160008261001600c40199149041e032404b84cf00060014026805f003217cc2fa81cd0142119c250849d28be09040108073003e05fc0e881c70a4100160008261048e025c005803100661d648a4820f0192085c0dc84cf00561284002850d006a006a002c097099e28c451185b3000a014201ac217012e186406f88cd0fde44ac44f802914ca2cc40c181fe805700041308247001600c40199149041e032410b81b9099e0084286802b0037006c17f4021812e28c45118a070b660082015c0970eb218641b380df119a44ac44f802914ca2d14598818300421acc0ef4029812e02a4891401b84c2025c3ac80310016008c233801128be40a424e84b100e6422451140018016452410780c9042e00c411581b900ee096425f936f1a7209b401580b70882107c000805f007600e401e804b0ada09dc00d8127021a1254294806f010a076c0d1851f14c9006e8a4820f01060322000c02b016e17b469c936f0016452425f825900ee00c4019820f0192085c11581b90006006c0c9852900de130423381a305f6000401482e5135a287c93880648057002c8a484bf04b200c4019820f019200d40158082806b34e49b79149097e01dc10780c9042e025c30c83670456133c093849f032614a403784c1001a068c17d82ff08ce48644d6902907ea147c938853f164900ce04b84cf0006035c519402b8016452425f8077041e032401881b9099e006c28682fe8037032404b84cf003628c451185b30115006e06484c1012e1d6410b8619099e119c04583d5172e16cc359879b08622cc2009c4d7140d002e004800b00ea096c00982630ece01a44d98092802700c404b86190016097c2d68013145a00ac0198a0700f2288ca05801b008500ce04b8a2d0c3216b45ab402b812e16b409880c900ba502a009c031012e186400580750012005c60d825f0b5a037c145898316e61d640198b71002601e4537806b00861fa4a01833d041e082444f80c91b922cd44048431005601ec1904013812e002c2d680310c320a2c5b9803304b605f41f880128067025c3ac800b0b5a00c430c828b1306037c03a8009002e306c12f85c3040604c4035833d0412032431884b1166a372402e889f211244ac404843100f60c84466402d81be0b9c03b84c8803b) (q (ReplayFast.packedGroup 4 0x2c01880df001a025c000801d289e0b9c9098875000e2294a85802901922d1404d8a64801700c406f800d012e002c0cb94ab16e6001c173400b8062003404b802d16e619f426b800a801b003400786f9022a00040128345019202440f7400f80020094018800f001a025c016802716e209245a0400f8062003489280c92956025c0008025005a0d14537400d801e1be40188115043a0f0c00680970eb200041f9802d16e21984185802f00ea1274024400f8062037c0068097000200b45b88b410cc21fa44788045048e2d843498cb8801b134c26b8097006200345a0896312ce029c532400d80161b1c32d803101be0dac19e80970eb2000400780771a720b9c5378bfb001a23bc3ce834f0ff20324282812916ce25c402b400d94de4dbc000800d09462ca459a83050502011a007c0df012e058c00a400d84b24dbc251952880170004012803106d60aa4047847508e6002c2d6825f025601ac04082f88017002493b89dd0da6478461386988003002c268800b2292083c0dc8001099a01d400b85ad019200c48a4833d099e000c6a280331836004400d800f05fe0354006401b812e1d645038a731212299453180df255201ec3f486dd034e227c04f88090641003e00880031a8a01d42d680c90062003c07b8127012e00cc3ac82172292) (ReplayFast.packedGroup 3 0xc40038a2d012e00040048a31001628cca8580c900ba026c30f80791445002e0038009146200040128097006218641b3800b00f2026c06481eb1442130c36e83ef1451002e0008007001228c43308031145a025c51180b30c3e485c4788a0700ba13ac51481790191002600380090016100c519400b89a600040038a2d144602cc00940078016001c0188079012e0034000802d16e22dcc04d810e8017134c003c00d0016003c003890d0021003e0038369001600c404b800d00020094016800e8023034c5a3400f81be025c30c836716e22dcc5a094032a160d44454889f019237243d0805d07fe42240ab91c2800f))) (q (ReplayFast.packedGroup 2 0x29aa002c0df012e18641b38001004a001c0048095025203240f5800513322cc426086dd07de2cf2002c001004a025409480c903d6087404c80072292133c5a28081000a006401d82ff07763e92004c0df012e186400384cf00020c2c6718fd717f61e6c3d0912b11522334331824705fe345c23383d4800f) (q (ReplayFast.packedGroup 1 0x133c5188661012e288c2688a0700620c2c90b4005800e1334018800709a200cc06f8007099e025c000800514e6299433087e9242e23c41238fd71a2e) (ReplayFast.packedGroup 0 0x384cd0002001c00180051466)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34712 : (runProg 6 (evenMask 217) (s34712,get4 s34712 0) p34712).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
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
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 17] [30] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [30] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 33] [30] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6181 := (m.poolC false [17, 24] [30] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h46 h82 h84 h86 h88 h92 h96 h104 h106 h108 h110
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u96 (R u88 (R u84 Z1213 84) 88) 96)
  have u72 := (R u96 (R u88 (R u84 Z1225 84) 88) 96)
  have u120 := (R u96 (R u88 (R u84 Z1226 84) 88) 96)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s34712 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3579,(R Z7644 u92 92),(R u1 Z3 1)⟩,⟨(R u79 Z742 79),(R Z4728 u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1893,Z5871,Z1893,Z1893⟩,⟨Z2787,Z6810,Z2787,Z2787⟩⟩,⟨⟨Z159,Z3769,Z159,Z159⟩,⟨Z1236,Z4970,Z1236,Z1236⟩,⟨(R Z2108 u42 42),(R Z6104 u82 82),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u106 Z3005 106),Z6969,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z406,(R Z4044 u72 72),Z406,Z406⟩,⟨(R (R Z1392 u92 92) u95 95),(R (R (R Z5319 u22 22) u86 86) u87 87),(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨(R u46 Z2356 46),Z6316,(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨Z3186,(R Z7110 u92 92),Z3186,Z3186⟩⟩,⟨⟨Z568,(R (R Z4298 u22 22) u86 86),Z568,Z568⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5441 u87 87),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2570 113),Z6620,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3328,(R Z7254 u82 82),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3637,(R Z7686 u92 92),(R u65 Z27 65)⟩,⟨(R u15 Z767 15),(R (R (R Z4787 u22 22) u72 72) u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u46 Z1929 46),Z5967,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u127 Z2846 127),Z6837,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z212 1),Z3827,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1287,Z5049,Z1287,Z1287⟩,⟨(R u108 (R u106 Z2178 106) 108),Z6159,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u127 Z3056 127),Z6999,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4120,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1471,(R (R Z5339 u22 22) u86 86),Z1471,Z1471⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6448,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3225,Z7136,Z3225,Z3225⟩⟩,⟨⟨(R Z612 u92 92),(R Z4336 u87 87),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1773,(R Z5556 u120 120),Z1773,Z1773⟩,⟨(R u113 Z2632 113),Z6713,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3397,(R Z7292 u82 82),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3670,Z7740,(R u1 Z44 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R Z4870 u72 72),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u104 Z1962 104),Z6008,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u49 Z2930 49),Z6871,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z269,Z3862,Z269,Z269⟩,⟨Z1303,(R Z5088 u87 87),Z1303,Z1303⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z6196 u82 82),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R Z3096 u44 44),(R Z7038 u82 82),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z496,Z4174,Z496,Z496⟩,⟨Z1507,(R (R Z5378 u22 22) u86 86),Z1507,Z1507⟩,⟨(R u49 Z2518 49),Z6495,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3249 127),(R (R Z7176 u82 82) u92 92),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z669,Z4468,Z669,Z669⟩,⟨Z1817,Z5766,Z1817,Z1817⟩,⟨(R u84 Z2688 84),Z6738,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3463,(R Z7433 u92 92),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z113,Z3724,Z7807,Z113⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R Z4939 u22 22) u86 86),(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R u84 (R Z1020 u82 82) 84) u92 92)⟩,⟨(R u104 Z2013 104),(R Z6056 u92 92),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2978,(R (R Z6905 u82 82) u92 92),Z2978,Z2978⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z3911 u22 22) u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1340 u82 82) u92 92),Z5166,(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨Z2295,(R Z6248 u92 92),Z2295,Z2295⟩,⟨(R u63 Z3138 63),Z7069,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4268 u22 22) u86 86),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1551 u86 86),(R (R Z5404 u22 22) u86 86),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u113 Z2537 113),Z6564,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3272 63),(R Z7225 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z709,(R Z4640 u120 120),Z709,Z709⟩,⟨(R u108 Z1852 108),Z5812,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2738 113),(R Z6761 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3517,Z7595,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3589,(R Z7651 u92 92),(R u1 Z9 1)⟩,⟨(R u79 Z747 79),(R (R Z4736 u72 72) u87 87),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1899,(R Z5886 u82 82),Z1899,Z1899⟩,⟨(R (R Z2802 u86 86) u120 120),(R Z6818 u92 92),(R (R Z2802 u86 86) u120 120),(R (R Z2802 u86 86) u120 120)⟩⟩,⟨⟨(R u84 Z175 84),Z3793,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1257,(R Z4976 u120 120),Z1257,Z1257⟩,⟨(R u106 Z2115 106),Z6120,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u106 Z3011 106),(R Z6973 u92 92),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4059 u22 22) u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1404,(R (R (R (R Z5324 u22 22) u86 86) u87 87) u120 120),Z1404,Z1404⟩,⟨(R u46 Z2363 46),Z6343,(R u46 Z2363 46),(R u46 Z2363 46)⟩,⟨Z3195,(R Z7117 u92 92),Z3195,Z3195⟩⟩,⟨⟨Z579,(R (R (R Z4302 u22 22) u86 86) u120 120),Z579,Z579⟩,⟨Z1735,(R Z5476 u87 87),Z1735,Z1735⟩,⟨(R Z2593 u82 82),Z6663,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3353,(R Z7262 u82 82),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3644,Z7696,(R u65 Z31 65)⟩,⟨(R u96 (R u79 Z790 79) 96),(R (R (R Z4793 u22 22) u72 72) u86 86),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u46 Z1933 46),Z5980,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨Z2870,Z6842,Z2870,Z2870⟩⟩,⟨⟨(R u65 Z226 65),Z3831,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1291,(R Z5054 u120 120),Z1291,Z1291⟩,⟨Z2203,Z6164,Z2203,Z2203⟩,⟨(R u127 Z3063 127),Z7007,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z471,(R (R Z4128 u22 22) u86 86),Z471,Z471⟩,⟨Z1481,(R (R Z5348 u22 22) u86 86),Z1481,Z1481⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6456 u92 92),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R Z3229 u110 110),Z7144,(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4356 u87 87),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1786,(R Z5581 u120 120),Z1786,Z1786⟩,⟨(R u113 Z2636 113),Z6721,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3415,Z7331,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3686,Z7757,(R u65 Z65 65)⟩,⟨Z935,(R Z4897 u72 72),Z935,Z935⟩,⟨(R Z1975 u110 110),Z6025,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u113 Z2943 113),Z6883,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z273 u22 22),Z3868,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1307,Z5109,Z1307,Z1307⟩,⟨(R u108 Z2273 108),(R Z6204 u82 82),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u108 Z3105 108),(R Z7043 u82 82),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u106 Z500 106),Z4188,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R (R Z1524 u22 22) u32 32),(R (R Z5384 u22 22) u86 86),(R (R Z1524 u22 22) u32 32),(R (R Z1524 u22 22) u32 32)⟩,⟨(R u113 Z2525 113),Z6524,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3254 127),(R (R Z7190 u82 82) u92 92),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u46 Z680 46),Z4512,(R u46 Z680 46),(R u46 Z680 46)⟩,⟨Z1828,Z5781,Z1828,Z1828⟩,⟨(R u49 Z2705 49),Z6745,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3488,Z7451,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3747,Z7841,(R u65 Z118 65)⟩,⟨(R Z1046 u22 22),(R (R Z4944 u22 22) u86 86),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u104 Z2061 104),Z6067,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R Z2988 u42 42),(R Z6909 u82 82),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u15 Z318 15),(R Z3998 u72 72),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1355,Z5182,Z1355,Z1355⟩,⟨(R u46 Z2304 46),Z6260,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨(R u127 Z3153 127),Z7080,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4276 u22 22) u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u96 (R u88 Z1646 88) 96),(R (R (R Z5409 u22 22) u86 86) u120 120),(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,⟨(R u49 Z2542 49),Z6572,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3296 127),(R (R Z7229 u82 82) u92 92),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R Z719 u110 110),(R Z4684 u120 120),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u104 Z1857 104),Z5828,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u113 Z2745 113),Z6773,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3536,Z7604,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3595,(R Z7659 u92 92),(R u65 Z19 65)⟩,⟨(R u79 Z753 79),(R (R (R Z4752 u22 22) u72 72) u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1906,Z5942,Z1906,Z1906⟩,⟨Z2806,(R Z6823 u92 92),Z2806,Z2806⟩⟩,⟨⟨(R u84 Z187 84),Z3808,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1264,Z5013,Z1264,Z1264⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6131,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u63 Z3024 63),(R Z6980 u92 92),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4092,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1418 u20 20),(R (R Z5330 u22 22) u86 86),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u46 (R Z2370 u42 42) 46),Z6411,(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,⟨Z3208,Z7122,Z3208,Z3208⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4306 u22 22) u86 86),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u106 Z1753 106),(R Z5508 u87 87),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2597 49),Z6671,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3372,(R Z7269 u82 82),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3651,Z7711,(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z4797 u22 22) u72 72) u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1943,Z5989,Z1943,Z1943⟩,⟨(R (R Z2884 u24 24) u40 40),Z6848,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z237 65),Z3843,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1295,(R (R Z5075 u22 22) u86 86),Z1295,Z1295⟩,⟨(R Z2214 u44 44),(R Z6171 u82 82),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3075,Z7014,Z3075,Z3075⟩⟩,⟨⟨(R Z484 u42 42),Z4144,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1492,(R (R Z5353 u22 22) u86 86),Z1492,Z1492⟩,⟨(R u108 (R u104 Z2497 104) 108),(R Z6464 u92 92),(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨(R u63 Z3235 63),Z7151,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4384,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1791,(R Z5650 u120 120),Z1791,Z1791⟩,⟨Z2658,Z6728,Z2658,Z2658⟩,⟨Z3432,Z7360,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3701,Z7773,(R Z87 u82 82)⟩,⟨Z943,Z4911,Z943,Z943⟩,⟨Z1996,Z6032,Z1996,Z1996⟩,⟨(R u113 Z2953 113),Z6891,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3877,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1321,Z5123,Z1321,Z1321⟩,⟨(R u108 (R u106 Z2281 106) 108),(R Z6224 u82 82),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u108 Z3114 108),(R Z7050 u82 82),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u106 Z504 106),(R (R (R Z4256 u22 22) u86 86) u87 87),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u96 Z1530 96),(R (R Z5388 u22 22) u86 86),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u113 Z2529 113),Z6539,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3260 127),(R Z7201 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u46 Z689 46),(R Z4578 u120 120),(R u46 Z689 46),(R u46 Z689 46)⟩,⟨(R (R Z1844 u40 40) u44 44),Z5788,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u49 Z2713 49),(R Z6749 u82 82),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3495,(R Z7568 u92 92),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3759,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1072 u86 86) u87 87),(R (R (R Z4949 u22 22) u86 86) u120 120),(R (R Z1072 u86 86) u87 87),(R (R Z1072 u86 86) u87 87)⟩,⟨(R (R u104 (R Z2080 u72 72) 104) u120 120),Z6080,(R (R u104 (R Z2080 u72 72) 104) u120 120),(R (R u104 (R Z2080 u72 72) 104) u120 120)⟩,⟨Z2992,(R Z6916 u82 82),Z2992,Z2992⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4020 u72 72),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1366,Z5188,Z1366,Z1366⟩,⟨(R Z2342 u110 110),Z6283,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3164 127),Z7097,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4280 u22 22) u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1659,(R (R Z5413 u22 22) u86 86),Z1659,Z1659⟩,⟨(R u49 Z2546 49),Z6592,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3318,(R (R Z7236 u82 82) u92 92),Z3318,Z3318⟩⟩,⟨⟨(R Z723 u110 110),(R Z4700 u120 120),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u108 (R u104 Z1861 104) 108),Z5859,(R u108 (R u104 Z1861 104) 108),(R u108 (R u104 Z1861 104) 108)⟩,⟨Z2756,Z6784,Z2756,Z2756⟩,⟨Z3543,Z7632,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3620,(R Z7666 u92 92),(R u65 Z23 65)⟩,⟨(R u15 Z760 15),(R Z4767 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1920,Z5960,Z1920,Z1920⟩,⟨(R u63 Z2815 63),Z6829,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z200 1),Z3816,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1282,Z5042,Z1282,Z1282⟩,⟨(R u106 Z2171 106),Z6139,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u63 Z3037 63),Z6991,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4108,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1455,(R (R Z5335 u22 22) u86 86),Z1455,Z1455⟩,⟨Z2401,Z6440,Z2401,Z2401⟩,⟨Z3216,Z7128,Z3216,Z3216⟩⟩,⟨⟨Z602,(R (R Z4312 u22 22) u86 86),Z602,Z602⟩,⟨Z1761,Z5546,Z1761,Z1761⟩,⟨(R u113 Z2621 113),Z6707,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3380,(R Z7281 u82 82),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3661,Z7732,(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4817 u72 72),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z1954 104),Z5996,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u49 Z2921 49),Z6857,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z247,Z3854,Z247,Z247⟩,⟨Z1299,(R (R Z5084 u22 22) u86 86),Z1299,Z1299⟩,⟨(R u108 Z2223 108),(R Z6184 u82 82),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3089,Z7026,Z3089,Z3089⟩⟩,⟨⟨(R u106 Z489 106),Z4160,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R Z1497 u95 95),(R (R Z5373 u22 22) u86 86),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u49 Z2511 49),(R Z6484 u92 92),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3242 63),Z7170,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4412 u120 120),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1812,Z5757,Z1812,Z1812⟩,⟨(R Z2671 u20 20),Z6733,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3439,Z7413,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3716,Z7794,(R u1 Z92 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z4919,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u104 Z2006 104),Z6043,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2961,Z6899,Z2961,Z2961⟩⟩,⟨⟨(R (R Z299 u72 72) u86 86),Z3883,(R (R Z299 u72 72) u86 86),(R (R Z299 u72 72) u86 86)⟩,⟨(R (R Z1336 u82 82) u92 92),Z5156,(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨(R u108 Z2285 108),(R Z6231 u82 82),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u63 Z3126 63),Z7057,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4260 u22 22) u86 86),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u96 Z1538 96),(R (R Z5393 u22 22) u86 86),(R u96 Z1538 96),(R u96 Z1538 96)⟩,⟨(R u113 Z2533 113),Z6559,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3266 63),(R Z7218 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z702,Z4600,Z702,Z702⟩,⟨Z1848,Z5803,Z1848,Z1848⟩,⟨(R u113 Z2727 113),(R Z6754 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3501,(R Z7577 u92 92),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z146,Z3763,Z146,Z146⟩,⟨Z1142,(R Z4953 u87 87),Z1142,Z1142⟩,⟨Z2096,Z6095,Z2096,Z2096⟩,⟨(R u106 Z3001 106),Z6936,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4036 u72 72),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1387,(R (R (R Z5314 u22 22) u86 86) u87 87),Z1387,Z1387⟩,⟨Z2347,Z6291,Z2347,Z2347⟩,⟨Z3177,Z7106,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4292 u22 22) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5417 u22 22) u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2550 49),Z6600,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3324,(R Z7245 u82 82),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z732 15),Z4716,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1874,(R Z5867 u120 120),Z1874,Z1874⟩,⟨(R Z2776 u22 22),Z6792,(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3566,(R Z7640 u92 92),Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3582,(R Z7646 u92 92),(R u1 Z4 1)⟩,⟨(R u79 Z743 79),Z4732,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1894,(R Z5872 u120 120),Z1894,Z1894⟩,⟨Z2796,Z6815,Z2796,Z2796⟩⟩,⟨⟨(R Z162 u20 20),Z3771,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1242,Z4971,Z1242,Z1242⟩,⟨(R u106 Z2110 106),Z6107,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u106 Z3007 106),Z6970,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4048 u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1393 u95 95),(R (R (R Z5321 u22 22) u86 86) u87 87),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u46 Z2357 46),Z6328,(R u46 Z2357 46),(R u46 Z2357 46)⟩,⟨(R u46 Z3189 46),(R Z7112 u92 92),(R u46 Z3189 46),(R u46 Z3189 46)⟩⟩,⟨⟨Z573,(R (R Z4299 u22 22) u86 86),Z573,Z573⟩,⟨Z1712,(R Z5464 u87 87),Z1712,Z1712⟩,⟨(R u113 Z2572 113),Z6623,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3342,(R Z7255 u82 82),Z3342,Z3342⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3639,(R Z7687 u92 92),(R u65 Z28 65)⟩,⟨(R u79 Z785 79),(R (R (R Z4789 u22 22) u72 72) u86 86),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1930,Z5968,Z1930,Z1930⟩,⟨(R u127 Z2849 127),Z6838,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3828,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1288,Z5050,Z1288,Z1288⟩,⟨(R u106 Z2182 106),Z6160,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3057 127),Z7000,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4125 u22 22) u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1478,(R (R Z5342 u22 22) u86 86),Z1478,Z1478⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6452 u92 92),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R Z3226 u110 110),Z7139,(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨Z618,(R Z4340 u87 87),Z618,Z618⟩,⟨Z1774,Z5558,Z1774,Z1774⟩,⟨(R u113 Z2633 113),(R Z6714 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3399,Z7297,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3680,Z7745,(R u1 Z45 1)⟩,⟨(R Z888 u20 20),(R (R Z4891 u72 72) u120 120),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u104 Z1963 104),Z6019,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u49 Z2932 49),Z6872,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z270 u22 22),Z3863,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1304,(R Z5094 u87 87),Z1304,Z1304⟩,⟨(R u108 (R u106 Z2270 106) 108),(R Z6199 u82 82),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R Z3097 u44 44),(R Z7040 u82 82),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z497,Z4176,Z497,Z497⟩,⟨Z1510,(R (R (R Z5379 u22 22) u86 86) u120 120),Z1510,Z1510⟩,⟨(R u49 Z2520 49),Z6496,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3250 127),(R Z7177 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z671,Z4476,Z671,Z671⟩,⟨Z1818,Z5774,Z1818,Z1818⟩,⟨(R u84 Z2693 84),Z6739,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3464,Z7443,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3742,Z7816,(R u65 Z115 65)⟩,⟨Z1023,(R (R Z4940 u22 22) u86 86),Z1023,Z1023⟩,⟨Z2029,Z6059,Z2029,Z2029⟩,⟨Z2980,(R Z6906 u82 82),Z2980,Z2980⟩⟩,⟨⟨(R u15 Z314 15),(R Z3980 u72 72),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1341,Z5167,Z1341,Z1341⟩,⟨(R u46 Z2300 46),Z6252,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨(R u63 Z3140 63),(R Z7070 u92 92),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4273 u22 22) u86 86),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5405 u22 22) u86 86) u120 120),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2538 113),Z6567,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3291 127),(R Z7226 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z711,Z4648,Z711,Z711⟩,⟨(R u108 Z1853 108),Z5824,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u113 Z2739 113),(R Z6762 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3521,Z7596,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3591,(R Z7654 u92 92),(R u1 Z12 1)⟩,⟨(R u79 Z748 79),(R Z4741 u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1900,Z5914,Z1900,Z1900⟩,⟨(R (R Z2803 u86 86) u120 120),(R Z6819 u92 92),(R (R Z2803 u86 86) u120 120),(R (R Z2803 u86 86) u120 120)⟩⟩,⟨⟨(R u84 Z177 84),Z3794,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1259,Z4977,Z1259,Z1259⟩,⟨(R u106 Z2116 106),(R Z6123 u92 92),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3013,(R Z6974 u92 92),Z3013,Z3013⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4060 u22 22) u86 86),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1410,(R (R (R Z5325 u22 22) u86 86) u87 87),Z1410,Z1410⟩,⟨(R u46 Z2364 46),Z6347,(R u46 Z2364 46),(R u46 Z2364 46)⟩,⟨(R u46 Z3196 46),Z7118,(R u46 Z3196 46),(R u46 Z3196 46)⟩⟩,⟨⟨Z582,(R (R (R Z4303 u22 22) u86 86) u120 120),Z582,Z582⟩,⟨(R Z1736 u42 42),(R Z5483 u87 87),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2594,Z6664,Z2594,Z2594⟩,⟨Z3355,(R Z7263 u82 82),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3645,Z7702,(R u65 Z32 65)⟩,⟨(R u96 (R u79 Z794 79) 96),(R (R (R Z4794 u22 22) u72 72) u86 86),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1934,(R Z5983 u92 92),Z1934,Z1934⟩,⟨(R Z2880 u40 40),Z6845,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u65 Z227 65),Z3832,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1292,Z5056,Z1292,Z1292⟩,⟨Z2204,Z6165,Z2204,Z2204⟩,⟨Z3068,Z7008,Z3068,Z3068⟩⟩,⟨⟨(R Z481 u42 42),(R Z4132 u87 87),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1482,(R (R (R Z5349 u22 22) u86 86) u120 120),Z1482,Z1482⟩,⟨Z2454,(R Z6459 u92 92),Z2454,Z2454⟩,⟨(R u63 Z3232 63),Z7146,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4360 u87 87) u120 120),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1787,Z5627,Z1787,Z1787⟩,⟨Z2645,Z6722,Z2645,Z2645⟩,⟨Z3417,(R Z7333 u92 92),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3688,Z7766,(R u65 Z66 65)⟩,⟨Z936,(R Z4900 u72 72),Z936,Z936⟩,⟨Z1977,Z6027,Z1977,Z1977⟩,⟨(R u113 Z2946 113),(R Z6884 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z282,Z3874,Z282,Z282⟩,⟨Z1308,Z5110,Z1308,Z1308⟩,⟨(R u108 Z2275 108),(R Z6211 u82 82),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3108,(R Z7044 u82 82),Z3108,Z3108⟩⟩,⟨⟨(R u106 Z501 106),(R (R (R Z4253 u22 22) u86 86) u87 87),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R (R Z1526 u22 22) u32 32),(R (R Z5385 u22 22) u86 86),(R (R Z1526 u22 22) u32 32),(R (R Z1526 u22 22) u32 32)⟩,⟨(R u113 Z2526 113),Z6532,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3255 127),(R Z7196 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z682,Z4568,Z682,Z682⟩,⟨Z1834,Z5782,Z1834,Z1834⟩,⟨(R u49 Z2706 49),Z6746,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3489,Z7452,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3749,Z7842,(R u65 Z126 65)⟩,⟨(R Z1048 u22 22),(R (R Z4946 u22 22) u86 86),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u104 Z2067 104),Z6068,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R Z2989 u42 42),(R Z6911 u82 82),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4002 u72 72),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1356,(R Z5184 u120 120),Z1356,Z1356⟩,⟨Z2313,Z6264,Z2313,Z2313⟩,⟨(R u127 Z3154 127),Z7081,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4277 u22 22) u86 86),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u96 (R u88 Z1647 88) 96),(R (R Z5410 u22 22) u86 86),(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨(R u49 Z2543 49),Z6579,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R (R Z7230 u82 82) u92 92),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨(R Z720 u110 110),Z4688,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u108 Z1858 108),Z5830,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2750,Z6778,Z2750,Z2750⟩,⟨Z3538,Z7611,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3596,(R Z7661 u92 92),(R u65 Z20 65)⟩,⟨(R (R u79 Z757 79) u95 95),(R (R Z4753 u72 72) u87 87),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1911,Z5955,Z1911,Z1911⟩,⟨(R u63 Z2808 63),(R Z6826 u92 92),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R Z189 u72 72),Z3810,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1265,Z5020,Z1265,Z1265⟩,⟨(R u108 (R u106 Z2165 106) 108),Z6132,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u63 Z3025 63),(R Z6981 u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4098,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1420 u20 20) u32 32),(R (R Z5331 u22 22) u86 86),(R (R Z1420 u20 20) u32 32),(R (R Z1420 u20 20) u32 32)⟩,⟨(R u46 (R Z2371 u42 42) 46),Z6412,(R u46 (R Z2371 u42 42) 46),(R u46 (R Z2371 u42 42) 46)⟩,⟨Z3210,Z7125,Z3210,Z3210⟩⟩,⟨⟨Z593,(R (R Z4307 u22 22) u86 86),Z593,Z593⟩,⟨(R u106 Z1755 106),(R Z5518 u120 120),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2598 49),Z6672,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3375,(R Z7270 u82 82),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3652,Z7721,(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z4798 u22 22) u72 72) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u46 Z1944 46),Z5991,(R u46 Z1944 46),(R u46 Z1944 46)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6850,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z238 65),Z3847,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1296,(R (R Z5078 u22 22) u86 86),Z1296,Z1296⟩,⟨(R u108 Z2217 108),(R Z6172 u82 82),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3080,Z7015,Z3080,Z3080⟩⟩,⟨⟨(R Z485 u42 42),Z4152,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R Z1494 u95 95),(R (R Z5355 u22 22) u86 86),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u108 (R u104 Z2498 104) 108),(R Z6471 u92 92),(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨(R u63 Z3237 63),Z7160,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4386,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1799,Z5663,Z1799,Z1799⟩,⟨Z2664,Z6729,Z2664,Z2664⟩,⟨Z3434,Z7368,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z88,Z3703,Z7784,Z88⟩,⟨(R u84 Z951 84),Z4915,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R Z2001 u40 40),(R Z6035 u82 82),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2955 113),Z6893,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z3880,(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨Z1324,Z5148,Z1324,Z1324⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z6225 u82 82),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨(R Z3119 u92 92),(R Z7051 u82 82),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u106 Z505 106),(R (R Z4257 u22 22) u86 86),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1532,(R (R Z5389 u22 22) u86 86),Z1532,Z1532⟩,⟨(R u113 Z2530 113),Z6540,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R (R Z7215 u82 82) u92 92),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R u46 Z690 46),(R Z4580 u120 120),(R u46 Z690 46),(R u46 Z690 46)⟩,⟨(R u104 Z1845 104),Z5790,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u49 Z2717 49),(R Z6751 u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3496,(R Z7569 u92 92),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3760,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1074 u86 86),(R (R Z4950 u22 22) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R u104 (R Z2081 u72 72) 104) u120 120),Z6091,(R (R u104 (R Z2081 u72 72) 104) u120 120),(R (R u104 (R Z2081 u72 72) 104) u120 120)⟩,⟨(R u106 Z2994 106),Z6921,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z354,(R Z4028 u72 72),Z354,Z354⟩,⟨Z1381,(R Z5191 u120 120),Z1381,Z1381⟩,⟨(R Z2343 u110 110),Z6284,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3165 127),Z7098,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4282 u22 22) u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5414 u22 22) u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2547 49),Z6595,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3320,(R (R Z7237 u82 82) u92 92),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z727 15),Z4704,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u108 (R u104 Z1862 104) 108),(R Z5863 u120 120),(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨Z2764,Z6785,Z2764,Z2764⟩,⟨Z3553,(R Z7633 u92 92),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3632,(R Z7676 u92 92),(R u65 Z24 65)⟩,⟨(R u15 Z762 15),(R (R (R (R Z4784 u22 22) u72 72) u86 86) u87 87),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1922,(R Z5961 u82 82),Z1922,Z1922⟩,⟨(R u63 Z2820 63),Z6830,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u1 Z201 1),Z3817,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1283,Z5043,Z1283,Z1283⟩,⟨(R u106 Z2172 106),Z6140,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3045 127),Z6992,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4110 u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1464,(R (R Z5336 u22 22) u86 86),Z1464,Z1464⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6444,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3218,Z7129,Z3218,Z3218⟩⟩,⟨⟨(R u108 Z604 108),(R Z4316 u87 87),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1765,Z5550,Z1765,Z1765⟩,⟨(R u113 Z2622 113),Z6708,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3392,(R Z7282 u82 82),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3665,Z7733,(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4822 u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1956,Z5999,Z1956,Z1956⟩,⟨(R u49 Z2926 49),Z6860,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z251,Z3858,Z251,Z251⟩,⟨Z1300,(R (R (R Z5085 u22 22) u86 86) u120 120),Z1300,Z1300⟩,⟨(R u108 Z2224 108),(R (R Z6187 u82 82) u92 92),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z3092 u44 44),Z7034,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z491,Z4168,Z491,Z491⟩,⟨(R Z1499 u95 95),(R (R Z5374 u22 22) u86 86),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2514 49),(R Z6487 u92 92),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3244 63),Z7171,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4452,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1813,Z5760,Z1813,Z1813⟩,⟨Z2681,Z6735,Z2681,Z2681⟩,⟨Z3454,Z7422,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3719,Z7795,(R u1 Z101 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z4920,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u104 Z2007 104),Z6051,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2965,Z6900,Z2965,Z2965⟩⟩,⟨⟨Z300,Z3884,Z300,Z300⟩,⟨(R Z1337 u92 92),Z5157,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R u108 Z2286 108),(R Z6232 u82 82),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R u63 Z3127 63),Z7058,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4262 u22 22) u86 86),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u96 Z1539 96),(R (R (R Z5394 u22 22) u86 86) u120 120),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u113 Z2534 113),Z6560,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3267 63),(R Z7219 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z703,Z4616,Z703,Z703⟩,⟨(R u108 (R u104 Z1849 104) 108),Z5806,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R u113 Z2731 113),(R Z6755 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3503,Z7587,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z148,Z3764,Z148,Z148⟩,⟨(R Z1153 u24 24),(R Z4962 u87 87),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2104 u42 42),Z6099,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3002,Z6937,Z3002,Z3002⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4038 u72 72) u120 120),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R (R Z1388 u92 92) u95 95),(R (R (R Z5315 u22 22) u86 86) u87 87),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨(R u46 Z2350 46),Z6292,(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨Z3182,(R Z7107 u92 92),Z3182,Z3182⟩⟩,⟨⟨Z562,(R (R Z4294 u22 22) u86 86),Z562,Z562⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5418 u87 87),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2551 49),Z6607,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3325,(R Z7246 u82 82),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z735 15),Z4720,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1885,Z5868,Z1885,Z1885⟩,⟨(R Z2777 u22 22),(R Z6806 u92 92),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3572,(R Z7641 u92 92),Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3585,(R Z7649 u92 92),(R u1 Z5 1)⟩,⟨(R u79 Z744 79),(R Z4733 u72 72),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1896,Z5874,Z1896,Z1896⟩,⟨(R Z2800 u120 120),Z6816,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R Z164 u20 20),Z3773,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1247,Z4974,Z1247,Z1247⟩,⟨(R u106 Z2112 106),Z6108,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u106 Z3008 106),(R Z6971 u92 92),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u1 Z411 1),Z4052,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1397,(R (R (R Z5322 u22 22) u86 86) u87 87),Z1397,Z1397⟩,⟨(R u46 Z2358 46),Z6339,(R u46 Z2358 46),(R u46 Z2358 46)⟩,⟨(R u46 Z3191 46),(R Z7115 u92 92),(R u46 Z3191 46),(R u46 Z3191 46)⟩⟩,⟨⟨Z576,(R (R Z4300 u22 22) u86 86),Z576,Z576⟩,⟨(R Z1733 u42 42),(R Z5465 u87 87),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2573 113),Z6627,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3345,(R Z7256 u82 82),Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3641,Z7688,(R u65 Z29 65)⟩,⟨(R u96 (R u79 Z787 79) 96),(R (R (R Z4790 u22 22) u72 72) u86 86),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1931,Z5972,Z1931,Z1931⟩,⟨(R (R Z2855 u87 87) u120 120),Z6839,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩⟩,⟨⟨(R u65 Z221 65),Z3829,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1289,Z5052,Z1289,Z1289⟩,⟨(R (R u106 Z2187 106) u110 110),Z6161,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u127 Z3061 127),Z7003,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z455,(R (R Z4126 u22 22) u86 86),Z455,Z455⟩,⟨Z1479,(R (R Z5344 u22 22) u86 86),Z1479,Z1479⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6453 u92 92),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R Z3227 u110 110),Z7142,(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4348 u87 87),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1783,Z5561,Z1783,Z1783⟩,⟨(R u113 Z2634 113),(R Z6719 u92 92),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3412,(R Z7320 u92 92),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3683,Z7746,(R u65 Z62 65)⟩,⟨(R Z889 u22 22),(R Z4893 u72 72),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u104 Z1966 104),Z6020,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2935,Z6881,Z2935,Z2935⟩⟩,⟨⟨(R Z271 u22 22),Z3864,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1305,(R Z5097 u87 87),Z1305,Z1305⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z6200 u82 82),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3099,(R (R Z7041 u82 82) u92 92),Z3099,Z3099⟩⟩,⟨⟨(R u106 Z498 106),(R Z4180 u120 120),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1519,(R (R Z5380 u22 22) u86 86),Z1519,Z1519⟩,⟨(R u49 Z2522 49),Z6500,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3251 127),(R Z7186 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z676,Z4496,Z676,Z676⟩,⟨Z1821,Z5775,Z1821,Z1821⟩,⟨(R Z2694 u120 120),Z6740,(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3465,Z7444,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3745,Z7817,(R u65 Z116 65)⟩,⟨Z1038,(R (R Z4942 u22 22) u86 86),Z1038,Z1038⟩,⟨(R u104 Z2057 104),Z6063,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨Z2983,(R Z6907 u82 82),Z2983,Z2983⟩⟩,⟨⟨(R u15 Z315 15),(R (R (R Z3986 u22 22) u72 72) u86 86),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1343,Z5178,Z1343,Z1343⟩,⟨(R u46 Z2302 46),Z6255,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨(R u127 Z3151 127),Z7071,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4274 u22 22) u86 86),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5406 u22 22) u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2540 113),Z6568,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3293 127),(R (R Z7227 u82 82) u92 92),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z714,Z4676,Z714,Z714⟩,⟨(R u108 (R u104 Z1855 104) 108),(R Z5825 u120 120),(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨(R u113 Z2743 113),(R Z6763 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3524,Z7602,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3593,(R Z7657 u92 92),(R u1 Z15 1)⟩,⟨(R u79 Z750 79),(R Z4746 u72 72),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1901,Z5922,Z1901,Z1901⟩,⟨(R Z2804 u86 86),(R Z6820 u92 92),(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R u84 Z181 84),Z3797,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1260,Z4978,Z1260,Z1260⟩,⟨Z2125,Z6128,Z2125,Z2125⟩,⟨(R u63 Z3019 63),(R Z6976 u92 92),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u1 Z423 1),Z4076,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R (R Z1415 u20 20) u32 32),(R (R (R Z5326 u22 22) u86 86) u87 87),(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨(R u46 Z2368 46),Z6348,(R u46 Z2368 46),(R u46 Z2368 46)⟩,⟨(R u46 Z3197 46),Z7119,(R u46 Z3197 46),(R u46 Z3197 46)⟩⟩,⟨⟨(R Z587 u44 44),(R (R (R Z4304 u22 22) u86 86) u120 120),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z1737 u42 42),(R Z5484 u87 87),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2595 49),Z6667,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3357,(R Z7264 u82 82),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3647,Z7706,(R u65 Z34 65)⟩,⟨Z811,(R (R (R Z4795 u22 22) u72 72) u86 86),Z811,Z811⟩,⟨(R u46 Z1941 46),(R Z5984 u92 92),(R u46 Z1941 46),(R u46 Z1941 46)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6846,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z232 65),Z3837,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1293,(R (R (R Z5073 u22 22) u86 86) u87 87),Z1293,Z1293⟩,⟨(R Z2210 u44 44),Z6167,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3071,Z7010,Z3071,Z3071⟩⟩,⟨⟨(R Z482 u42 42),Z4136,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1483,(R (R Z5350 u22 22) u86 86),Z1483,Z1483⟩,⟨(R u46 Z2470 46),(R Z6460 u92 92),(R u46 Z2470 46),(R u46 Z2470 46)⟩,⟨(R u63 Z3233 63),Z7149,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4364 u87 87),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1788,Z5643,Z1788,Z1788⟩,⟨Z2647,Z6723,Z2647,Z2647⟩,⟨Z3418,Z7354,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3697,Z7767,(R u65 Z68 65)⟩,⟨(R Z940 u20 20),(R (R Z4905 u22 22) u86 86),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1989,Z6028,Z1989,Z1989⟩,⟨(R u113 Z2947 113),(R Z6889 u92 92),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z291,Z3875,Z291,Z291⟩,⟨Z1313,Z5111,Z1313,Z1313⟩,⟨(R u108 (R u106 Z2279 106) 108),(R Z6212 u82 82),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨(R u108 Z3109 108),(R Z7045 u82 82),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z502,(R (R (R Z4254 u22 22) u86 86) u87 87),Z502,Z502⟩,⟨(R u96 Z1527 96),(R (R Z5386 u22 22) u86 86),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u113 Z2527 113),Z6535,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3257 127),(R Z7199 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u46 Z686 46),Z4572,(R u46 Z686 46),(R u46 Z686 46)⟩,⟨(R (R Z1839 u40 40) u44 44),Z5784,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u49 Z2707 49),Z6747,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3491,Z7458,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3756,Z7852,(R u65 Z127 65)⟩,⟨(R (R Z1070 u86 86) u87 87),(R (R Z4947 u22 22) u86 86),(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨(R u104 (R Z2078 u72 72) 104),Z6071,(R u104 (R Z2078 u72 72) 104),(R u104 (R Z2078 u72 72) 104)⟩,⟨(R Z2990 u42 42),(R Z6914 u82 82),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4012 u72 72),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1361,Z5185,Z1361,Z1361⟩,⟨Z2339,Z6271,Z2339,Z2339⟩,⟨(R u127 Z3162 127),(R Z7095 u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4278 u22 22) u86 86),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u96 (R u88 Z1652 88) 96),(R (R Z5411 u22 22) u86 86),(R u96 (R u88 Z1652 88) 96),(R u96 (R u88 Z1652 88) 96)⟩,⟨(R u49 Z2544 49),Z6580,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 (R u96 Z3300 96) 127),(R (R Z7232 u82 82) u92 92),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨(R Z721 u110 110),Z4692,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u108 Z1859 108),Z5853,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2753,(R Z6781 u92 92),Z2753,Z2753⟩,⟨Z3540,Z7622,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3602,(R Z7664 u92 92),(R u65 Z21 65)⟩,⟨Z758,(R Z4763 u72 72),Z758,Z758⟩,⟨Z1918,Z5957,Z1918,Z1918⟩,⟨(R u63 Z2811 63),(R Z6827 u92 92),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z194,Z3813,Z194,Z194⟩,⟨Z1273,Z5024,Z1273,Z1273⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6135,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u63 Z3030 63),Z6986,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4100,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1447,(R (R Z5332 u22 22) u86 86),Z1447,Z1447⟩,⟨(R u46 (R Z2373 u42 42) 46),Z6416,(R u46 (R Z2373 u42 42) 46),(R u46 (R Z2373 u42 42) 46)⟩,⟨Z3212,Z7126,Z3212,Z3212⟩⟩,⟨⟨(R u108 Z595 108),(R (R Z4308 u22 22) u86 86),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u106 Z1756 106),Z5542,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2609 49),Z6703,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3376,(R Z7271 u82 82),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3654,Z7722,(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4805 u72 72) u87 87),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z1951 104),Z5992,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2912,Z6854,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z239 65),Z3848,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1297,(R (R Z5082 u22 22) u86 86),Z1297,Z1297⟩,⟨(R u108 Z2218 108),(R Z6176 u82 82),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3082,Z7024,Z3082,Z3082⟩⟩,⟨⟨Z486,Z4154,Z486,Z486⟩,⟨(R Z1495 u95 95),(R (R Z5359 u22 22) u86 86),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u49 Z2509 49),(R Z6472 u92 92),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3238 63),Z7161,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4404,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1808,Z5667,Z1808,Z1808⟩,⟨Z2668,Z6730,Z2668,Z2668⟩,⟨Z3436,Z7386,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3704,Z7785,(R u1 Z89 1)⟩,⟨(R u84 Z952 84),Z4916,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z2002 u40 40),(R Z6036 u82 82),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2956 113),Z6895,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z297 u72 72) u86 86),Z3881,(R (R Z297 u72 72) u86 86),(R (R Z297 u72 72) u86 86)⟩,⟨Z1333,Z5152,Z1333,Z1333⟩,⟨(R u108 (R u106 Z2283 106) 108),(R Z6227 u82 82),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨Z3124,(R Z7052 u82 82),Z3124,Z3124⟩⟩,⟨⟨Z506,(R (R Z4258 u22 22) u86 86),Z506,Z506⟩,⟨Z1533,(R (R Z5391 u22 22) u86 86),Z1533,Z1533⟩,⟨(R u113 Z2531 113),Z6547,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3264,(R Z7216 u82 82),Z3264,Z3264⟩⟩,⟨⟨(R u46 Z691 46),Z4584,(R u46 Z691 46),(R u46 Z691 46)⟩,⟨(R u108 Z1846 108),Z5791,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u49 Z2719 49),(R (R Z6752 u82 82) u92 92),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3498,(R Z7575 u92 92),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z139,Z3761,Z139,Z139⟩,⟨(R Z1075 u87 87),(R (R Z4951 u22 22) u86 86),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R (R u104 (R Z2082 u72 72) 104) u120 120),Z6092,(R (R u104 (R Z2082 u72 72) 104) u120 120),(R (R u104 (R Z2082 u72 72) 104) u120 120)⟩,⟨Z2995,Z6930,Z2995,Z2995⟩⟩,⟨⟨Z364,(R Z4032 u72 72),Z364,Z364⟩,⟨Z1382,Z5192,Z1382,Z1382⟩,⟨(R Z2344 u110 110),Z6287,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3166 127),Z7104,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4284 u22 22) u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5415 u22 22) u86 86) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2548 49),Z6596,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3321,(R Z7238 u82 82),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z728 15),Z4708,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1871,Z5864,Z1871,Z1871⟩,⟨Z2767,Z6790,Z2767,Z2767⟩,⟨Z3557,(R Z7634 u92 92),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3633,(R Z7677 u92 92),(R u65 Z25 65)⟩,⟨(R u15 Z763 15),(R (R (R Z4785 u22 22) u72 72) u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1923,(R Z5963 u82 82),Z1923,Z1923⟩,⟨(R u63 Z2824 63),Z6831,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u1 Z206 1),Z3823,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1285,Z5046,Z1285,Z1285⟩,⟨(R u108 (R u106 Z2176 106) 108),Z6147,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u127 Z3049 127),Z6993,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4112 u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1465,(R (R (R Z5337 u22 22) u86 86) u120 120),Z1465,Z1465⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6445,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3221,Z7134,Z3221,Z3221⟩⟩,⟨⟨(R u108 Z606 108),(R Z4324 u87 87),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1770,Z5554,Z1770,Z1770⟩,⟨(R u113 Z2623 113),Z6711,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3394,(R Z7290 u82 82),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3666,Z7738,(R u1 Z42 1)⟩,⟨(R (R Z885 u20 20) u22 22),(R Z4864 u72 72),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z1957,Z6000,Z1957,Z1957⟩,⟨(R u49 Z2927 49),Z6861,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z256,Z3860,Z256,Z256⟩,⟨Z1301,(R (R Z5086 u22 22) u86 86),Z1301,Z1301⟩,⟨Z2235,(R (R Z6188 u82 82) u92 92),Z2235,Z2235⟩,⟨(R Z3094 u44 44),Z7035,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u106 Z492 106),Z4169,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1500,(R (R Z5376 u22 22) u86 86),Z1500,Z1500⟩,⟨(R u49 Z2515 49),(R Z6491 u92 92),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3247 63),Z7172,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4456,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1814,Z5762,Z1814,Z1814⟩,⟨(R u84 Z2682 84),(R Z6736 u92 92),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3456,(R Z7424 u92 92),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3721,Z7796,(R u1 Z103 1)⟩,⟨(R u84 Z1006 84),(R (R (R Z4937 u22 22) u86 86) u87 87),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u104 Z2009 104),Z6052,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2966,(R Z6902 u82 82),Z2966,Z2966⟩⟩,⟨⟨(R u15 Z302 15),Z3885,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R (R Z1338 u82 82) u92 92),Z5159,(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨(R u108 Z2287 108),Z6236,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u63 Z3128 63),Z7066,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4264 u22 22) u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u96 Z1542 96),(R (R Z5395 u22 22) u86 86),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u113 Z2535 113),Z6561,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3269 63),(R Z7221 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z705,Z4628,Z705,Z705⟩,⟨(R u104 Z1850 104),Z5807,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2732 113),(R Z6756 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3505,Z7588,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z150,Z3765,Z150,Z150⟩,⟨(R Z1154 u24 24),(R Z4964 u87 87),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2105 u42 42),Z6100,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u106 Z3003 106),(R Z6959 u92 92),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4040 u72 72) u120 120),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R (R Z1389 u92 92) u95 95),(R (R (R Z5317 u22 22) u86 86) u87 87),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R u46 Z2351 46),Z6311,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R u46 Z3183 46),(R Z7108 u92 92),(R u46 Z3183 46),(R u46 Z3183 46)⟩⟩,⟨⟨Z565,(R (R Z4296 u22 22) u86 86),Z565,Z565⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5422 u87 87),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2568 113),Z6608,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3326,(R Z7247 u82 82),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z737 15),(R Z4724 u120 120),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1886,(R Z5869 u120 120),Z1886,Z1886⟩,⟨(R Z2778 u22 22),Z6808,(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3575,(R Z7642 u92 92),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3587,(R Z7650 u92 92),(R u1 Z8 1)⟩,⟨(R u79 Z746 79),(R (R (R Z4735 u22 22) u72 72) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1897,Z5882,Z1897,Z1897⟩,⟨(R (R Z2801 u86 86) u120 120),Z6817,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩⟩,⟨⟨(R Z165 u20 20),Z3774,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1248,Z4975,Z1248,Z1248⟩,⟨(R u106 Z2113 106),Z6112,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u106 Z3010 106),(R Z6972 u92 92),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4058 u22 22) u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1398,(R (R (R Z5323 u22 22) u86 86) u87 87),Z1398,Z1398⟩,⟨(R u46 Z2362 46),Z6340,(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨(R u46 Z3194 46),(R Z7116 u92 92),(R u46 Z3194 46),(R u46 Z3194 46)⟩⟩,⟨⟨Z577,(R (R (R Z4301 u22 22) u86 86) u120 120),Z577,Z577⟩,⟨(R Z1734 u42 42),(R Z5468 u87 87),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2575 113),Z6628,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3352,(R Z7259 u82 82),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3642,Z7694,(R u65 Z30 65)⟩,⟨(R u79 Z788 79),(R (R (R Z4791 u22 22) u72 72) u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u46 Z1932 46),Z5979,(R u46 Z1932 46),(R u46 Z1932 46)⟩,⟨Z2860,Z6840,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z225 65),Z3830,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1290,Z5053,Z1290,Z1290⟩,⟨Z2189,Z6163,Z2189,Z2189⟩,⟨(R u127 Z3062 127),Z7006,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z459,(R (R Z4127 u22 22) u86 86),Z459,Z459⟩,⟨Z1480,(R (R Z5346 u22 22) u86 86),Z1480,Z1480⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6455 u92 92),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R Z3228 u110 110),Z7143,(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4352 u87 87),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1785,Z5577,Z1785,Z1785⟩,⟨(R u113 Z2635 113),Z6720,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3413,Z7321,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3684,Z7756,(R u65 Z63 65)⟩,⟨Z917,(R Z4894 u72 72),Z917,Z917⟩,⟨Z1969,Z6023,Z1969,Z1969⟩,⟨(R u113 Z2940 113),Z6882,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z272 u22 22),Z3866,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1306,Z5106,Z1306,Z1306⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z6203 u82 82),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u108 Z3100 108),(R Z7042 u82 82),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z499,Z4184,Z499,Z499⟩,⟨(R (R Z1522 u22 22) u32 32),(R (R Z5381 u22 22) u86 86),(R (R Z1522 u22 22) u32 32),(R (R Z1522 u22 22) u32 32)⟩,⟨(R u49 Z2524 49),Z6512,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3253 127),(R Z7189 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u46 Z678 46),Z4500,(R u46 Z678 46),(R u46 Z678 46)⟩,⟨Z1822,Z5779,Z1822,Z1822⟩,⟨Z2700,Z6742,Z2700,Z2700⟩,⟨Z3467,Z7450,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3746,Z7840,(R u65 Z117 65)⟩,⟨(R Z1044 u22 22),(R (R Z4943 u22 22) u86 86),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u104 Z2058 104),Z6064,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R Z2986 u42 42),(R Z6908 u82 82),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u15 Z317 15),(R (R (R Z3988 u22 22) u72 72) u86 86),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1349,(R Z5180 u120 120),Z1349,Z1349⟩,⟨(R u46 Z2303 46),Z6256,(R u46 Z2303 46),(R u46 Z2303 46)⟩,⟨(R u127 Z3152 127),Z7072,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4275 u22 22) u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5408 u22 22) u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2541,Z6571,Z2541,Z2541⟩,⟨(R u127 (R u96 Z3294 96) 127),(R (R Z7228 u82 82) u92 92),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨Z718,Z4680,Z718,Z718⟩,⟨(R u104 Z1856 104),Z5827,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u113 Z2744 113),Z6769,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3525,Z7603,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3594,(R Z7658 u92 92),(R u1 Z18 1)⟩,⟨(R u79 Z751 79),(R Z4747 u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1905,Z5930,Z1905,Z1905⟩,⟨(R (R Z2805 u86 86) u120 120),(R Z6821 u92 92),(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩⟩,⟨⟨(R u84 Z183 84),Z3799,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1262,(R Z4988 u120 120),Z1262,Z1262⟩,⟨Z2135,Z6129,Z2135,Z2135⟩,⟨(R u63 Z3023 63),(R Z6979 u92 92),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u1 Z424 1),Z4084,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R (R Z1416 u20 20) u32 32),(R (R Z5327 u22 22) u86 86),(R (R Z1416 u20 20) u32 32),(R (R Z1416 u20 20) u32 32)⟩,⟨(R u46 (R Z2369 u42 42) 46),(R Z6404 u92 92),(R u46 (R Z2369 u42 42) 46),(R u46 (R Z2369 u42 42) 46)⟩,⟨Z3199,Z7120,Z3199,Z3199⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4305 u22 22) u86 86),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u106 Z1749 106),(R Z5486 u87 87),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2596 49),Z6668,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3359,(R Z7266 u82 82),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z35,Z3649,Z7709,Z35⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R (R (R Z4796 u22 22) u72 72) u86 86) u120 120),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u46 Z1942 46),Z5988,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6847,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z233 65),Z3842,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1294,(R (R Z5074 u22 22) u86 86),Z1294,Z1294⟩,⟨(R Z2212 u44 44),Z6168,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3073,Z7013,Z3073,Z3073⟩⟩,⟨⟨(R Z483 u42 42),Z4140,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1491,(R (R Z5351 u22 22) u86 86),Z1491,Z1491⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6463 u92 92),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 Z3234 63),Z7150,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4368 u87 87),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1789,Z5649,Z1789,Z1789⟩,⟨Z2652,Z6725,Z2652,Z2652⟩,⟨Z3420,Z7359,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3699,Z7768,(R u65 Z70 65)⟩,⟨(R Z941 u20 20),Z4907,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1990,Z6031,Z1990,Z1990⟩,⟨(R u113 Z2952 113),Z6890,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z3876,(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨Z1320,(R Z5112 u120 120),Z1320,Z1320⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z6223 u82 82),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u108 Z3111 108),(R Z7047 u82 82),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u106 Z503 106),(R (R (R Z4255 u22 22) u86 86) u87 87),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u96 Z1529 96),(R (R (R Z5387 u22 22) u86 86) u120 120),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u113 Z2528 113),Z6536,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3258 127),(R Z7200 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z688,Z4576,Z688,Z688⟩,⟨(R (R Z1843 u40 40) u44 44),Z5785,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u49 Z2712 49),(R Z6748 u82 82),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3493,(R Z7567 u92 92),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3758,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1071 u86 86) u87 87),(R (R Z4948 u22 22) u86 86),(R (R Z1071 u86 86) u87 87),(R (R Z1071 u86 86) u87 87)⟩,⟨(R (R u104 (R Z2079 u72 72) 104) u120 120),Z6079,(R (R u104 (R Z2079 u72 72) 104) u120 120),(R (R u104 (R Z2079 u72 72) 104) u120 120)⟩,⟨(R Z2991 u42 42),(R Z6915 u82 82),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4016 u72 72),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1364,(R Z5187 u120 120),Z1364,Z1364⟩,⟨Z2341,Z6272,Z2341,Z2341⟩,⟨(R u127 Z3163 127),Z7096,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4279 u22 22) u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u96 (R (R Z1655 u92 92) u95 95) 96),(R (R (R Z5412 u22 22) u86 86) u120 120),(R u96 (R (R Z1655 u92 92) u95 95) 96),(R u96 (R (R Z1655 u92 92) u95 95) 96)⟩,⟨(R u49 Z2545 49),Z6591,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3317,(R (R Z7235 u82 82) u92 92),Z3317,Z3317⟩⟩,⟨⟨(R Z722 u110 110),Z4696,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1860,Z5855,Z1860,Z1860⟩,⟨Z2755,Z6783,Z2755,Z2755⟩,⟨Z3542,Z7631,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3613,(R Z7665 u92 92),(R u65 Z22 65)⟩,⟨(R u15 Z759 15),(R Z4764 u72 72),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1919,Z5959,Z1919,Z1919⟩,⟨(R u63 Z2814 63),(R Z6828 u92 92),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z199 1),Z3814,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1274,Z5028,Z1274,Z1274⟩,⟨(R u106 Z2170 106),Z6136,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u63 Z3031 63),Z6989,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4104,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1452,(R (R Z5334 u22 22) u86 86),Z1452,Z1452⟩,⟨(R u46 (R Z2374 u42 42) 46),Z6428,(R u46 (R Z2374 u42 42) 46),(R u46 (R Z2374 u42 42) 46)⟩,⟨Z3214,Z7127,Z3214,Z3214⟩⟩,⟨⟨(R u108 Z600 108),(R (R Z4310 u22 22) u86 86),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u106 Z1758 106),Z5543,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u49 Z2610 49),Z6704,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3378,(R Z7280 u82 82),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3658,Z7730,(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4811 u72 72) u87 87),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z1953 104),Z5995,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u49 Z2920 49),Z6855,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z244,Z3849,Z244,Z244⟩,⟨Z1298,(R (R Z5083 u22 22) u86 86),Z1298,Z1298⟩,⟨(R u108 Z2219 108),(R Z6181 u82 82),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3086,Z7025,Z3086,Z3086⟩⟩,⟨⟨Z488,Z4156,Z488,Z488⟩,⟨(R Z1496 u95 95),(R (R (R Z5360 u22 22) u86 86) u120 120),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u49 Z2510 49),(R Z6483 u92 92),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3241 63),Z7162,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4408,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1809,Z5756,Z1809,Z1809⟩,⟨(R Z2670 u20 20),(R Z6731 u82 82),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3437,(R Z7411 u92 92),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3706,Z7786,(R u1 Z91 1)⟩,⟨(R Z969 u87 87),Z4917,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u104 Z2004 104),Z6040,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2958 113),Z6898,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z298 u86 86),Z3882,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R (R Z1335 u82 82) u92 92),Z5153,(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z6228 u82 82),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u63 Z3125 63),(R Z7056 u92 92),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z512,(R (R Z4259 u22 22) u86 86),Z512,Z512⟩,⟨Z1536,(R (R Z5392 u22 22) u86 86),Z1536,Z1536⟩,⟨(R u113 Z2532 113),Z6548,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3265 63),(R Z7217 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z692,Z4588,Z692,Z692⟩,⟨Z1847,Z5802,Z1847,Z1847⟩,⟨Z2724,(R Z6753 u82 82),Z2724,Z2724⟩,⟨Z3500,(R Z7576 u92 92),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z141,Z3762,Z141,Z141⟩,⟨Z1141,(R Z4952 u87 87),Z1141,Z1141⟩,⟨Z2083,Z6093,Z2083,Z2083⟩,⟨(R u106 Z2997 106),(R Z6934 u92 92),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4034 u72 72),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1383,(R (R (R Z5313 u22 22) u86 86) u87 87),Z1383,Z1383⟩,⟨(R Z2345 u110 110),Z6288,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3175,Z7105,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4290 u22 22) u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5416 u22 22) u86 86) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2549 49),Z6599,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3323,(R Z7240 u82 82),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z731 15),(R Z4712 u120 120),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1873,(R Z5866 u120 120),Z1873,Z1873⟩,⟨Z2774,Z6791,Z2774,Z2774⟩,⟨Z3559,(R Z7635 u92 92),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3635,(R Z7685 u92 92),(R u65 Z26 65)⟩,⟨(R u15 Z765 15),(R (R (R Z4786 u22 22) u72 72) u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1924,(R Z5964 u82 82),Z1924,Z1924⟩,⟨(R u63 Z2826 63),Z6836,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z211 1),Z3826,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1286,Z5047,Z1286,Z1286⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6148,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u127 Z3051 127),Z6998,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4116,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1470,(R (R Z5338 u22 22) u86 86),Z1470,Z1470⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6447,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3224 u110 110),Z7135,(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u108 Z609 108),(R Z4332 u87 87),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1772,Z5555,Z1772,Z1772⟩,⟨(R u113 Z2624 113),Z6712,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3395,(R Z7291 u82 82),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3668,Z7739,(R u1 Z43 1)⟩,⟨(R (R Z886 u20 20) u22 22),(R Z4866 u72 72),(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨Z1960,Z6007,Z1960,Z1960⟩,⟨(R u49 Z2929 49),Z6862,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z262,Z3861,Z262,Z262⟩,⟨Z1302,(R (R Z5087 u22 22) u86 86),Z1302,Z1302⟩,⟨Z2241,(R Z6195 u82 82),Z2241,Z2241⟩,⟨(R Z3095 u44 44),Z7036,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u106 Z495 106),Z4172,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1506,(R (R Z5377 u22 22) u86 86),Z1506,Z1506⟩,⟨(R u49 Z2517 49),(R Z6492 u92 92),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3248 127),(R Z7175 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4458 u120 120),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1815,Z5763,Z1815,Z1815⟩,⟨(R u84 Z2683 84),Z6737,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3460,(R Z7432 u92 92),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3722,Z7805,(R u1 Z104 1)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R (R Z4938 u22 22) u86 86),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u104 Z2010 104),(R Z6055 u92 92),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2972,(R Z6904 u82 82),Z2972,Z2972⟩⟩,⟨⟨(R u15 Z308 15),Z3886,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1339 u82 82),Z5164,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R u108 Z2293 108),Z6244,(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨(R u63 Z3137 63),Z7067,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4266 u22 22) u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1545,(R (R Z5403 u22 22) u86 86),Z1545,Z1545⟩,⟨(R u113 Z2536 113),Z6563,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3270 63),(R Z7224 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z708,Z4636,Z708,Z708⟩,⟨(R u104 Z1851 104),Z5810,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2733 113),(R Z6758 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3506,Z7594,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z152,Z3767,Z152,Z152⟩,⟨Z1235,Z4967,Z1235,Z1235⟩,⟨(R Z2107 u42 42),(R Z6103 u82 82),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3004,Z6960,Z3004,Z3004⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4042 u72 72),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R (R Z1390 u92 92) u95 95),(R (R (R Z5318 u22 22) u86 86) u87 87),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R u46 Z2352 46),Z6312,(R u46 Z2352 46),(R u46 Z2352 46)⟩,⟨(R u46 Z3185 46),(R Z7109 u92 92),(R u46 Z3185 46),(R u46 Z3185 46)⟩⟩,⟨⟨Z567,(R (R Z4297 u22 22) u86 86),Z567,Z567⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5427 u87 87),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2569 113),Z6619,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3327,(R Z7248 u82 82),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z741 15),(R Z4726 u120 120),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1892,(R Z5870 u120 120),Z1892,Z1892⟩,⟨(R Z2779 u22 22),Z6809,(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3578,(R Z7643 u92 92),Z3578,Z3578⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34712 ok34712)
