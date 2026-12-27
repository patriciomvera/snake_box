import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s37996 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522875) (lf 6936642381429482881036) (lf 90117)) (node (lf 100617059377319) (lf 954848888546885656) (lf 846770194608521258) (lf 100617059377319)) (node (lf 15839346884) (lf 9298167921729048674362) (lf 15839346884) (lf 15839346884)) (node (lf 1135039063399416036) (lf 105014769713194) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1138699) (lf 3178861) (lf 1098955282677628940) (lf 1138699)) (node (lf 7315365901) (lf 7822176177757792567324) (lf 129756868476976) (lf 7315365901)) (node (lf 134704738771141) (lf 9150566962934502342742) (lf 134704738771141) (lf 134704738771141)) (node (lf 16712114405) (lf 118760075132988) (lf 16712114405) (lf 16712114405))) (node (node (lf 46731190542357) (lf 878301993364799516) (lf 8560235087493820203028) (lf 46731190542357)) (node (lf 16443023509) (lf 9150368779262130241576) (lf 8707809066472044118084) (lf 16443023509)) (node (lf 12839366271999406669852) (lf 1004400582834143244) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 68727329366109) (lf 129757338239056) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 846764701413228692) (lf 981891933633462330) (lf 891802891542118436) (lf 846764701413228692)) (node (lf 1564847) (lf 8855301942174068244526) (lf 1564847) (lf 1564847)) (node (lf 15369543845) (lf 105014366699556) (lf 15369543845) (lf 15369543845)) (node (lf 17249018049) (lf 8560027915313891016712) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1204363) (lf 3457353) (lf 8560027917512914272268) (lf 1204363)) (node (lf 57727112241161) (lf 864786790262095896) (lf 1044928579018391594) (lf 57727112241161)) (node (lf 1071978770998051014) (lf 8855401031261475225664) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 62129722695761) (lf 107758515421232) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10537246859) (lf 3375481) (lf 972867689397911572) (lf 10537246859)) (node (lf 1071961176664260774) (lf 7084369465202851627036) (lf 8707755013380910923826) (lf 1071961176664260774)) (node (lf 135804250415315) (lf 105015306608690) (lf 135804250415315) (lf 135804250415315)) (node (lf 16712130743) (lf 1004418178778546244) (lf 16712130743) (lf 16712130743))) (node (node (lf 1677910023) (lf 1134996726765027356) (lf 6936741473815424745508) (lf 1677910023)) (node (lf 2039977) (lf 7600923341861002149928) (lf 1044953874094161990) (lf 2039977)) (node (lf 106390194929471084095471648) (lf 1044912086343999500) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1153060609606975676) (lf 14967046236) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1319055) (lf 1008911880586788928) (lf 1062968270321975332) (lf 1319055)) (node (lf 1663171) (lf 9150548926545760272430) (lf 1663171) (lf 1663171)) (node (lf 15503777959) (lf 945860936114782244) (lf 15503777959) (lf 15503777959)) (node (lf 3227925) (lf 801715503818473480) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4630814725) (lf 3277139) (lf 846753699786522636) (lf 4630814725)) (node (lf 1044928033423917192) (lf 963875879145439256) (lf 118759872757808) (lf 1044928033423917192)) (node (lf 102158438020456222074355730) (lf 8855392031758801862734) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 140753663541480) (lf 127556167467056) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1695887) (lf 3359103) (lf 882786895388868628) (lf 1695887)) (node (lf 32439284424723) (lf 8855301932278463594524) (lf 8707746011679214305340) (lf 32439284424723)) (node (lf 1117015867454570708) (lf 1004393985495842824) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 136905775456473) (lf 1004413780866187334) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1269787) (lf 819750800632234030) (lf 945846087204601892) (lf 1269787)) (node (lf 9224227824150620029082) (lf 8855392010868080934952) (lf 1099008059235991632) (lf 9224227824150620029082)) (node (lf 1876131) (lf 1004400583371014164) (lf 1876131) (lf 1876131)) (node (lf 2105591) (lf 1062977068226936936) (lf 2105591) (lf 2105591))) (node (node (lf 6509830173) (lf 1117005968225271886) (lf 7231970444888118886438) (lf 6509830173)) (node (lf 8486466157489704943750) (lf 7896071254737473241142) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835899561) (lf 1098968476817285156) (lf 136904835899561) (lf 136904835899561)) (node (lf 3522847) (lf 9002812823478508863496) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208302727) (lf 3277149) (lf 7453331359479384997900) (lf 11208302727)) (node (lf 7315267627) (lf 1117009263874179096) (lf 108857825738800) (lf 7315267627)) (node (lf 51132995625029) (lf 9298239990318203011150) (lf 51132995625029) (lf 51132995625029)) (node (lf 9224480056519836713138) (lf 118760075051058) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5570207763) (lf 113262784528408) (lf 8560136008302017871892) (lf 5570207763)) (node (lf 1466517) (lf 8265123215508996046876) (lf 8707908141265799938108) (lf 1466517)) (node (lf 1126021967331868874) (lf 1044909887320743944) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 8389615707) (lf 1004418179181199434) (lf 8389615707) (lf 8389615707))) (node (node (lf 1286173) (lf 1116988376039227438) (lf 7305757420083579682852) (lf 1286173)) (node (lf 12685107357) (lf 7600878309163263246382) (lf 12685107357) (lf 12685107357)) (node (lf 7047258149) (lf 122610043224084) (lf 7047258149) (lf 7047258149)) (node (lf 8658067577) (lf 666607514862911496) (lf 8658067577) (lf 8658067577))) (node (node (lf 1466531) (lf 1117012567442522202) (lf 882798990016774186) (lf 1466531)) (node (lf 50033081278475) (lf 7822284280641524072506) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040943819) (lf 1062954526560845862) (lf 16040943819) (lf 16040943819)) (node (lf 3457327) (lf 8560181037701221892104) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 286739) (lf 3440961) (lf 6125057699778824273932) (lf 286739)) (node (lf 127005875364007) (lf 1134992876326060056) (lf 7305793452179133595690) (lf 127005875364007)) (node (lf 129755929673868) (lf 8265069192104676802624) (lf 129755929673868) (lf 129755929673868)) (node (lf 7449731119) (lf 1044928579018416170) (lf 7449731119) (lf 7449731119))) (node (node (lf 5033517067) (lf 3375473) (lf 1062968268711362572) (lf 5033517067)) (node (lf 26941189349415) (lf 8855193845887406506012) (lf 134148203970608) (lf 26941189349415)) (node (lf 1098997070630109380) (lf 9298167937122211463254) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16980549845) (lf 1044957721713770556) (lf 16980549845) (lf 16980549845))) (node (node (lf 10182981046450943836164) (lf 878307490923020316) (lf 1098959680724238356) (lf 10182981046450943836164)) (node (lf 11437512784544503578662) (lf 7600878305864728363048) (lf 1098997069488488516) (lf 11437512784544503578662)) (node (lf 778331) (lf 1004410478438940684) (lf 778331) (lf 778331)) (node (lf 114852675792889672658419804) (lf 118761349439570) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 270363) (lf 1080971125435793466) (lf 8707773020082839044132) (lf 270363)) (node (lf 11806492703664705601568) (lf 8265069182209072152622) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7986815079) (lf 860290893927120932) (lf 7986815079) (lf 7986815079)) (node (lf 9482761497348356702400) (lf 747672310303211528) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 1597587) (lf 3244363) (lf 8560036924712169029644) (lf 1597587)) (node (lf 57727649128457) (lf 1008901980485435416) (lf 9003074050948594499626) (lf 57727649128457)) (node (lf 8781650092016033906830) (lf 8855419045659984740416) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 111225898279995991999184976) (lf 111057050353712) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1155205) (lf 3473785) (lf 9002749779680795328532) (lf 1155205)) (node (lf 3288719401) (lf 7084387479601361141788) (lf 1044932977064804402) (lf 3288719401)) (node (lf 135804250415255) (lf 14497079391) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577781943) (lf 107764958068804) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282159251) (lf 878304193193394216) (lf 765702101975515172) (lf 12282159251)) (node (lf 33539064487979) (lf 8265006128515753967656) (lf 1044946171204337738) (lf 33539064487979)) (node (lf 140752589668512) (lf 1062972117002059788) (lf 140752589668512) (lf 140752589668512)) (node (lf 1056891) (lf 129756868477023) (lf 1056891) (lf 1056891))) (node (node (lf 1269903) (lf 1080969471201927232) (lf 8707908128071660404772) (lf 1269903)) (node (lf 15369674949) (lf 9298140893534214635566) (lf 15369674949) (lf 15369674949)) (node (lf 7047274537) (lf 118758262431780) (lf 7047274537) (lf 7047274537)) (node (lf 3375385) (lf 74772159791112) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13221568645) (lf 3424599) (lf 76971183046668) (lf 13221568645)) (node (lf 7181131819) (lf 1116998268757737496) (lf 1098981670956531760) (lf 7181131819)) (node (lf 133605361361107) (lf 8265105228598277226574) (lf 133605361361107) (lf 133605361361107)) (node (lf 7852679219) (lf 129757338239024) (lf 7852679219) (lf 7852679219))) (node (node (lf 13892706439) (lf 3506559) (lf 118757188304916) (lf 13892706439)) (node (lf 11289920815357025861650) (lf 8043708243428550230044) (lf 8707755018878469062716) (lf 11289920815357025861650)) (node (lf 136354476007638) (lf 882780300131205128) (lf 136354476007638) (lf 136354476007638)) (node (lf 17249018101) (lf 118760544133190) (lf 17249018101) (lf 17249018101))) (node (node (lf 6107127819) (lf 864786796906020910) (lf 1062939679261065252) (lf 6107127819)) (node (lf 4362575931) (lf 8855401018067335692328) (lf 9003056058540317540434) (lf 4362575931)) (node (lf 1892515) (lf 882786897200971796) (lf 1892515) (lf 1892515)) (node (lf 2056439) (lf 1099005860212703327) (lf 2056439) (lf 2056439))) (node (node (lf 1319069) (lf 1008922877850550356) (lf 9002857875967457067046) (lf 1319069)) (node (lf 7047094343) (lf 9150449851752004452406) (lf 7047094343) (lf 7047094343)) (node (lf 1080992019110461608) (lf 122606686961702) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3260709) (lf 846751502910849032) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11208417415) (lf 3408225) (lf 846753701934104588) (lf 11208417415)) (node (lf 4093992973) (lf 1008926169741606936) (lf 1062960569982206000) (lf 4093992973)) (node (lf 46734814781461) (lf 8855401042256591503444) (lf 46734814781461) (lf 46734814781461)) (node (lf 112434676557187077582389332) (lf 1044932977064927282) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 12013707411) (lf 123156241842200) (lf 972885281584218132) (lf 12013707411)) (node (lf 12013838485) (lf 8855446047466539712540) (lf 972886384317087812) (lf 12013838485)) (node (lf 9224371956382669815962) (lf 860268902083624972) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8255135803) (lf 1044946171204460618) (lf 8255135803) (lf 8255135803))) (node (node (lf 51129237020685) (lf 864791194952532022) (lf 972880884611383332) (lf 51129237020685)) (node (lf 16980123837) (lf 9150404811357684154414) (lf 16980123837) (lf 16980123837)) (node (lf 7852564549) (lf 1044940126843371540) (lf 7852564549) (lf 7852564549)) (node (lf 8658034801) (lf 8559955857719852957704) (lf 8658034801) (lf 8658034801))) (node (node (lf 10773348921001831055364) (lf 1117015863829921888) (lf 118758664699946) (lf 10773348921001831055364)) (node (lf 12175328519691862294538) (lf 9150449853951027707962) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 9224444023324234301610) (lf 122606955397162) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3162419) (lf 1062924286098538504) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 6936714439023520940044) (lf 1138821)) (node (lf 8486322021408760414342) (lf 927833887449874456) (lf 8707746001783609655338) (lf 8486322021408760414342)) (node (lf 61028331806791) (lf 7896161332227578953792) (lf 61028331806791) (lf 61028331806791)) (node (lf 16175194287) (lf 1098983323848310826) (lf 16175194287) (lf 16175194287))) (node (node (lf 13624254603) (lf 3506545) (lf 9003074034455920082956) (lf 13624254603)) (node (lf 91277957943850287122169894) (lf 6862972507520915324956) (lf 7231970451485188653106) (lf 91277957943850287122169894)) (node (lf 1098997070629994644) (lf 9298167939321234718810) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 8121147507) (lf 1099000917242314812) (lf 8121147507) (lf 8121147507))) (node (node (lf 14295408787) (lf 981874339434151964) (lf 6272640672762163413028) (lf 14295408787)) (node (lf 12282290327) (lf 9297978760649094119464) (lf 9003056050843736145988) (lf 12282290327)) (node (lf 1827035) (lf 1004413776973873164) (lf 1827035) (lf 1827035)) (node (lf 114852675792886373586534460) (lf 1044950569250971730) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 221207) (lf 1135014320964337722) (lf 1044925280483409956) (lf 221207)) (node (lf 17248559293) (lf 8043735274921919152174) (lf 17248559293) (lf 17248559293)) (node (lf 16040927463) (lf 891817740586237988) (lf 16040927463) (lf 16040927463)) (node (lf 3285391) (lf 765686706665242632) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1409359877) (lf 3359055) (lf 7231889365801174908940) (lf 1409359877)) (node (lf 128104447402149) (lf 864791188308672536) (lf 118759201587248) (lf 128104447402149)) (node (lf 7584096337) (lf 9150593972437638709312) (lf 7584096337) (lf 7584096337)) (node (lf 111225898279995991730552880) (lf 115461539381296) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 3154239499) (lf 3219847) (lf 7748380189865518874644) (lf 3154239499)) (node (lf 62125695688745) (lf 8855274910680699322396) (lf 1044953872751984690) (lf 62125695688745)) (node (lf 8191327264458147414166) (lf 630578720997998600) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528440393833) (lf 1044957722250641476) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14429905047) (lf 1080956277062172707) (lf 8707628904894762926116) (lf 14429905047)) (node (lf 94905178124558541550600218) (lf 7822347321140702724136) (lf 14496268368) (lf 94905178124558541550600218)) (node (lf 876647) (lf 860277698713649172) (lf 876647) (lf 876647)) (node (lf 1007735) (lf 134155385634932) (lf 1007735) (lf 1007735))) (node (node (lf 1564823) (lf 1135012667535654947) (lf 6936741474914936373286) (lf 1564823)) (node (lf 5839118407) (lf 9150666020136072118318) (lf 5839118407) (lf 5839118407)) (node (lf 7584161833) (lf 122606553104420) (lf 7584161833) (lf 7584161833)) (node (lf 3522841) (lf 1044909887320358920) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13221666949) (lf 3391835) (lf 1044912086343614476) (lf 13221666949)) (node (lf 837765199679471754) (lf 981897974504865816) (lf 118760409694256) (lf 837765199679471754)) (node (lf 120410953375891) (lf 8265123242996786741326) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846332147) (lf 1004406082942500914) (lf 16846332147) (lf 16846332147))) (node (node (lf 87970460827784) (lf 107212852920344) (lf 1098959680723877908) (lf 87970460827784)) (node (lf 16308986035) (lf 9298086840443081441308) (lf 103360267681852) (lf 16308986035)) (node (lf 67626206978123) (lf 909801897895477256) (lf 67626206978123) (lf 67626206978123)) (node (lf 141303956185305) (lf 1044943972181205062) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12550643867) (lf 954858784151855150) (lf 801730898994544676) (lf 12550643867)) (node (lf 8389107771) (lf 9150566937645734903848) (lf 1062977069904658536) (lf 8389107771)) (node (lf 1990851) (lf 909808494965243924) (lf 1990851) (lf 1990851)) (node (lf 2023663) (lf 6051162634893771505672) (lf 2023663) (lf 2023663))) (node (node (lf 1843361) (lf 1008923975214694486) (lf 118758396526630) (lf 1843361)) (node (lf 5436383241) (lf 8265096208204882935862) (lf 5436383241) (lf 5436383241)) (node (lf 1925227) (lf 1004410480183771174) (lf 1925227) (lf 1925227)) (node (lf 3211559) (lf 882780299124572168) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1122313) (lf 3514795) (lf 972885281047347212) (lf 1122313)) (node (lf 3288637453) (lf 1080987063388209176) (lf 127550328799280) (lf 3288637453)) (node (lf 64327672045589) (lf 9298140914424935563348) (lf 64327672045589) (lf 64327672045589)) (node (lf 13724936103172250566740) (lf 1099000916571226162) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 12013756563) (lf 136352529055768) (lf 891794096254402580) (lf 12013756563)) (node (lf 1548437) (lf 9298239962830412316700) (lf 118760409792580) (lf 1548437)) (node (lf 68725718605909) (lf 1004392886252634124) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980598971) (lf 1098989367538212938) (lf 16980598971) (lf 16980598971))) (node (node (lf 85837127537679366701088780) (lf 1008913531129298998) (lf 9002857874867945439268) (lf 85837127537679366701088780)) (node (lf 1564735) (lf 7822257252446690033710) (lf 1564735) (lf 1564735)) (node (lf 16443580645) (lf 1062972117538930708) (lf 16443580645) (lf 16443580645)) (node (lf 8657969217) (lf 738665108900970504) (lf 8657969217) (lf 8657969217))) (node (node (lf 1368103) (lf 1117024659922944112) (lf 1098971775351783466) (lf 1368103)) (node (lf 13893197963) (lf 8265069188806141919290) (lf 13893197963) (lf 13893197963)) (node (lf 13429788193594314408036) (lf 882798991828877354) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3359031) (lf 1044953869933412360) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1138823) (lf 3260741) (lf 738667310071709708) (lf 1138823)) (node (lf 22542605918217) (lf 1116985074618007576) (lf 118758664962090) (lf 22542605918217)) (node (lf 100949364644900102929432590) (lf 9150539929242110165056) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040911023) (lf 105015977410608) (lf 16040911023) (lf 16040911023))) (node (node (lf 7453250302387237781643) (lf 3277173) (lf 6936714443421567451156) (lf 7453250302387237781643)) (node (lf 131403384971431) (lf 8264925057125391384604) (lf 882803388868755506) (lf 131403384971431)) (node (lf 12617996332616565440534) (lf 9298240000213807661152) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 7986667575) (lf 1004413780731969604) (lf 7986667575) (lf 7986667575))) (node (node (lf 14295408773) (lf 1080953531236483100) (lf 972868789983297572) (lf 14295408773)) (node (lf 1499305) (lf 8043618178033072422952) (lf 1044943972181082182) (lf 1499305)) (node (lf 53332555735073) (lf 118756651819020) (lf 53332555735073) (lf 53332555735073)) (node (lf 141304224653501) (lf 1098993765584724050) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 778263) (lf 963875879145463872) (lf 8707809048879858073636) (lf 778263)) (node (lf 614467) (lf 9298113871936450363438) (lf 614467) (lf 614467)) (node (lf 16040911047) (lf 909817291058266148) (lf 16040911047) (lf 16040911047)) (node (lf 3244301) (lf 765686708812726280) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483134469) (lf 3260753) (lf 8560054939110678544396) (lf 2483134469)) (node (lf 11342749833) (lf 954865381221548056) (lf 882808885621522480) (lf 11342749833)) (node (lf 102158438020456222141603906) (lf 9298276011418640646208) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1153054011731837160) (lf 14967046192) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 5301985295) (lf 3441021) (lf 765693306687799316) (lf 5301985295)) (node (lf 7583834161) (lf 7822284264148849655836) (lf 7305793462074738245692) (lf 7583834161)) (node (lf 123709622509781) (lf 1004384089891045384) (lf 123709622509781) (lf 123709622509781)) (node (lf 1693419988264583272) (lf 1098986074036666436) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1261025489527685140) (lf 1116985077504344104) (lf 882795691481890852) (lf 1261025489527685140)) (node (lf 138001394393243) (lf 9150512894450206359592) (lf 129749620588624) (lf 138001394393243)) (node (lf 1892581) (lf 1004396185324437524) (lf 1892581) (lf 1892581)) (node (lf 974943) (lf 129757338239068) (lf 974943) (lf 974943))) (node (node (lf 8191210140627507527822) (lf 1008919577168183374) (lf 118758396264486) (lf 8191210140627507527822)) (node (lf 1035945575865442498) (lf 7822257256844736544822) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 132506789404841) (lf 1062954526426628132) (lf 132506789404841) (lf 132506789404841)) (node (lf 3522845) (lf 801715505831755784) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617368583) (lf 3539291) (lf 8560090967907697573900) (lf 2617368583)) (node (lf 8633913991695749628042) (lf 1135020364117164056) (lf 1098986069003108400) (lf 8633913991695749628042)) (node (lf 8929188018558074372242) (lf 8855446074954330406990) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880243) (lf 1004411580500721714) (lf 16577880243) (lf 16577880243))) (node (node (lf 10738581640) (lf 107214866432024) (lf 7453331363877431509012) (lf 10738581640)) (node (lf 133603213598867) (lf 9298113862040845713436) (lf 945859282015502396) (lf 133603213598867)) (node (lf 104576584825607806998102042) (lf 118756383383560) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 9445854497302812360920) (lf 1098987168514957382) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 12550627467) (lf 1008901980485607470) (lf 8560090981101837107236) (lf 12550627467)) (node (lf 68723839311901) (lf 9298167911833444024360) (lf 9003074085033454960744) (lf 68723839311901)) (node (lf 1876069) (lf 945837291984273428) (lf 1876069) (lf 1876069)) (node (lf 1958079) (lf 630578719991365640) (lf 1958079) (lf 1958079))) (node (node (lf 417827) (lf 1008926174237950042) (lf 118758396624934) (lf 417827)) (node (lf 1477237857080344584) (lf 8855446061760190873654) (lf 1477237857080344584) (lf 1477237857080344584)) (node (lf 16040960235) (lf 1004418176765280294) (lf 16040960235) (lf 16040960235)) (node (lf 3391789) (lf 8707745983091911983112) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2751668233) (lf 3260771) (lf 8707754992490189996044) (lf 2751668233)) (node (lf 7315267597) (lf 6420223628153316507676) (lf 1062964968028782640) (lf 7315267597)) (node (lf 119311307530389) (lf 9150666041026793046100) (lf 119311307530389) (lf 119311307530389)) (node (lf 16980549875) (lf 1004411581171810364) (lf 16980549875) (lf 16980549875))) (node (node (lf 1220629) (lf 878294296783290396) (lf 1044916484390387732) (lf 1220629)) (node (lf 2007189) (lf 7822203205952626606120) (lf 1098986069003206724) (lf 2007189)) (node (lf 53332555767837) (lf 765688908842614796) (lf 53332555767837) (lf 53332555767837)) (node (lf 16846250171) (lf 14496292944) (lf 16846250171) (lf 16846250171))) (node (node (lf 85837127663781805736230924) (lf 1135014320695902262) (lf 972885282657959972) (lf 85837127663781805736230924)) (node (lf 516143) (lf 7822284274044454305838) (lf 516143) (lf 516143)) (node (lf 15906676933) (lf 860278799299035172) (lf 15906676933) (lf 15906676933)) (node (lf 17249050849) (lf 738665111048454152) (lf 17249050849) (lf 17249050849))) (node (node (lf 56628540203047) (lf 1135043458626453624) (lf 7453331375972059414570) (lf 56628540203047)) (node (lf 15906463941) (lf 8043744288718243676218) (lf 15906463941) (lf 15906463941)) (node (lf 139104396091621) (lf 1004413778987139114) (lf 139104396091621) (lf 139104396091621)) (node (lf 3359035) (lf 8707908112678497615880) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 155653) (lf 3350935) (lf 972858892767887372) (lf 155653)) (node (lf 96218610196615) (lf 981870486713761816) (lf 8560136020396645777450) (lf 96218610196615)) (node (lf 13557596300) (lf 7822347334334842257472) (lf 13557596300) (lf 13557596300)) (node (lf 1957999) (lf 93464864456746) (lf 1957999) (lf 1957999))) (node (node (lf 5033271307) (lf 3244397) (lf 8560235083095773691916) (lf 5033271307)) (node (lf 11068316686594471133196) (lf 7895963154052764991516) (lf 134154915053616) (lf 11068316686594471133196)) (node (lf 119311307415701) (lf 9298140915524447191126) (lf 119311307415701) (lf 119311307415701)) (node (lf 16712114389) (lf 122610043551804) (lf 16712114389) (lf 16712114389))) (node (node (lf 10182728842672787832836) (lf 837759151358033948) (lf 8707809040083765051412) (lf 10182728842672787832836)) (node (lf 1098981675118133396) (lf 9297942731852075089960) (lf 118760409890884) (lf 1098981675118133396)) (node (lf 12839492374438441811996) (lf 860290892316508172) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 68727329366077) (lf 134153237332048) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 846764701413228684) (lf 1008908582051905594) (lf 972886382169604132) (lf 846764701413228684)) (node (lf 1581121) (lf 9150449847353957941294) (lf 1581121) (lf 1581121)) (node (lf 9003074085041038983332) (lf 122606552743972) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 17248952545) (lf 8707601867903835865096) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1335435) (lf 3539273) (lf 8707601870102859120652) (lf 1335435)) (node (lf 26940786647049) (lf 927837185984806936) (lf 1062942977796309034) (lf 26940786647049)) (node (lf 999912930287337614) (lf 9150548936441364922432) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 62129722695729) (lf 122608700391472) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1155211) (lf 3408249) (lf 738671708923527188) (lf 1155211)) (node (lf 1071961176664260750) (lf 8264961085922410414108) (lf 945853783786258482) (lf 1071961176664260750)) (node (lf 119311441748119) (lf 107764958093380) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577880279) (lf 118760409915460) (lf 16577880279) (lf 16577880279))) (node (node (lf 3691192343) (lf 1135014318951071772) (lf 7231889378995314442276) (lf 3691192343)) (node (lf 16711688361) (lf 7822284270745919422504) (lf 8707908146763358076998) (lf 16711688361)) (node (lf 12987084341976450596896) (lf 1044957718492545036) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 1153060609606910140) (lf 127557845188703) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1564833) (lf 1008913531800387648) (lf 1098997067341004836) (lf 1564833)) (node (lf 1728707) (lf 8265123225404600696878) (lf 1728707) (lf 1728707)) (node (lf 9076870068535266164902) (lf 945846088077295652) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3277077) (lf 846751500763267080) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9463472261) (lf 3293523) (lf 882782497342357516) (lf 9463472261)) (node (lf 1400875) (lf 981890277923356696) (lf 103360267518000) (lf 1400875)) (node (lf 120410953392339) (lf 9150539936938691559502) (lf 120410953392339) (lf 120410953392339)) (node (lf 140753663525096) (lf 127550328922160) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 11745222795) (lf 3383707) (lf 909808493555744788) (lf 11745222795)) (node (lf 63225878470707) (lf 9150449837458353291292) (lf 9002893916859104002108) (lf 63225878470707)) (node (lf 123159866687700) (lf 860280996443275272) (lf 123159866687700) (lf 123159866687700)) (node (lf 16712130793) (lf 122608834707526) (lf 16712130793) (lf 16712130793))) (node (node (lf 1946378259) (lf 878301994572759086) (lf 118758262046756) (lf 1946378259)) (node (lf 9224227824150619963546) (lf 9150539916047970631720) (lf 118761349414994) (lf 9224227824150619963546)) (node (lf 1925351) (lf 846758098034458644) (lf 1925351) (lf 1925351)) (node (lf 2105583) (lf 1062977062656868447) (lf 2105583) (lf 2105583))) (node (node (lf 4362346521) (lf 1117005970372755534) (lf 846767994779959334) (lf 4362346521)) (node (lf 5436399685) (lf 8043645207327418089526) (lf 5436399685) (lf 5436399685)) (node (lf 136905372803241) (lf 1099000915631702052) (lf 136905372803241) (lf 136905372803241)) (node (lf 3178789) (lf 7231970428395444469768) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355786375) (lf 3293533) (lf 846753701128798220) (lf 13355786375)) (node (lf 4093992997) (lf 1135023662652096536) (lf 1044943972181000240) (lf 4093992997)) (node (lf 64327672045651) (lf 9298276019115222040654) (lf 64327672045651) (lf 64327672045651)) (node (lf 2007157) (lf 118759201955890) (lf 2007157) (lf 2007157))) (node (node (lf 5570453523) (lf 117658683621400) (lf 8707709960891962720276) (lf 5570453523)) (node (lf 2007219) (lf 8855419025868775440412) (lf 9003056046445689634876) (lf 2007219)) (node (lf 999919527894007962) (lf 1062924286098661384) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 8389615675) (lf 118760812568650) (lf 8389615675) (lf 8389615675))) (node (node (lf 51129237069845) (lf 1116999921649516590) (lf 7453331372673524531236) (lf 51129237069845)) (node (lf 16980091067) (lf 7822239238048180518958) (lf 16980091067) (lf 16980091067)) (node (lf 7852630117) (lf 105013293318164) (lf 7852630117) (lf 7852630117)) (node (lf 8658067569) (lf 7231790284410349322248) (lf 8658067569) (lf 8658067569))) (node (node (lf 1351717) (lf 1135026965952036954) (lf 891806189405732906) (lf 1351717)) (node (lf 12175328519692063694914) (lf 7896071256936496496698) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040943787) (lf 1062972118746890278) (lf 16040943787) (lf 16040943787)) (node (lf 3506479) (lf 8707754990291166740488) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 548883) (lf 3473729) (lf 6272631652368769122316) (lf 548883)) (node (lf 6715398561535624495238) (lf 783718697226534936) (lf 882798990822244394) (lf 6715398561535624495238)) (node (lf 15839297676) (lf 8855365002464456196160) (lf 15839297676) (lf 15839297676)) (node (lf 16175194347) (lf 1044957720505810986) (lf 16175194347) (lf 16175194347))) (node (node (lf 9597722763) (lf 3441009) (lf 1098997065730392076) (lf 9597722763)) (node (lf 26941189316623) (lf 9150341751067296202780) (lf 1062977062656868400) (lf 26941189316623)) (node (lf 972894631594852500) (lf 9150666042126304673878) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16443547861) (lf 1062954528037240892) (lf 16443547861) (lf 16443547861))) (node (node (lf 10182981046451145187332) (lf 927848736091652124) (lf 8707908119275567382548) (lf 10182981046451145187332)) (node (lf 11437512784544503578646) (lf 8264961092519480180776) (lf 1044942872669552708) (lf 11437512784544503578646)) (node (lf 778327) (lf 891789698409218060) (lf 778327) (lf 778327)) (node (lf 114852675792889672658419772) (lf 122610043732050) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 270359) (lf 1116994973108994106) (lf 945846087204864036) (lf 270359)) (node (lf 96718788228421268288176160) (lf 8855364992568851546158) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7047274567) (lf 882810541331480612) (lf 7047274567) (lf 7047274567)) (node (lf 3162371) (lf 972868788104249352) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7158066364012550996100) (lf 3260747) (lf 8707610877302113878028) (lf 7158066364012550996100)) (node (lf 10920940892388331929608) (lf 1080959575597105176) (lf 846774590507466800) (lf 10920940892388331929608)) (node (lf 6510223439) (lf 9150566950839874437184) (lf 6510223439) (lf 6510223439)) (node (lf 111225898279995991999184944) (lf 12818448432) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 1286285) (lf 3506553) (lf 747678905225494548) (lf 1286285)) (node (lf 4362477615) (lf 7600896313666168111132) (lf 1062947375842721842) (lf 4362477615)) (node (lf 135804116164807) (lf 12818571356) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577650871) (lf 107758515617860) (lf 16577650871) (lf 16577650871))) (node (node (lf 14429642899) (lf 864783498371137576) (lf 972870989006585892) (lf 14429642899)) (node (lf 67624059232307) (lf 8855301938875533361192) (lf 9003074068540780544074) (lf 67624059232307)) (node (lf 1153045214564909216) (lf 1098983321835044876) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 1056887) (lf 129757339123820) (lf 1056887) (lf 1056887))) (node (node (lf 1564827) (lf 1080971125838446656) (lf 9003056033251550101540) (lf 1564827)) (node (lf 14295801989) (lf 8855446057362144362542) (lf 14295801989) (lf 14295801989)) (node (lf 8121032805) (lf 122610043355172) (lf 8121032805) (lf 8121032805)) (node (lf 3408153) (lf 945830694041813000) (lf 3408153) (lf 3408153)))) (node (node (node (lf 10000375941) (lf 3490135) (lf 945832893065068556) (lf 10000375941)) (node (lf 102816082649227) (lf 1135012667535654936) (lf 891820483057057840) (lf 102816082649227)) (node (lf 120410819158163) (lf 8855401038958056620110) (lf 120410819158163) (lf 120410819158163)) (node (lf 8255332403) (lf 134153237332016) (lf 8255332403) (lf 8255332403))) (node (node (lf 13892968591) (lf 3539327) (lf 81370034864148) (lf 13892968591)) (node (lf 12550856883) (lf 8265069172313467502620) (lf 909830484996472892) (lf 12550856883)) (node (lf 136354476007636) (lf 1004410478170505224) (lf 136354476007636) (lf 136354476007636)) (node (lf 136905641238745) (lf 122610043633734) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 6107389979) (lf 878307492130979886) (lf 1098968476816900132) (lf 6107389979)) (node (lf 35738222026781) (lf 9298122875837170237480) (lf 9003074072938827055186) (lf 35738222026781)) (node (lf 1990891) (lf 1004410478975811604) (lf 1990891) (lf 1990891)) (node (lf 2056431) (lf 1099005867393450088) (lf 2056431) (lf 2056431))) (node (node (lf 12953329821) (lf 1080980466318344227) (lf 7748515307749944885286) (lf 12953329821)) (node (lf 5436399625) (lf 9298023804341949300790) (lf 5436399625) (lf 5436399625)) (node (lf 1117020816129425576) (lf 1004400584578973734) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3309861) (lf 8560136001704948105224) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355901063) (lf 3440993) (lf 8560136003903971360780) (lf 13355901063)) (node (lf 7315365931) (lf 1080983764853276696) (lf 115454224498736) (lf 7315365931)) (node (lf 64327135158293) (lf 8265123246295321624660) (lf 64327135158293) (lf 64327135158293)) (node (lf 13724936103172250681444) (lf 1044957721042681906) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14161191059) (lf 123158389325848) (lf 882786896999645204) (lf 14161191059)) (node (lf 16443138213) (lf 9150593952646429409308) (lf 891820484533469252) (lf 16443138213)) (node (lf 53332555817045) (lf 1004384090159480844) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980599027) (lf 1044957722653294666) (lf 16980599027) (lf 16980599027))) (node (node (lf 51131384569877) (lf 878307492667850806) (lf 846766896073637924) (lf 51131384569877)) (node (lf 139101174472861) (lf 9297978763947629002798) (lf 139101174472861) (lf 139101174472861)) (node (lf 7852564517) (lf 1044916484390510612) (lf 7852564517) (lf 7852564517)) (node (lf 8658034785) (lf 8707529810309797806088) (lf 8658034785) (lf 8658034785))) (node (node (lf 11342749829) (lf 1117015865977405536) (lf 93464662769706) (lf 11342749829)) (node (lf 99740291233317385788735498) (lf 9298023806540972556346) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1941613) (lf 860285396771553322) (lf 1941613) (lf 1941613)) (node (lf 3195187) (lf 1098953083654373384) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1204357) (lf 3178821) (lf 7231862344203410636812) (lf 1204357)) (node (lf 8486322024707295297670) (lf 954855485616750616) (lf 891806190077001770) (lf 8486322024707295297670)) (node (lf 61028197556295) (lf 8043735284817523802176) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040943823) (lf 1099000916034355242) (lf 16040943823) (lf 16040943823))) (node (node (lf 11476787339) (lf 3539313) (lf 6272631656766815633428) (lf 11476787339)) (node (lf 91277957943850287122169870) (lf 7084333436405832597532) (lf 846774591849726002) (lf 91277957943850287122169870)) (node (lf 1761367) (lf 9298239996915272777818) (lf 1761367) (lf 1761367)) (node (lf 8121147495) (lf 891820484734795844) (lf 8121147495) (lf 8121147495))) (node (node (lf 10537312389) (lf 981891931620196380) (lf 747687701318516772) (lf 10537312389)) (node (lf 16577388711) (lf 7084387486198430908456) (lf 9003074065242245660740) (lf 16577388711)) (node (lf 1827031) (lf 945832893937762316) (lf 1827031) (lf 1827031)) (node (lf 139105067245805) (lf 1044957723190165586) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 221199) (lf 927848738507571264) (lf 1062939679261327396) (lf 221199)) (node (lf 1153027620231151776) (lf 8265096203806836424750) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16577798375) (lf 891802892548751396) (lf 16577798375) (lf 16577798375)) (node (lf 3293443) (lf 6936741458422261956616) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483101701) (lf 3457359) (lf 7305676342096147333132) (lf 2483101701)) (node (lf 11342766217) (lf 954863182198259736) (lf 97862709297200) (lf 11342766217)) (node (lf 1513271053890756686) (lf 9298167925027583557696) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 111225898279994892218925104) (lf 115455096930352) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 5301723147) (lf 3375485) (lf 9002758786880050085908) (lf 5301723147)) (node (lf 62126769446959) (lf 9150422815860589019164) (lf 1062968271261499442) (lf 62126769446959)) (node (lf 9076798002144061571222) (lf 1004379691844468744) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 70926621122665) (lf 1062957277017636932) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 13745439023113) (lf 1080956280485314600) (lf 9002776810074652622884) (lf 13745439023113)) (node (lf 103916399648939) (lf 8043708250025619996712) (lf 127557845188688) (lf 103916399648939)) (node (lf 942183) (lf 738671709124853780) (lf 942183) (lf 942183)) (node (lf 1007727) (lf 127550328922204) (lf 1007727) (lf 1007727))) (node (node (lf 1826967) (lf 1135012670153392192) (lf 846767993437683750) (lf 1826967)) (node (lf 127008023109831) (lf 9298239972726016966702) (lf 127008023109831) (lf 127008023109831)) (node (lf 8121032745) (lf 1044940127917113380) (lf 8121032745) (lf 8121032745)) (node (lf 3391773) (lf 1062924286098276360) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221798021) (lf 3440987) (lf 1062926485121531916) (lf 13221798021)) (node (lf 1053944579064422562) (lf 1008919572671741976) (lf 107758314094640) (lf 1053944579064422562)) (node (lf 133605092909203) (lf 8855419053356566134862) (lf 133605092909203) (lf 133605092909203)) (node (lf 16443662547) (lf 882810542271004722) (lf 16443662547) (lf 16443662547))) (node (node (lf 87970460827784) (lf 95668450738200) (lf 8707664924895688933396) (lf 87970460827784)) (node (lf 16308920467) (lf 8043735265026314502172) (lf 1044938474622943292) (lf 16308920467)) (node (lf 67626072694859) (lf 122604673957896) (lf 67626072694859) (lf 67626072694859)) (node (lf 17249018089) (lf 1044957722384859206) (lf 17249018089) (lf 17249018089))) (node (node (lf 14698127515) (lf 981880387217866798) (lf 7748434241857140441124) (lf 14698127515)) (node (lf 68723570860061) (lf 9298140890235679752232) (lf 1099008065946943596) (lf 68723570860061)) (node (lf 1990819) (lf 1004413777510744084) (lf 1990819) (lf 1990819)) (node (lf 2023647) (lf 6272523563778688778248) (lf 2023647) (lf 2023647))) (node (node (lf 15101075617) (lf 1008923977362178134) (lf 1044926379995037734) (lf 15101075617)) (node (lf 7046995977) (lf 8855392018564662329398) (lf 7046995977) (lf 7046995977)) (node (lf 7315742795) (lf 1004411579695415334) (lf 7315742795) (lf 7315742795)) (node (lf 3227943) (lf 972885280778911752) (lf 3227943) (lf 3227943)))) (node (node (node (lf 22541666164743) (lf 3539297) (lf 8560172032700990390284) (lf 22541666164743)) (node (lf 7315267621) (lf 1135030259721961496) (lf 129749620490288) (lf 7315267621)) (node (lf 64327135043605) (lf 8855446078252865290324) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104933028083) (lf 882810542942093372) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14161240211) (lf 138549404860440) (lf 8707754996888236507156) (lf 14161240211)) (node (lf 2007229) (lf 6715398561528040243240) (lf 107758314192964) (lf 2007229)) (node (lf 51133398294557) (lf 860278797688422412) (lf 51133398294557) (lf 51133398294557)) (node (lf 16846315739) (lf 1099000918181838922) (lf 16846315739) (lf 16846315739))) (node (node (lf 85837127663781805736280084) (lf 1080963977066709046) (lf 7305793448880598712356) (lf 85837127663781805736280084)) (node (lf 532543) (lf 8264979110216524578862) (lf 532543) (lf 532543)) (node (lf 15638241477) (lf 1098983322371915796) (lf 15638241477) (lf 15638241477)) (node (lf 8657838145) (lf 6936714436824497684488) (lf 8657838145) (lf 8657838145))) (node (node (lf 30239724216359) (lf 1117024662070427760) (lf 8707664936990316838954) (lf 30239724216359)) (node (lf 15772377291) (lf 8043735281518988918842) (lf 15772377291) (lf 15772377291)) (node (lf 139104396091627) (lf 1004410480452206634) (lf 139104396091627) (lf 139104396091627)) (node (lf 3424567) (lf 1062968268442927112) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204359) (lf 3293509) (lf 7748371178268217606156) (lf 1204359)) (node (lf 57727112241189) (lf 1134999473395925016) (lf 1044928579018293290) (lf 57727112241189)) (node (lf 131405532717255) (lf 9298113881832055013440) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040714415) (lf 103360468844592) (lf 16040714415) (lf 16040714415))) (node (node (lf 1155085) (lf 3309941) (lf 7231862348601457147924) (lf 1155085)) (node (lf 131403384971407) (lf 8855220867485170778140) (lf 7748515314347014651954) (lf 131403384971407)) (node (lf 12618104422856248672278) (lf 9298276037806919712880) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130803) (lf 122608700489796) (lf 16712130803) (lf 16712130803))) (node (node (lf 954848892909928580) (lf 1080971123422527516) (lf 8560036937906308562980) (lf 954848892909928580)) (node (lf 2039991) (lf 8264979106917989695528) (lf 1062958370958999622) (lf 2039991)) (node (lf 12987084341976450695248) (lf 122610043158540) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 139104664527037) (lf 1099000918718709842) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 86441664369572614215221262) (lf 963877535526600768) (lf 9002956954059747770404) (lf 86441664369572614215221262)) (node (lf 680003) (lf 8043744282121173909550) (lf 680003) (lf 680003)) (node (lf 16040911015) (lf 1004413778584485924) (lf 16040911015) (lf 16040911015)) (node (lf 3293453) (lf 972870987127537672) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630618117) (lf 3162451) (lf 8707628891700623392780) (lf 4630618117)) (node (lf 15637749925) (lf 1080966172666970136) (lf 891816085010481200) (lf 15637749925)) (node (lf 102157552558725185994768402) (lf 7896161339924160348238) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1153054011731837160) (lf 12818546736) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1171595) (lf 3473789) (lf 8707628896098669903892) (lf 1171595)) (node (lf 62126769446953) (lf 7896071240443822080028) (lf 882808886426894396) (lf 62126769446953)) (node (lf 136903762043093) (lf 860277697908342792) (lf 136903762043093) (lf 136903762043093)) (node (lf 1693423836756623464) (lf 1098986069003329604) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 1261021641035644936) (lf 1116999921246863400) (lf 891802890870849572) (lf 1261021641035644936)) (node (lf 102816351084699) (lf 9298086847040151207976) (lf 134148203970640) (lf 102816351084699)) (node (lf 1925349) (lf 105013292957716) (lf 1925349) (lf 1925349)) (node (lf 909407) (lf 134153237332060) (lf 909407) (lf 909407))) (node (node (lf 1318945) (lf 1008919579315667022) (lf 1044926379994775590) (lf 1318945)) (node (lf 963883583311200390) (lf 8855274924974350483510) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 136904835915945) (lf 1062939679261450276) (lf 136904835915945) (lf 136904835915945)) (node (lf 3359007) (lf 7748434226463977652232) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4765048839) (lf 3178845) (lf 8707664920497642422284) (lf 4765048839)) (node (lf 3288686629) (lf 981901273039798296) (lf 108857020432432) (lf 3288686629)) (node (lf 8929206032956583854226) (lf 9150593980134220103758) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16846315731) (lf 1004413779524010034) (lf 16846315731) (lf 16846315731))) (node (node (lf 10738565256) (lf 105564055535640) (lf 846758099175309332) (lf 10738565256)) (node (lf 8929061901273685835922) (lf 8043744272225569259548) (lf 8707809062073997606972) (lf 8929061901273685835922)) (node (lf 138003407855819) (lf 122610043125768) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056315) (lf 1099000917913403462) (lf 2056315) (lf 2056315))) (node (node (lf 14698111115) (lf 1008913530592428078) (lf 8707664933691781955620) (lf 14698111115)) (node (lf 8389107741) (lf 9150666016837537234984) (lf 8389107741) (lf 8389107741)) (node (lf 7315726437) (lf 1004418175557320724) (lf 7315726437) (lf 7315726437)) (node (lf 1827007) (lf 8559919828922833928200) (lf 1827007) (lf 1827007))) (node (node (lf 1351843) (lf 1008926176385433690) (lf 1044953871946678310) (lf 1351843)) (node (lf 1477237857751449608) (lf 9298167919530025418806) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 16846266603) (lf 122610043371558) (lf 16846266603) (lf 16846266603)) (node (lf 3359023) (lf 9002893888271801679880) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11342520455) (lf 3309923) (lf 118756651696140) (lf 11342520455)) (node (lf 4093943821) (lf 6715371533333206204444) (lf 1098993765584617520) (lf 4093943821)) (node (lf 134704470319301) (lf 9298239993616737894484) (lf 134704470319301) (lf 134704470319301)) (node (lf 16443662549) (lf 1004413780195098684) (lf 16443662549) (lf 16443662549))) (node (node (lf 15944596496403) (lf 783715955829489692) (lf 1062930883168305172) (lf 15944596496403)) (node (lf 12684927125) (lf 7895990182247599030312) (lf 972892981386952772) (lf 12684927125)) (node (lf 68725987057693) (lf 1004396184787566604) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846119099) (lf 14967046224) (lf 16846119099) (lf 16846119099))) (node (node (lf 103914386186381) (lf 864793393975787578) (lf 8560172045895129923620) (lf 103914386186381)) (node (lf 1581247) (lf 7896071250339426730030) (lf 1581247) (lf 1581247)) (node (lf 15906676901) (lf 1004393987374891044) (lf 15906676901) (lf 15906676901)) (node (lf 17249050817) (lf 7748371176069194350600) (lf 17249050817) (lf 17249050817))) (node (node (lf 56628540137479) (lf 756690501989793816) (lf 846770193803214890) (lf 56628540137479)) (node (lf 13624713357) (lf 8265105217603160948794) (lf 13624713357) (lf 13624713357)) (node (lf 16175177957) (lf 105014769614890) (lf 16175177957) (lf 16175177957)) (node (lf 3391803) (lf 9003056017858387312648) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 548869) (lf 3375425) (lf 8559955859918876213260) (lf 548869)) (node (lf 127005338443943) (lf 1008892084880637976) (lf 8707709972986590625834) (lf 127005338443943)) (node (lf 129755929673868) (lf 7896134310629814681664) (lf 129755929673868) (lf 129755929673868)) (node (lf 7584211023) (lf 122606955757610) (lf 7584211023) (lf 7584211023))) (node (node (lf 2885804043) (lf 3260781) (lf 118756651794444) (lf 2885804043)) (node (lf 11068532865974057385996) (lf 8043537106642709839900) (lf 127550328897584) (lf 11068532865974057385996)) (node (lf 134704738771093) (lf 8855446079352376918102) (lf 134704738771093) (lf 134704738771093)) (node (lf 139104664461525) (lf 122608163717180) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10182981046451145187346) (lf 878304192388087836) (lf 1062968269248233492) (lf 10182981046451145187346)) (node (lf 1499191) (lf 6863008542915004121128) (lf 1044953873959944260) (lf 1499191)) (node (lf 1826911) (lf 882810539720867852) (lf 1826911) (lf 1826911)) (node (lf 68727329235005) (lf 134155384815696) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 846763051944411276) (lf 1008913531397734458) (lf 8560181053094384680996) (lf 846763051944411276)) (node (lf 11806208975238779502624) (lf 9298023799943902789678) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 1892455) (lf 860285396368900132) (lf 1892455) (lf 1892455)) (node (lf 17248952513) (lf 9002749773083725561864) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1597579) (lf 3162443) (lf 9002749775282748817420) (lf 1597579)) (node (lf 57727649128485) (lf 954858784151683096) (lf 1098971775352143914) (lf 57727649128485)) (node (lf 1071978770998050958) (lf 9298122889031309770816) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 62129722499121) (lf 108864469516336) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10537246859) (lf 3424633) (lf 8560027921910960783380) (lf 10537246859)) (node (lf 1071961176664227982) (lf 8855256896282189807644) (lf 118759201833010) (lf 1071961176664227982)) (node (lf 135804250415303) (lf 122608834625599) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577880247) (lf 122610043617348) (lf 16577880247) (lf 16577880247))) (node (node (lf 5838675991) (lf 783718705078321192) (lf 7305676355290286866468) (lf 5838675991)) (node (lf 136352328237224) (lf 7896071247040891846696) (lf 9003074066341757288518) (lf 136352328237224)) (node (lf 140752589668568) (lf 1062954524816015372) (lf 140752589668568) (lf 140752589668568)) (node (lf 1139548161054703804) (lf 127558315868264) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1826977) (lf 1080969471201902627) (lf 1044925280483508260) (lf 1826977)) (node (lf 1613893) (lf 8855419035764380090414) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 1004418176631062564) (lf 1908841) (lf 1908841)) (node (lf 3293461) (lf 882780298319101960) (lf 3293461) (lf 3293461)))) (node (node (node (lf 10000343173) (lf 3342675) (lf 891789696731316236) (lf 10000343173)) (node (lf 3959808043) (lf 1008911876090232856) (lf 1044938474622779440) (lf 3959808043)) (node (lf 133605092925651) (lf 9298113889528636407886) (lf 133605092925651) (lf 133605092925651)) (node (lf 1990771) (lf 129755190755376) (lf 1990771) (lf 1990771))) (node (node (lf 13892706443) (lf 3408255) (lf 81369229557780) (lf 13892706443)) (node (lf 11289920815357227327522) (lf 9298023790048298139676) (lf 891816085681651772) (lf 11289920815357227327522)) (node (lf 1117015867454570708) (lf 105012487651336) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 16712130777) (lf 945864779774967878) (lf 16712130777) (lf 16712130777))) (node (node (lf 3959660571) (lf 837765199141748782) (lf 90166127886372) (lf 3959660571)) (node (lf 9224227823600260169882) (lf 9298113868637915480104) (lf 1098997070428012626) (lf 9224227823600260169882)) (node (lf 1990887) (lf 1004406080929234964) (lf 1990887) (lf 1990887)) (node (lf 2105567) (lf 1062977070374420584) (lf 2105567) (lf 2105567))) (node (node (lf 6509830169) (lf 1135020368882270286) (lf 846767995585265702) (lf 6509830169)) (node (lf 7047012421) (lf 8265006136212335362102) (lf 7047012421) (lf 7047012421)) (node (lf 1117024664621465828) (lf 860280998456541222) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3195173) (lf 7305757404690416893960) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208351879) (lf 3318163) (lf 7748479264659274694668) (lf 11208351879)) (node (lf 2885984269) (lf 981902372551442456) (lf 1062958370958917680) (lf 2885984269)) (node (lf 51132995624981) (lf 8043744303011894837332) (lf 51132995624981) (lf 51132995624981)) (node (lf 68727597867109) (lf 122610043469874) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10134659219) (lf 117660831105048) (lf 7305793440084505690132) (lf 10134659219)) (node (lf 12685041829) (lf 9150566931048665137180) (lf 9003074060844199149628) (lf 12685041829)) (node (lf 1126021967331868826) (lf 1098983321566609416) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 8255332411) (lf 122610043666506) (lf 8255332411) (lf 8255332411))) (node (node (lf 51129505521685) (lf 1135002774548742190) (lf 846766895268331556) (lf 51129505521685)) (node (lf 139100906021021) (lf 8264961095818015064110) (lf 139100906021021) (lf 139100906021021)) (node (lf 7315693637) (lf 81370236551188) (lf 7315693637) (lf 7315693637)) (node (lf 8658067553) (lf 7305577260705321746440) (lf 8658067553) (lf 8658067553))) (node (node (lf 2751766533) (lf 1080987066810892384) (lf 909820588183650346) (lf 2751766533)) (node (lf 12175256455500754599946) (lf 8265006138411358617658) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16846250155) (lf 1099000915765919782) (lf 16846250155) (lf 16846250155)) (node (lf 3522863) (lf 118756383260680) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506497) (lf 738667307924226060) (lf 77978150488493595035746308)) (node (lf 8486322024707362447522) (lf 837761893560287256) (lf 972885283060613162) (lf 8486322024707362447522)) (node (lf 1695823) (lf 9150512907644345892928) (lf 1695823) (lf 1695823)) (node (lf 16175194343) (lf 1062954526829281322) (lf 16175194343) (lf 16175194343))) (node (node (lf 10403029131) (lf 3457393) (lf 8707908114877520871436) (lf 10403029131)) (node (lf 61026049810471) (lf 9297915703657241051164) (lf 1099005860212703280) (lf 61026049810471)) (node (lf 1098997070630109332) (lf 8855446081551400173658) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 9298276040563618513108) (lf 1062952873400983612) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10537312403) (lf 954870333855924252) (lf 9003056024455457079316) (lf 10537312403)) (node (lf 11437512784544503480342) (lf 8855256902879259574312) (lf 1098986069003305028) (lf 11437512784544503480342)) (node (lf 778319) (lf 1004411577950584844) (lf 778319) (lf 778319)) (node (lf 114852675792889672658288700) (lf 115455097012306) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 270351) (lf 1116999922454822970) (lf 118758262308900) (lf 270351)) (node (lf 11806492703664705503264) (lf 9150512897748741242926) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 7047274535) (lf 882795693293994020) (lf 7047274535) (lf 7047274535)) (node (lf 3227907) (lf 8560036922513145774088) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1089541) (lf 3293515) (lf 765688905688498188) (lf 1089541)) (node (lf 11342766245) (lf 1116988373152940056) (lf 882803388063301680) (lf 11342766245)) (node (lf 7583965263) (lf 9298140903429819285568) (lf 7583965263) (lf 7583965263)) (node (lf 111225344864161882050265136) (lf 6375997488) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 10537246853) (lf 3539321) (lf 6936723450620822208532) (lf 10537246853)) (node (lf 7583703087) (lf 7822257242551085383708) (lf 8560235103986494619698) (lf 7583703087)) (node (lf 118211661586583) (lf 127558314950719) (lf 118211661586583) (lf 118211661586583)) (node (lf 9150697582724241866934) (lf 122608700588100) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12282159239) (lf 878307491728326696) (lf 765702102780821540) (lf 12282159239)) (node (lf 94902964506261946789871642) (lf 9150449844055423057960) (lf 115454895603792) (lf 94902964506261946789871642)) (node (lf 843877) (lf 1098955282677751820) (lf 843877) (lf 843877)) (node (lf 1056879) (lf 134154915668084) (lf 1056879) (lf 1056879))) (node (node (lf 1826971) (lf 1116998271643877440) (lf 9003074047650059616292) (lf 1826971)) (node (lf 1026937276495052932) (lf 9150593962542034059310) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8121098345) (lf 105014367060004) (lf 8121098345) (lf 8121098345)) (node (lf 3424537) (lf 118756382998536) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11074117765) (lf 3539287) (lf 118756651433996) (lf 11074117765)) (node (lf 129205167055019) (lf 954876376337989656) (lf 107757508788272) (lf 129205167055019)) (node (lf 133604958691475) (lf 9150548944137946316878) (lf 133604958691475) (lf 133604958691475)) (node (lf 7718199347) (lf 134148203995184) (lf 7718199347) (lf 7718199347))) (node (node (lf 9597722761) (lf 95668450910254) (lf 1044916484390125588) (lf 9597722761)) (node (lf 16308953267) (lf 8855364982673246896156) (lf 8707773033276978577468) (lf 16308953267)) (node (lf 1794139) (lf 891787499385962504) (lf 1794139) (lf 1794139)) (node (lf 16712114409) (lf 108858027245638) (lf 16712114409) (lf 16712114409))) (node (node (lf 10537361555) (lf 927837191689322542) (lf 7231925407792333471780) (lf 10537361555)) (node (lf 68723839311931) (lf 8265123222106065813544) (lf 127557845188700) (lf 68723839311931)) (node (lf 1925315) (lf 891794096455729172) (lf 1925315) (lf 1925315)) (node (lf 2056415) (lf 1099008059235991647) (lf 2056415) (lf 2056415))) (node (node (lf 15100813469) (lf 1080980469741125716) (lf 9002893904764476096550) (lf 15100813469)) (node (lf 7047012361) (lf 8265069186607118663734) (lf 7047012361) (lf 7047012361)) (node (lf 1117024664621465768) (lf 860290894061338662) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3326245) (lf 8707709954294892953608) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13356032135) (lf 3473761) (lf 8707709956493916209164) (lf 13356032135)) (node (lf 7315218445) (lf 1117012562409111576) (lf 14496170032) (lf 7315218445)) (node (lf 64327672045637) (lf 8855419056655101018196) (lf 64327672045637) (lf 64327672045637)) (node (lf 13724918087124272316500) (lf 1062972119552196658) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 12013723795) (lf 131952334995480) (lf 8560172037099036901396) (lf 12013723795)) (node (lf 16443138197) (lf 9298167905236374257692) (lf 8560181070686570725444) (lf 16443138197)) (node (lf 68725987057755) (lf 860277698176778252) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980599019) (lf 1062960569982378058) (lf 16980599019) (lf 16980599019))) (node (node (lf 51131384569869) (lf 981891933365026870) (lf 8560136017098110894116) (lf 51131384569869)) (node (lf 16980091037) (lf 7084387489496965791790) (lf 16980091037) (lf 16980091037)) (node (lf 6778560549) (lf 1044957719029415956) (lf 6778560549) (lf 6778560549)) (node (lf 8658034753) (lf 6125057697579801018376) (lf 8658034753) (lf 8658034753))) (node (node (lf 15369314469) (lf 1135030262339436640) (lf 1044928579018031146) (lf 15369314469)) (node (lf 14698537163) (lf 7822347331036307374138) (lf 14698537163) (lf 14698537163)) (node (lf 8389501035) (lf 860290894329774122) (lf 8389501035) (lf 8389501035)) (node (lf 3309875) (lf 9002956938666584981512) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1335429) (lf 3195205) (lf 7305649320498383061004) (lf 1335429)) (node (lf 1384489) (lf 1008898681950502936) (lf 8560181056392919564330) (lf 1384489)) (node (lf 43435743043599) (lf 8265096213702441074752) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040943791) (lf 105015306240048) (lf 16040943791) (lf 16040943791))) (node (node (lf 11476885643) (lf 3178869) (lf 738671705970737172) (lf 11476885643)) (node (lf 91277957943849737030778894) (lf 7600842270470639566876) (lf 846774592655032370) (lf 91277957943849737030778894)) (node (lf 65426781003847) (lf 9298276025712291807322) (lf 65426781003847) (lf 65426781003847)) (node (lf 8121147479) (lf 1004411581708681284) (lf 8121147479) (lf 8121147479))) (node (node (lf 117108525670533) (lf 1008895937198424092) (lf 6936723459416915230756) (lf 117108525670533)) (node (lf 9076653868811560468630) (lf 7600896320263237877800) (lf 118760544010310) (lf 9076653868811560468630)) (node (lf 1827023) (lf 1004418175020449804) (lf 1827023) (lf 1827023)) (node (lf 139105067180221) (lf 1062964968028889170) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 778267) (lf 954868685058244672) (lf 1098968476817162276) (lf 778267)) (node (lf 565315) (lf 8855392014166615818286) (lf 565315) (lf 565315)) (node (lf 15638257863) (lf 1004411579561197604) (lf 15638257863) (lf 15638257863)) (node (lf 3318163) (lf 7231889363602151653384) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630585349) (lf 3490127) (lf 765688907835981836) (lf 4630585349)) (node (lf 15637749927) (lf 1080963973643681816) (lf 1044932977064558640) (lf 15637749927)) (node (lf 1728595) (lf 9150666030031676768320) (lf 1728595) (lf 1728595)) (node (lf 132507192107241) (lf 14497079344) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3154239495) (lf 3391869) (lf 765693303735009300) (lf 3154239495)) (node (lf 4362477609) (lf 9297996768450533867548) (lf 8707908135768241799218) (lf 4362477609)) (node (lf 9076798002144061472918) (lf 860268901815189512) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13872528070710259515496) (lf 1062957271447494724) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10330320810210796666888) (lf 1080956277062393896) (lf 801730896981262372) (lf 10330320810210796666888)) (node (lf 103916399583387) (lf 8265069178910537269288) (lf 129756868477008) (lf 103916399583387)) (node (lf 942187) (lf 1004392886789505044) (lf 942187) (lf 942187)) (node (lf 1007711) (lf 127558314950748) (lf 1007711) (lf 1007711))) (node (node (lf 1564815) (lf 1135012667535679552) (lf 891803990382477350) (lf 1564815)) (node (lf 118211393151111) (lf 9298276001523035996206) (lf 118211393151111) (lf 118211393151111)) (node (lf 108807751488355205487820840) (lf 1044925280483532836) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3440925) (lf 1098953083654111240) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1105927) (lf 3473755) (lf 1098955282677366796) (lf 1105927)) (node (lf 1053937981793255562) (lf 1080977167783411736) (lf 1044942872669356080) (lf 1053937981793255562)) (node (lf 8929206034056162730178) (lf 9150566958536455831630) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16443662515) (lf 1004410480989077554) (lf 16443662515) (lf 16443662515))) (node (node (lf 9530605704) (lf 107214061027352) (lf 7231970434992514236436) (lf 9530605704)) (node (lf 102816619585683) (lf 8265096193911231774748) (lf 1062952873400860732) (lf 102816619585683)) (node (lf 104576584825608357357961242) (lf 945830694914506760) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17249018073) (lf 1062958370959122502) (lf 17249018073) (lf 17249018073))) (node (node (lf 12550627475) (lf 981891932828155950) (lf 972875387053162532) (lf 12550627475)) (node (lf 4362575901) (lf 8855446054063609479208) (lf 1062977062656868444) (lf 4362575901)) (node (lf 1597603) (lf 105013293219860) (lf 1597603) (lf 1597603)) (node (lf 2023615) (lf 630578717843881992) (lf 2023615) (lf 2023615))) (node (node (lf 303139) (lf 1135024762163740739) (lf 1062940778772955174) (lf 303139)) (node (lf 7047094281) (lf 8855401025763917086774) (lf 7047094281) (lf 7047094281)) (node (lf 7315742763) (lf 1004413778718703654) (lf 7315742763) (lf 7315742763)) (node (lf 3260711) (lf 882780299929878536) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1677795335) (lf 3162467) (lf 8707745985290935238668) (lf 1677795335)) (node (lf 4094042125) (lf 1117024657037197336) (lf 134148203872304) (lf 4094042125)) (node (lf 119311307530437) (lf 9150593983432754987092) (lf 119311307530437) (lf 119311307530437)) (node (lf 16712114419) (lf 882808887433527356) (lf 16712114419) (lf 16712114419))) (node (node (lf 14161436819) (lf 138551552344088) (lf 118757188567060) (lf 14161436819)) (node (lf 1351829) (lf 7084333443002902364200) (lf 1044942872669454404) (lf 1351829)) (node (lf 68725718605853) (lf 1004393985764278284) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846315707) (lf 115461539381328) (lf 16846315707) (lf 16846315707))) (node (node (lf 85837127663781805736280076) (lf 1080971125167358006) (lf 882795692287361060) (lf 85837127663781805736280076)) (node (lf 516155) (lf 9150422825756193669166) (lf 516155) (lf 516155)) (node (lf 15638241445) (lf 1098959680724262932) (lf 15638241445) (lf 15638241445)) (node (lf 17249050873) (lf 7231862342004387381256) (lf 17249050873) (lf 17249050873))) (node (node (lf 30239321546759) (lf 1135039060579942512) (lf 7231970447087142141994) (lf 30239321546759)) (node (lf 14698504331) (lf 8265096210403906191418) (lf 14698504331) (lf 14698504331)) (node (lf 16175177963) (lf 891817740988891178) (lf 16175177963) (lf 16175177963)) (node (lf 3473719) (lf 1044909887320719368) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1335431) (lf 3342661) (lf 972867688861040652) (lf 1335431)) (node (lf 26940786663433) (lf 819750793317302296) (lf 1062942977796210730) (lf 26940786663433)) (node (lf 113813078204559) (lf 8043744292016778559552) (lf 113813078204559) (lf 113813078204559)) (node (lf 8855513644349823500462) (lf 122608163455024) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1946263557) (lf 3342709) (lf 738671708118220820) (lf 1946263557)) (node (lf 131403384938639) (lf 9150368772665060474908) (lf 8560172053591711318066) (lf 131403384938639)) (node (lf 12618104422856248573974) (lf 122606687084582) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130791) (lf 945863686705791044) (lf 16712130791) (lf 16712130791))) (node (node (lf 1237015) (lf 1116982328255512604) (lf 8707610890496253411364) (lf 1237015)) (node (lf 1581225) (lf 8855274917277769089064) (lf 8707809067571555745862) (lf 1581225)) (node (lf 12986944728738600452128) (lf 76972190040076) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 1153060609606975724) (lf 14497079388) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1319067) (lf 981890282822516800) (lf 118758262407204) (lf 1319067)) (node (lf 1614019) (lf 8265105211006091182126) (lf 1614019) (lf 1614019)) (node (lf 16577781959) (lf 105014366961700) (lf 16577781959) (lf 16577781959)) (node (lf 3326221) (lf 8560054936911655288840) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2483200005) (lf 3195219) (lf 9002776796880513089548) (lf 2483200005)) (node (lf 128104447385737) (lf 927847081589604376) (lf 103359462211632) (lf 128104447385737)) (node (lf 102158438002440724053245970) (lf 8043735292514105196622) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 132507124990184) (lf 6376095792) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1171591) (lf 3506557) (lf 801722100888240148) (lf 1171591)) (node (lf 11216124835161333678120) (lf 8043645193033766928412) (lf 882808887232200764) (lf 11216124835161333678120)) (node (lf 136904298930391) (lf 738665112055087112) (lf 136904298930391) (lf 136904298930391)) (node (lf 1693423836756607080) (lf 1099000917779185732) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 1261025489527685128) (lf 1134999476013858856) (lf 909817289648767012) (lf 1261025489527685128)) (node (lf 7010609527555859234970) (lf 8043735271623384268840) (lf 1062977062656868432) (lf 7010609527555859234970)) (node (lf 1990885) (lf 122605479002132) (lf 1990885) (lf 1990885)) (node (lf 115457138689183988937637950) (lf 134148203995228) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 2214830105) (lf 1080977171206242382) (lf 1062940778772693030) (lf 2214830105)) (node (lf 1035941177349128326) (lf 7600923349557583544374) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136905372803301) (lf 1062972118612672548) (lf 136905372803301) (lf 136905372803301)) (node (lf 3440927) (lf 8560090965708674318344) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9597689991) (lf 3195229) (lf 7231970430594467725324) (lf 9597689991)) (node (lf 4094042155) (lf 1008922871206674456) (lf 945864778902454320) (lf 4094042155)) (node (lf 8929206034056095482002) (lf 9298167932724164952142) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315699) (lf 105015306485810) (lf 16846315699) (lf 16846315699))) (node (node (lf 1204243) (lf 107215269134360) (lf 7748479269057321205780) (lf 1204243)) (node (lf 1548467) (lf 8265105201110486532124) (lf 1062968271932588092) (lf 1548467)) (node (lf 120410684874907) (lf 74773166784520) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389615731) (lf 122609103142986) (lf 8389615731) (lf 8389615731))) (node (node (lf 14698373275) (lf 1080959579020197934) (lf 9002812838871671652388) (lf 14698373275)) (node (lf 12953559227) (lf 9298239969427482083368) (lf 12953559227) (lf 12953559227)) (node (lf 7852597349) (lf 118760074805268) (lf 7852597349) (lf 7852597349)) (node (lf 9445859000902036996286) (lf 8707493781512778776584) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1368227) (lf 1080983768276009050) (lf 8707908129171172032550) (lf 1368227)) (node (lf 1663051) (lf 9150666024534118629430) (lf 1663051) (lf 1663051)) (node (lf 15906726091) (lf 122606687322150) (lf 15906726091) (lf 15906726091)) (node (lf 3408175) (lf 891787498379329544) (lf 3408175) (lf 3408175)))) (node (node (node (lf 11342520453) (lf 3342691) (lf 1044912086343876620) (lf 11342520453)) (node (lf 7315365925) (lf 6862945485923151052828) (lf 14496268336) (lf 7315365925)) (node (lf 117112149942421) (lf 8265123247394833252438) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104933028069) (lf 122608163618876) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 46730922074131) (lf 878297595318222876) (lf 972892978165727252) (lf 46730922074131)) (node (lf 16443220133) (lf 8264925063722461151272) (lf 945863680062013508) (lf 16443220133)) (node (lf 68725718556701) (lf 105012756086796) (lf 68725718556701) (lf 68725718556701)) (node (lf 9298289549712696230074) (lf 14966030416) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 6936696433977169445004) (lf 878307492936286266) (lf 8707745998485074772004) (lf 6936696433977169445004)) (node (lf 1564859) (lf 8043645202929371578414) (lf 1564859) (lf 1564859)) (node (lf 16443547845) (lf 860280998322323492) (lf 16443547845) (lf 16443547845)) (node (lf 17249018097) (lf 972867688592605192) (lf 17249018097) (lf 17249018097))) (node (node (lf 88859811084653856798556166) (lf 783712100156669976) (lf 7748479281151949111338) (lf 88859811084653856798556166)) (node (lf 15906463885) (lf 8265123232001670463546) (lf 15906463885) (lf 15906463885)) (node (lf 16980517101) (lf 118760074985514) (lf 16980517101) (lf 16980517101)) (node (lf 3440955) (lf 6051198665889813790732) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 155659) (lf 3408193) (lf 8707529812508821061644) (lf 155659)) (node (lf 100617059360903) (lf 1080949679992307736) (lf 9002857878166480322602) (lf 100617059360903)) (node (lf 15839346828) (lf 8043708263219759530048) (lf 15839346828) (lf 15839346828)) (node (lf 7584210991) (lf 1044940128319766570) (lf 7584210991) (lf 7584210991))) (node (node (lf 5033287691) (lf 3285391) (lf 1044953870201847820) (lf 5033287691)) (node (lf 1433647) (lf 8264898035527627112476) (lf 129749620588592) (lf 1433647)) (node (lf 134704470204565) (lf 9150593984532266614870) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980549861) (lf 1044938474623066172) (lf 16980549861) (lf 16980549861))) (node (node (lf 10182981044251920580612) (lf 864780749122306076) (lf 1098997066267262996) (lf 10182981044251920580612)) (node (lf 65424633258023) (lf 7084369471799921393704) (lf 1062968272469459012) (lf 65424633258023)) (node (lf 794719) (lf 882782499154460684) (lf 794719) (lf 794719)) (node (lf 68726792364093) (lf 118761350226002) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 846764701413179532) (lf 1080966176089964602) (lf 8707755005684329529380) (lf 846764701413179532)) (node (lf 11806492703664705601584) (lf 7822347324439237607470) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 7449944167) (lf 1004400584444756004) (lf 7449944167) (lf 7449944167)) (node (lf 17248821441) (lf 747672308155727880) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1335443) (lf 3195211) (lf 6936723446222775697420) (lf 1335443)) (node (lf 57727112224777) (lf 963865983540641816) (lf 8707908131370195288106) (lf 57727112224777)) (node (lf 1071978770998018190) (lf 8265123235300205346880) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 62129454063665) (lf 122608834625584) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10537246853) (lf 3449251) (lf 8707601874500905631764) (lf 10537246853)) (node (lf 8781505959233624260750) (lf 9297978754052024352796) (lf 97862709542962) (lf 8781505959233624260750)) (node (lf 119311441649815) (lf 122609103093823) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577781975) (lf 107758314094655) (lf 16577781975) (lf 16577781975))) (node (node (lf 5838921751) (lf 837761900606865448) (lf 7453250307880231714852) (lf 5838921751)) (node (lf 1531963) (lf 8043645199630836695080) (lf 111056849076298) (lf 1531963)) (node (lf 123709958062240) (lf 1062926485121916940) (lf 123709958062240) (lf 123709958062240)) (node (lf 1153060609204256956) (lf 129756869156972) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 1269911) (lf 1080969474624847936) (lf 1062939679261425700) (lf 1269911)) (node (lf 11953940565910645915652) (lf 9150566940944269787182) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8121032807) (lf 118760074936356) (lf 8121032807) (lf 8121032807)) (node (lf 3326229) (lf 891787497708060680) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11074084997) (lf 3359063) (lf 909804095509233676) (lf 11074084997)) (node (lf 3959775243) (lf 1080969471201902616) (lf 1062952873400696880) (lf 3959775243)) (node (lf 118211795902611) (lf 8043744299713359953998) (lf 118211795902611) (lf 118211795902611)) (node (lf 7852679251) (lf 129749620613168) (lf 7852679251) (lf 7852679251))) (node (node (lf 11745222791) (lf 3441023) (lf 945837291111579668) (lf 11745222791)) (node (lf 11289920813158002606098) (lf 7822347314543632957468) (lf 8560181066288524214332) (lf 11289920813158002606098)) (node (lf 136354006221012) (lf 860285394489851912) (lf 136354006221012) (lf 136354006221012)) (node (lf 141303956283609) (lf 1004418178912763974) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 6107144219) (lf 878304193596047406) (lf 1044925280483147812) (lf 6107144219)) (node (lf 1548349) (lf 8043744278822639026216) (lf 1098993765584699474) (lf 1548349)) (node (lf 1892547) (lf 882810540257738772) (lf 1892547) (lf 1892547)) (node (lf 2105535) (lf 1099005865245966440) (lf 2105535) (lf 2105535))) (node (node (lf 6510092321) (lf 1008922875703066708) (lf 8707709970787567370278) (lf 6510092321)) (node (lf 4765294601) (lf 8855301946572114755638) (lf 4765294601) (lf 4765294601)) (node (lf 9150666052579048063144) (lf 105014500917286) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3227941) (lf 846751502105542664) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13355835527) (lf 3375457) (lf 972880883000770572) (lf 13355835527)) (node (lf 7315218469) (lf 1080981565829988376) (lf 111056043720752) (lf 7315218469)) (node (lf 64327135158341) (lf 8265105231896812109908) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727597867093) (lf 1044940128856637490) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10403094675) (lf 119859854393368) (lf 882786896194338836) (lf 10403094675)) (node (lf 12685041813) (lf 9298140883638609985564) (lf 891820483728162884) (lf 12685041813)) (node (lf 1126021967331803290) (lf 1098953083654496264) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 8255266875) (lf 111057050501194) (lf 8255266875) (lf 8255266875))) (node (node (lf 33537050976269) (lf 1135014320159031342) (lf 7748479277853414228004) (lf 33537050976269)) (node (lf 12953559197) (lf 8855256906177794457646) (lf 12953559197) (lf 12953559197)) (node (lf 7315693605) (lf 122605479362580) (lf 7315693605) (lf 7315693605)) (node (lf 8658067521) (lf 666607517010395144) (lf 8658067521) (lf 8658067521))) (node (node (lf 6778331173) (lf 1080987068958376032) (lf 93463857463338) (lf 6778331173)) (node (lf 12175328513094792527882) (lf 8855301948771138011194) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15772246187) (lf 105014769352746) (lf 15772246187) (lf 15772246187)) (node (lf 3244337) (lf 1044909887320621064) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1106053) (lf 3522881) (lf 6567779557548658819084) (lf 1106053)) (node (lf 8486285992611741450374) (lf 864783491727163416) (lf 8560172049193664806954) (lf 8486285992611741450374)) (node (lf 44535523139655) (lf 9298086860234290741312) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175194319) (lf 1062972119015325738) (lf 16175194319) (lf 16175194319))) (node (node (lf 11476770955) (lf 3482023) (lf 9003056020057410568204) (lf 11476770955)) (node (lf 91276186993368266130636814) (lf 6715398554930970476572) (lf 1099008059235991600) (lf 91276186993368266130636814)) (node (lf 1098995421161226388) (lf 9150593986731289870426) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2023543) (lf 1062972120223285308) (lf 2023543) (lf 2023543))) (node (node (lf 117108525670547) (lf 963877533110681628) (lf 9003074038853966594068) (lf 117108525670547)) (node (lf 12282388647) (lf 9150404808059149271080) (lf 8707908145663846449220) (lf 12282388647)) (node (lf 1843423) (lf 909804096918732812) (lf 1843423) (lf 1843423)) (node (lf 114852675792889672121417788) (lf 1044950575089516626) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 778273) (lf 1135009371618508858) (lf 90166128148516) (lf 778273)) (node (lf 12953559201) (lf 9298086850338686091310) (lf 12953559201) (lf 12953559201)) (node (lf 6912794663) (lf 1004410480049553444) (lf 6912794663) (lf 6912794663)) (node (lf 3260675) (lf 8707610875103090622472) (lf 3260675) (lf 3260675)))) (node (node (node (lf 872488965) (lf 3342667) (lf 6936741460621285212172) (lf 872488965)) (node (lf 92919941079177) (lf 1135002771930857496) (lf 97861903990832) (lf 92919941079177)) (node (lf 62128917192783) (lf 8855446067257749012544) (lf 62128917192783) (lf 62128917192783)) (node (lf 111225898279995991998988336) (lf 14965932080) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1171471) (lf 3187075) (lf 7231871355800711905300) (lf 1171471)) (node (lf 35737416622121) (lf 8264979100320919928860) (lf 8707809056576439468082) (lf 35737416622121)) (node (lf 9076798002144061571270) (lf 127556167467103) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2039929) (lf 1044942872669577284) (lf 2039929) (lf 2039929))) (node (node (lf 14429642887) (lf 981891932425502760) (lf 8560054952304818077732) (lf 14429642887)) (node (lf 94905178124558541550665754) (lf 9298023796645367906344) (lf 1044950569250865232) (lf 94905178124558541550665754)) (node (lf 876645) (lf 1099000914021089292) (lf 876645) (lf 876645)) (node (lf 1056863) (lf 134154915053663) (lf 1056863) (lf 1056863))) (node (node (lf 1237135) (lf 1116999922857476160) (lf 765703199339659302) (lf 1237135)) (node (lf 1630279) (lf 9298167915131978907694) (lf 1630279) (lf 1630279)) (node (lf 66528037642281) (lf 90166329573412) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490073) (lf 74772965097480) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13221601413) (lf 3359067) (lf 76971988353036) (lf 13221601413)) (node (lf 129205167022219) (lf 963883575726948376) (lf 945863679390810160) (lf 129205167022219)) (node (lf 133605361377491) (lf 9298122896727891165262) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577896691) (lf 134155384815664) (lf 16577896691) (lf 16577896691))) (node (node (lf 10805682313) (lf 89620666875928) (lf 1062930883168043028) (lf 10805682313)) (node (lf 12550824083) (lf 9150512887853136592924) (lf 118759872921660) (lf 12550824083)) (node (lf 51133398278219) (lf 1004411577682149384) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712114393) (lf 122608834805830) (lf 16712114393) (lf 16712114393))) (node (node (lf 10537361547) (lf 954858789453594670) (lf 7453286336677250744356) (lf 10537361547)) (node (lf 4094124061) (lf 8855419032465845207080) (lf 134154915053660) (lf 4094124061)) (node (lf 1925283) (lf 1004411578487455764) (lf 1925283) (lf 1925283)) (node (lf 2056383) (lf 1099008066416705644) (lf 2056383) (lf 2056383))) (node (node (lf 1581217) (lf 981902379597906006) (lf 891803991053746214) (lf 1581217)) (node (lf 7047094341) (lf 8855364996966898057270) (lf 7047094341) (lf 7047094341)) (node (lf 1117024664621449384) (lf 1004406082137194534) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3162407) (lf 7305793433487435923464) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7305658333200028598407) (lf 3490145) (lf 9002857861673805905932) (lf 7305658333200028598407)) (node (lf 4094042149) (lf 1135026961187029016) (lf 6174670896) (lf 4094042149)) (node (lf 51132995510293) (lf 9150566961834990714964) (lf 51132995510293) (lf 51132995510293)) (node (lf 13724936101522781798484) (lf 1098983324385181746) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 14161207443) (lf 131954482479128) (lf 891794095449096212) (lf 14161207443)) (node (lf 1548453) (lf 9150666010240467468316) (lf 8707755023276515573828) (lf 1548453)) (node (lf 53332555816989) (lf 738667311078342668) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980599003) (lf 1062972121162809418) (lf 16980599003) (lf 16980599003))) (node (node (lf 85835946946058649289785356) (lf 1008906383028650038) (lf 8707709969688055742500) (lf 85835946946058649289785356)) (node (lf 1135012671898730652) (lf 7600896323561772761134) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 15906709733) (lf 1062930883168428052) (lf 15906709733) (lf 15906709733)) (node (lf 8657969249) (lf 6272631650169745866760) (lf 8657969249) (lf 8657969249))) (node (node (lf 1026913085091496068) (lf 1135030264486920288) (lf 1062942977795948586) (lf 1026913085091496068)) (node (lf 15772278987) (lf 7896134307331279798330) (lf 15772278987) (lf 15772278987)) (node (lf 8389533805) (lf 882810541734133802) (lf 8389533805) (lf 8389533805)) (node (lf 3326259) (lf 118756383358984) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1597573) (lf 3227973) (lf 7453223273088327909388) (lf 1597573)) (node (lf 26940786663461) (lf 1080956277062172696) (lf 8707755008982864412714) (lf 26940786663461)) (node (lf 100949364644900102929465358) (lf 8855392024062220468288) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040911055) (lf 122607492284464) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624500363) (lf 3228021) (lf 6567779561946705330196) (lf 13624500363)) (node (lf 96218744414351) (lf 7822203199355556839452) (lf 8560136024794692288562) (lf 96218744414351)) (node (lf 47834326425623) (lf 9150666047623862812768) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121147447) (lf 909834883244310596) (lf 8121147447) (lf 8121147447))) (node (node (lf 14295474325) (lf 1008913529384468508) (lf 747687703466000420) (lf 14295474325)) (node (lf 1581239) (lf 7822257249148155150376) (lf 108857825820742) (lf 1581239)) (node (lf 1843297) (lf 118760074739724) (lf 1843297) (lf 1843297)) (node (lf 141304224719085) (lf 1062972121699680338) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 188431) (lf 954870336271843392) (lf 945846087875969060) (lf 188431)) (node (lf 581699) (lf 9150539919346505515054) (lf 581699) (lf 581699)) (node (lf 15638257831) (lf 909832139095752740) (lf 15638257831) (lf 15638257831)) (node (lf 3326211) (lf 7305676339897124077576) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1409392645) (lf 3211601) (lf 972870987395973132) (lf 1409392645)) (node (lf 128104447402121) (lf 864793387331960856) (lf 1062947375842476080) (lf 128104447402121)) (node (lf 50033618231379) (lf 9298239982621621616704) (lf 50033618231379) (lf 50033618231379)) (node (lf 141303419347177) (lf 14496292912) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 5301723143) (lf 3416479) (lf 972870987932844052) (lf 5301723143)) (node (lf 7583703081) (lf 7600923335263932383260) (lf 9003074055346641010738) (lf 7583703081)) (node (lf 9076798001593970114710) (lf 666607518017028104) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1693423836756623476) (lf 1062972120760156228) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 10330320810210796666888) (lf 1080971124227833896) (lf 846766893926055972) (lf 10330320810210796666888)) (node (lf 138001394393259) (lf 8855364989270316662824) (lf 127550328897616) (lf 138001394393259)) (node (lf 106994141370981130044981282) (lf 860280997248581652) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 974959) (lf 129749620613212) (lf 974959) (lf 974959))) (node (node (lf 1826959) (lf 1135014321366990912) (lf 91264834207782) (lf 1826959)) (node (lf 127008023044231) (lf 7084387493895012302902) (lf 127008023044231) (lf 127008023044231)) (node (lf 136905372803303) (lf 1044957720103157796) (lf 136905372803303) (lf 136905372803303)) (node (lf 3490077) (lf 7231925392399170682888) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2617319431) (lf 3490139) (lf 972875385442549772) (lf 2617319431)) (node (lf 1053944578863022218) (lf 1117005965339246616) (lf 1062957271447273520) (lf 1053944578863022218)) (node (lf 8043744303020015894674) (lf 9298140911126400680014) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577880275) (lf 891817741525762098) (lf 16577880275) (lf 16577880275))) (node (node (lf 10738581644) (lf 107214597963800) (lf 7305757411287486660628) (lf 10738581644)) (node (lf 133603213631667) (lf 8855392004271011168284) (lf 1098981670956695612) (lf 133603213631667)) (node (lf 104576584825608357357895706) (lf 1004418174752014344) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712016089) (lf 1062972120894373958) (lf 16712016089) (lf 16712016089))) (node (node (lf 14698111123) (lf 1008901984982138926) (lf 801730899799851044) (lf 14698111123)) (node (lf 8389140541) (lf 9150593959243499175976) (lf 1099008059235991644) (lf 8389140541)) (node (lf 8929278100447367282850) (lf 122605479264276) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1958111) (lf 6936606350433440595976) (lf 1958111) (lf 1958111))) (node (node (lf 319523) (lf 1135024766928781398) (lf 9002956955159259398182) (lf 319523)) (node (lf 1477224662940811272) (lf 8265123229802647207990) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 7181262891) (lf 122606687223846) (lf 7181262891) (lf 7181262891)) (node (lf 3424553) (lf 8560172030501967134728) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1677795333) (lf 3228003) (lf 972886380558991372) (lf 1677795333)) (node (lf 7315365937) (lf 1135039055815114776) (lf 115454895603760) (lf 7315365937)) (node (lf 134704738771155) (lf 9298167936022699835476) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104664576213) (lf 1004410481660166204) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7748434236364146507923) (lf 756694358065217564) (lf 81370035126292) (lf 7748434236364146507923)) (node (lf 2007205) (lf 7600842277067709333544) (lf 1062957271447371844) (lf 2007205)) (node (lf 68725987057749) (lf 860280996711710732) (lf 68725987057749) (lf 68725987057749)) (node (lf 16846250203) (lf 122609640030288) (lf 16846250203) (lf 16846250203))) (node (node (lf 85837127663780156267462668) (lf 1135007172595253302) (lf 7748515306650433257508) (lf 85837127663780156267462668)) (node (lf 516151) (lf 7600923345159537033262) (lf 516151) (lf 516151)) (node (lf 16443613413) (lf 1099000914557960212) (lf 16443613413) (lf 16443613413)) (node (lf 17249050865) (lf 7305649318299359805448) (lf 17249050865) (lf 17249050865))) (node (node (lf 56628540153895) (lf 1135043456478969976) (lf 7305757423382114566186) (lf 56628540153895)) (node (lf 8634058124478159274122) (lf 8855392020763685584954) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16980484331) (lf 1004411579963850794) (lf 16980484331) (lf 16980484331)) (node (lf 3506487) (lf 1062924286098636808) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1597575) (lf 3424585) (lf 738667310877016076) (lf 1597575)) (node (lf 57727649128487) (lf 837765192095219736) (lf 1062968270724628522) (lf 57727649128487)) (node (lf 131405532684431) (lf 8265105220901695832128) (lf 131405532684431) (lf 131405532684431)) (node (lf 1974385) (lf 107764957872176) (lf 1974385) (lf 1974385))) (node (node (lf 1206980094170578948) (lf 3252619) (lf 7748371182666264117268) (lf 1206980094170578948)) (node (lf 855780147877691534) (lf 9297942725255005323292) (lf 8707746006181656166450) (lf 855780147877691534)) (node (lf 119311441748167) (lf 12818571312) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712130775) (lf 945863680263340100) (lf 16712130775) (lf 16712130775))) (node (node (lf 1677910035) (lf 1116999920441557020) (lf 765702099828031524) (lf 1677910035)) (node (lf 2040001) (lf 9150422822457658785832) (lf 118760544108614) (lf 2040001)) (node (lf 12987084341976450695200) (lf 122604942491660) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 9445872513900345131196) (lf 14496292956) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1319063) (lf 981891934036115520) (lf 1044953871812460580) (lf 1319063)) (node (lf 1630403) (lf 8855401021365870575662) (lf 1630403) (lf 1630403)) (node (lf 16577781927) (lf 122606553006116) (lf 16577781927) (lf 16577781927)) (node (lf 3178773) (lf 8707628889501600137224) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630683653) (lf 3227987) (lf 801717702841729036) (lf 4630683653)) (node (lf 15637749897) (lf 954868679756480536) (lf 945859281344233520) (lf 15637749897)) (node (lf 102158438020455122562727954) (lf 8265096221399022469198) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 140753663541484) (lf 14966030384) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1433743) (lf 3539325) (lf 846758097833033748) (lf 1433743)) (node (lf 1466419) (lf 8265006121918684200988) (lf 8560172059089269456956) (lf 1466419)) (node (lf 136904298930389) (lf 1004392885984198664) (lf 136904298930389) (lf 136904298930389)) (node (lf 16712130805) (lf 909835982755938374) (lf 16712130805) (lf 16712130805))) (node (node (lf 1261025489527668744) (lf 1135014319756378152) (lf 90165322580004) (lf 1261025489527668744)) (node (lf 9224227824150620029098) (lf 8265096200508301541416) (lf 1099005860212703312) (lf 9224227824150620029098)) (node (lf 1876163) (lf 860285395295158292) (lf 1876163) (lf 1876163)) (node (lf 2105595) (lf 134155384815708) (lf 2105595) (lf 2105595))) (node (node (lf 4362346525) (lf 1080977173353726030) (lf 6936777503711955402790) (lf 4362346525)) (node (lf 1035945575395639430) (lf 7822284278442500816950) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 132506789388457) (lf 1098983323445657636) (lf 132506789388457) (lf 132506789388457)) (node (lf 3490079) (lf 8707664918298619166728) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10134560903) (lf 3244381) (lf 7305757406889440149516) (lf 10134560903)) (node (lf 3288686605) (lf 1080980466318344216) (lf 118760543928368) (lf 3288686605)) (node (lf 1744981) (lf 9150666037728258162766) (lf 1744981) (lf 1744981)) (node (lf 16309182643) (lf 945860937054306354) (lf 16309182643) (lf 16309182643))) (node (node (lf 3422724115) (lf 113260637044760) (lf 846758099980615700) (lf 3422724115)) (node (lf 1466533) (lf 9298122869240100470812) (lf 1062952873400959036) (lf 1466533)) (node (lf 138003407855771) (lf 122604674056200) (lf 138003407855771) (lf 138003407855771)) (node (lf 8389615723) (lf 945866978798223434) (lf 8389615723) (lf 8389615723))) (node (node (lf 8043618171440365453450) (lf 1080971124630487086) (lf 7231970443788607258660) (lf 8043618171440365453450)) (node (lf 139101174472891) (lf 9298275998224501112872) (lf 139101174472891) (lf 139101174472891)) (node (lf 7047258181) (lf 118757188689940) (lf 7047258181) (lf 7047258181)) (node (lf 2105473) (lf 6051198663690790535176) (lf 2105473) (lf 2105473))) (node (node (lf 1400995) (lf 1117012565295038554) (lf 846770192460939306) (lf 1400995)) (node (lf 58829979639883) (lf 7600923351756606799930) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906726059) (lf 1044957720237375526) (lf 15906726059) (lf 15906726059)) (node (lf 3440943) (lf 972886380290555912) (lf 3440943) (lf 3440943)))) (node (node (node (lf 92368171745412) (lf 3178857) (lf 1062926485121794060) (lf 92368171745412)) (node (lf 7315169293) (lf 7084306414808068325404) (lf 127557845188656) (lf 7315169293)) (node (lf 134704470319253) (lf 8855419057754612645974) (lf 134704470319253) (lf 134704470319253)) (node (lf 16980582645) (lf 1004418178241675324) (lf 16980582645) (lf 16980582645))) (node (node (lf 15944596496389) (lf 819744752848519196) (lf 945837291782946836) (lf 15944596496389)) (node (lf 16443220117) (lf 8855220874082240544808) (lf 8560235113882099269700) (lf 16443220117)) (node (lf 12839492374438441861204) (lf 860285394758287372) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2072701) (lf 127558314950736) (lf 2072701) (lf 2072701))) (node (node (lf 720662262378037388) (lf 963877535123947578) (lf 9002893903664964468772) (lf 720662262378037388)) (node (lf 1564855) (lf 8265006131814288850990) (lf 1564855) (lf 1564855)) (node (lf 16443547813) (lf 1004396186398179364) (lf 16443547813) (lf 16443547813)) (node (lf 17249018081) (lf 738665111853760520) (lf 17249018081) (lf 17249018081))) (node (node (lf 88859811120682653817520134) (lf 864776894657298456) (lf 972880885014036522) (lf 88859811120682653817520134)) (node (lf 15906414733) (lf 9298140900131284402234) (lf 15906414733) (lf 15906414733)) (node (lf 16980484325) (lf 118758665084970) (lf 16980484325) (lf 16980484325)) (node (lf 3506491) (lf 666609713886167052) (lf 3506491) (lf 3506491)))))))
set_option maxRecDepth 524288 in
private def p37996 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x77c128425583be0952129c1df04a5138628884e087ef0e841fb44238a2a108a210c5150841109e28a8426862b0dfc18a4455874611521a2c37d06890cfe1be833e867b0df419e421183ba0842106c1dd0419084e0ee821284af077c12b445d8746117222bc3a308ad082e0ee820a877f0e7c1df44b78a2612da25ac513096912ce28984b285b7078416d425983be09621e0c39f07810ef61cf83bc87730e7c1dc43bb873e0eea22dc3a308b512be28984ae8963144c25854818c1e4de2274c51109d1139628884e489c7144427144e78a22139a293c50f0a4d149628785248a53143c29452fb873e4beaa26c57b27d5510e1d19442a857077ca1545558aaa5132a05c1cb28154ec628993b08c870774321547f8c221902a3ec0d928f701941075479827251de43587ad914e1eb2151c20b0422166c15147d7914e1f5a425c7f710e2212a3f9c8a70fe542ce859866ca8eb184431d50b39036226a858d0b1216551ce0e58392a8e31e9444d546f82b64e6a14ec75d053a06e297dc06d0b420f028e5c0c7018600aa87ec5070ee6147a827d0cb2486059c82750e9a1fa11ac23390e8a1fb43f423992fa88b30e8c22c50b1a8de42c423991caa8df11ac23390aea8db0d5427c9452a8d70e0405f93a0a8d314e40f7546783b6165c9f8800f04214bfe239846b25fd51960ad80bb0371518e2b785caa8c31dac27c8f690382517e43981730f7320443dc545d82e60a040b85453838e514aa2dc6f1067d5166126833e8a47141c29143ad80920eb2a2bc5970b9550fe306860b0aad506643588a5914e22927b4c507038213e428f4f5b9f963d6c0b38f68a68f165c2e3530d8b0250628ebc0db10254426884930d08d24d1a8e6c7410e921c7222cc65f08b12acea1f8ac306922aca859d0b323ae11a48e65455a4b24344234927a88b303d422c54538a0e1dcc28f9451a7ae0e2aa27c3a10bce155aa26c547003e08421a0c37d0681512e075845aa8935104a2254478a26143c262544580c20842a21c5110a261152a20c59f0b361d72163c1d9058d50fe1a7835517d150f613b8281201950ee1d180eb08b150e63788340a86f0e8c22c5435808a01faa19c39f0b2a0ef29c7c1dd0b2e08323edd38f0fb550c60e4836528590d0e1be8342a85f0df43788342a85b05440c1542b8bce025c12b42a587020a92a14d429207640bc130906ca0774d7c12e903aa85340b4820826b20a54da613a9368a84f0a84a12c6190c2a155aa11d423260a0f34974542387a60f1c99054218ec61c32a0fc03b283b15941d3481b90ca206a3d2c8650f49506e1ca8169276e4f3440e87a790061e9aa0cc05303dd505e2a185450df94dee2d0937aa82b15bc2cb86ea884b143c0608424a8271e1c29454118ef61c8aa07c78703a60e4aa06c0bf01ad502e1b594098ef60e4aa03c6070bde18baa02c7670711500e0e78392a80315d42b7917ca7ff036c3cf53fd8dd61dd43ae53fb873e145428983c0a7f307449f047e98d861b4c3ae40db915e1fa206ac0db034203529fbc0c101a54fd69fa856b0ace4c4a9fad17d0ac645fa9f9c0f508b90c2e1bb830aa7e315d40f753d386e64f4a9f7c39f00ce032c1e053ed861e4dea9f5c04d03dd4fa6289937f005605340dc53e791861f6a9f2c1a3036a034a3d9c8690ddb22dc3d946eb8dda1bac2ab53e3839e4f8605f80d8a7bf44fc8db82191f5107be0ed81ee841f0774107537b83ba4dea9eec14709ad4f6e30382b10c614e4e28a80cb27254f66379844909c94f5e406886f90e221ba9eac1cf01b14f4e0e3838ca7a3012c072802aa79f0df437c860b0eb9061e05f81cf01a106160c2819d030d4f3623980df02114f2e2b081e8a793184431f53c783aa1f0c0f453c58be214d433753c383aa089c0f453c1908e230c3d453bf8e0211c433753bd80be017406793bb866a06e2441c89f11054ee6381866e8f231e4444c866e904b20944578812a76f15a401f8473074d4ed631b86350eb94ece23580e102114ec6355813109654ebe0e0819b0a3e1eec4618866a75b04249d5c7c90f47221c3d153a9824a1a549d3c13d0d764e963d7887111554e8e307863ea7431844152539f86ee048c34b830d0d764e763f888c311414e6e37784e48a57143c29553998d821b443ae46438b2e08d41888069042118f631e87430c85039e37c833e81cb039c07281b8a72f15cc2bc91a8a72b1fa44578894a727186c212512d87020a8a393c26b22591c96392873f0e4d4e4628a8424a71f230c444538d915e20929c5c3ff2325449e2ea85d3224d21063c888408fd720a444f883e8fa31f4445887eaa71320944578880a70f22c43e8482d8aea16042bd930e853f0e0414f47958f2a20b29c2c48327051f3e45787cea7070e741d653818392029c0bf537f825604bc015412d825a04a4015439386f60e4a9bec63f0ade19029bdc06d04214de628883ed08494dde3fc88c311650e2e1b9838aa6eb01ec03e802aa6e74dc4816827f23dd4dc6139827104b640ea9b7d00d229209b488f536da342450c13c901ca6d746b48a582792049415613f827320a94da613c825f24094d9e1e283d31fbd0b5e0ee854505ae084a9b2c7470e7e05441a05363a6c648dc31392b4a6c718943109234a6c3019403481b8a6bf0a0413b826b20594d76135827704fa447a9adc1c70711) (ReplayFast.packedGroup 6 0x4dfaabed39328565262abdc3f502b6139aabbc3ed2aed55e60ab81b8aaef1cfc3a1957589ce55ce0d49390aae353a40ba556f8f6e1ffaab6d4e90e1955ae0a384d4aad306a427355678b4201b41df5499819652629fbc0ab27ed5406a80838caa6b0df4a9a5565808a558ea24802aaac35234a43555f83520362aaec7ad10120e32aadc5e72721527e377949eaa7f0704080953f1ed155662439382aaaf095412885e729d555564288868aaa70e2c0ba95518f6e2032aa7c77929ad553642388670a45552e10382d5005555263c29402814f05340a793748143028405393e8aa470514a915547829a053c015554582aa06e2a91c3532a4550260e79408aa870544a1755418a4654fea3b813eaa7b17f4391553b848a477aa9cc6a30eb954de3048416aa6b1bd41a086598cb21d72a99c1cb0f0a0e4aa98c609052554be406952d90de148aa95c3590ece0e2aa94c4fb0eca1482a93c74b068554960a295238dc60cc2a90c5df04a5544630880bf0c82544406c551f8afa4e0a81ac271206954763c194d6aa371d9ca8b55198f0a1902a8bc38b0e1e545644c8806aa2720844365511846e4e82a5bc777296d543e43d8849093954360a9949eaa17528c31741158a4651dc09e40ad815a04540bf54ed8ee253b2a84c779294d541e14f82a50c2a095aa82c07101b1540e1c49501a94204f2a7fc0b9083153f637d84e8a9f70ec4a7cc69929ef049c24e54f5a03240d412d9048a9e31bd4a7854f3817a0362a78c15505b20d12a77c607056653b6a6388930c5d53ae0ae84e6a9d31ee445f54e783a2030406c54e582961ba419854e3a06e09fc90f54e18296135aa6fc061041d537630780c12746035c1fe9390a35f099c8d7548fa91e1482a6dc597041d5366092813ca9af073429454a5a94a04daa6ac15309cd534e3028416a9a306a406954cf828e13d437084d6a93f0fb427348cb81560724a6148898dc6232c303824511124f9c3fc949f0525533606094cb8156035aa64c3ed0e5b057437d84e68c6704040b9462d8c661cb431654c7837e53163b8838aa987030406b54c1817e44b2a5fc773071552f62ff86850e3952ee0b490cca9731ecc0ba54b78bfa4e8aa5ac14702e9526e05f949aa9674f5c29054b181825202a57c5710b9552b64468630a95705140ba48118ee62042a54c60507621062449c80f1125529e0e88528a94b1bb43d554a39122148aa50c7af1019527e0c98330886f051c370843709a95276290889190de2242a4dc6112259526630d912ca92f15cc2ca85caa92b210440c54938dc21352a48d487291f1c3ca46c89910d1522e1109146a91302ac0bf546590f2219aa2cc79710cd512602e805f037150f6087802a8f271e4c3df54278ade171aa0ec19b10f9506e3078426a82b221c29b5413a27215a48a554078eca13eca43540588ce43029eec125275d4f3630882a0a7972004439429d87020a729d7c507275d0a8e0ee82a2a77f0e04a13535b83ba5122984d0e9261140ee13a903a8a3f1dac28f48cb8ec6501a464c563277d231e2b593b8918b1444a3248c38702516245bc27d287922d6287941291630774a0a48af86e65012453c3952839227e01f941a911f1e1431f48718a124f72432c1d52795215e01f93cc871b0dcc1c6429386f20a4a1f5c39907d514862838520861b0ddc18641ff83ae07fa0fec1d703f90a3e1bc828e87cf0e641f3430986ee0c2214ac37905290a461bc829083d307540f442c983b20b22162c1d9058920461b9935a87130dcc1c4438786e60e1a1c2c37307090e9e1ca83a6887b0e6c21e4439873610e2220c39b088110ee1cd843a89af142426b44178a1a105a3dec8110f79203e408880e9003204440047e590221f923d8c8110f61066e438819a8f6f21c43db483590e220d2401c87110ad1ebe43887ae801b200c00647cd90061f323cec8030f391fbe40187ee8f2721943c9486390ca218a3cdc8650f35210e4328842911b223c4464833911e20ca410c88f10411f8644787e09093229c424481f914e207a44cc8b71169214645b88508ff722dc3fd47d9916e1f6243cc8c310f11e5e4618796909f230c42748479186211a418c8c310611fe646187f88fe3230c3f84887910e2262430c88710c1217e44f885e9053227c41447e7913e1f9a3ccc89f0f3120de458883690eb22bc43a478b915e1e2a41dc8af10751cf6465873c9183231439e487d91921cf243dc8c70e7921e6460873c8a6f21e429b487790ee14da43ac8750a6d1f0643e85368f7f21ec29b419b8f7e066a3dec7c103351eee3de819a8f2f1eec0cd400d8f2e00323c9c79300191e3e3c7800c8f1b1e34006478b8f160032196c37506590cbe1ba832e86630dd419844d98a12136226ac50909a9126e285849a8933142c24c449d8a16127220cc50d08310f961cc83e487d30e641f443e387320f8a21fc39b087d521e283851e8a37141c28d451d8a0e1472a37c51128dd43f60e390fca8cf08c4a33545b86fa516a1d6c39d07594e6e288939aa88b0774a22544f83be513aa1cc37d287150c60559430a8970e8ca2554018ae650029f6c5a127d94f4e3b993d2a90b073ca0653f38cbe4fca9dbc395276d520e0e6852aa7b314449ec53a187024e829c2c5732709039e1be80e6a72f16049cb42a187020a82153c381054d10a628a842884a3)) (q (ReplayFast.packedGroup 6 0x3c1c043c08703d132d66b49505196a3574b27c23f06fe0dec36b8324aa0b06d40d195049d3b17a410b8cfd0bd2085cb218de704c60b7470c44d785c2231cb2285e919463a746a3803d1b66021c0f48371842e387a043c64708d603841cd85e903ae0dc43e187cb0f9220ec3d28887087a10fc9d981070cda19bc34a81250dc213d40a381bd0ec21aec9d488ab00ae200c0cd878b010e135a9dcc46b0c8e4ee277ac37d070259726aace0703d1231e17088c71dea0f3c6aa4ef5918e01042f4821b10ca5914b2783cf1de9593e3e5881b1c1b11a41d34e079b9a1f2a463cd050bd2086c4638865007a351cb2182e72ccd231e68287c9110e381c4638eb29c0f37d46f7825b1c3d37ee1448e1e9beb0df41c085df2cb9231e4638db385c63ae2463d6451d3a191c16e82e11ce6351c23588c699e7020c26783e88bd333ccb258e072c9e37ec6fa8dfb1b66096c2f48e07079e387a6fdccf32c9636cc6fd825b1c5537d61e48df48bd30e946d98cf32cda17a4706566d99e6592c6d9827104ca379a706ccf32c9636cc67b82671c1917a61ff83fb0bd23832a5fce25079238aa703d66f19e639046d9825b1c0d51a615594be9c0f592c7034db3a8d236cc1168cf29b6759bc6d98cf32c9e36441e48d9ca8d359bc679964f2c4651a46d98d91079a32eaa34d46919e53836679964b1c1a387c7228de707fe099467e4e0d99e6592c138825b2cda33dc1ff8e0c9987331412d8cc2ace7194ca1b56718ae212049c1566f99e60dfc1c08235271d59b612d964b1bdd59ae36585c4acd3037c0708d852c8a3682a34c37f0702082c007837f070251a4106564b86fa0dfc1c082532c960942b33cdef04c639cab32c0e30f15598e1be837f01d20b6ab30c1252bb6597e9d28138acbb023c12c45e98e9e0df43ac837f070259742a185e904260064128565d86fa0e04139826704a6379ab2dc03310c95966b1688c8acaf225446447f7aa5a1fdab2ac56b03d1594e28680b903354eae06f93aaaca3210c3e5564f86fe0e04b26c5a100da084ab25c5430032084ab24c49f2c8f018c1df4dcd90360e9a6e2c1610dfe0dba6bcc6af064933ce6e68d791b8a37346bc96432c7e33cab22c37d06fe371e07a865f05b537166e2825b1b8d4e1602893848fcb181c14887e50e79590e1be83812c7159060298de18b024e0a6e6cdc705de37346f0963f04ba3712b1fc37d070254826f0cdcd04ee3782b1ec7990f8d55660289558ac5f58bc0f4563b8ae64e0ab1cc08f04a14eae08393ab10c958de01e8107275607a2a1dc49f287558d624f8595077d58ce32680e3087958c62be8481075955662be9558ac5f19b4b16c8870f9133ce6f0827f19e558ae0289382ac5315f41d656278c9219b2425c84b093958962b983acac470dfc1c0962180c2082ab0fc3750dc621e2b0ec7f11009586e89183c5224919762a283bd0cb958660ef81dd0541197622984b68cb3197432c56178dc61c3ab0ac783294d1a1633b86852849584e0e887830a5558460d384e8aa6f02e4a9b4183815607240c1560f82ba1bec27255898eca5622b06c0bb017a00aaa41c77f290522d63bc8528865f0514371832e83a7074c45a560b8d520c52b04c699024e0c32ae5c35b048a54922aac0bf0aaa572c9f1560789f605d2b02c1250d2a126a3fec7f30ff9580e3fd88c0ac03498c1e39254abff0afc3318302abfb4a2c7fc8223235157ee27d8b44abf302aca4255c781e600aa2aac317063a521404781df017e073cae383930e7e1d0c152855527c6010c03094450056150c12b81552bef0b3c1a055f5896a57ce23b84b6ab8f0c74a42808f017e0d74a8382570a86571a9e8c08f03be4f42af8c4f509e631daadac4312b692b36218842b159957be2188c92a97307040a384ef2972521aaf6c5ef2679173e0e085ceabd7048c09e55e982461a5c18655e7abce09fc13c9146abcf41441399020abcb46a49458271211955ae370956aa6db4db4af2827f04e64132af2d28104e24222af1c5ef0e21578609884b6941313b450455df8dc2523aaeec1c50279576e34a86b6abb3048cae640f381e603bc0dc55d78b620f6aaeac04900fd574e22184aeaba3011408d55cf8022006403f55cd8ed604560e28114ab9744b414f8619063a0c5ca2255c986d25022ae3d44527c557163c293c8a87b08d42e540ad8b7e18f2052c0ad03060604052943cab870df40a881b8ab8305441a155bf8f0a4e8a9bec73f0dea1be49be8556ab7b13dca2955bb815a043c015555b84aa184caad55b9885a316aadbc0ab01a956d62158c5eab67186c0658426ab6309946c055afa26e410413291deab03049cac054e586920914a7255ad866256a41c554bf848a0d24374814b297e56ae19895a98ff6201aad3c08f2b4b177c12a55a384aa024c04780d6aa870d94aa155a1986210ac606559f838e52faab7d57b02ba555c1a145cf828a1ba427783312ade05d22e6c5cd0a72173aacec0c7040e0a92acdc44309655166283812528b2148aac1c61b2b0556662f28256ab2f064419855958dc21c3aac9c29f049604b2ac8c2d52395563e419886c821f0534087817eab1b13dc0e29588ab1704c425a5589a90e523438655878406541aa47c765291d55feabf84430e921392ac2c3a30742138aac1c0cb0549560634c830aaaff110c27184b307ea) (q (ReplayFast.packedGroup 6 0x641fb55179e6a1d343a295532bc2545c39055e18dfe0b7438d82f105de39ac7a58d6d1b6e037c32484710ad600f40839471a8e219baaa9c74d0e8a54c639182f30e39280e501953114d213ec537553189de13d453955178a1e144c344867f098a3c92a82c4c91e49330e661881ca9a302e4a985387a70e0e32448c8910c6152b6624842d19094ffe2158c4aa7731d5c3a28640a70f52b44054f3b9e4a336c1ea8efa9deb018403f4eb981d61172680c5130a22037407080df1a2a340432f845c9cdf144c2888e6e996732cc6914ea98ca6510a737c0eb08ad34361d193f299eb343497d8cf49ccf018c1dd4cb38a2614541e28d0d07a60eec0318cb28e231d943884e5f8d2a04943b6838d10121eb442488a5027a12741e686ba9cbb2b64569c4ed15a5395e37d815d0685394e3b386e12a2d192e32586e30591147e28384f70cce147ca0c86b694130d8ca1c4a03940628245024e1188f60eb2703c0df0c92041c9ff82c89c030674a684dfb8efe529a6fac32704ad37ae02d81fc9b8b1b5c2e54db38a6a10fa6d6c83b0f3d368630f85c89b0b1d2c270484390861fb26b4c6ef09c135563828ad89a8f0d8c12b4d379a7e0b22695c2292295340e2658cff0efa1d7267fc4cb0d3e130a67bc0830ba60f9a674c30f0421331e24984c699871e9c0834bb9887a19b424986af098d1f9e343871e8fa71aacaf047c58fce1f4a26bd3870f890dc63e5881b008215b41d3408780b2021c1b884d7177233dc6814bb98ada010422f8bb91c0e36825dcc56d0082117c6c249518592215c1a9866e89af0164043845f09ae254467f8ce91a56192406f85e91ad22ee24a8c05906e215b4020808708be135c2f482f312a212446618dad1cce593c66382191aa9330e1799643198638047084d318eda34961c48d05810a1ada661c0df2c8617a43248bb9042e086c10c8e412c9e330a4a8d6431bea34da1b8c08708be016426b8e531a0a351c4a880df0bd20bcc75c864906e22ee24a8cd47007a39cc4a88d310ace36cc75949519ce6394c6a380df007a117c3e587a5021205ac75440879a4a021c4a88d469ae715ac32481e9058e34fe06d87c292a301644a88d3f08e23aa24a8cd051b8a135c7298d051ae6590c6f780df06fa0e045b882f305863ae42b5838112a20df45b8803d0bd22ee412482471ac53716b218def1bf617a25dcc03d0ad62ee40f44d73ac8637bc2f4837f070237ec5b14d3f85e63ae2043cd2500b2135c0438ce91a7e15b402085e91c0e35a40f44d6383ae07d40fb87929a7f11cc695c2f31a55021e0438d3f08de35ca69fc0871a7e358a6b9c46d05e635ca69fc47305e63cea650c1bf2aa5021eb2180871a6e590c6f580df0ada01042f482f31c2219245dc81e9042e379a5dcc37d06f61f2c3e487a5110e04246e2866e810f2ee42f482f31b5a399c72e8cc7043234fc7378ca10ada01041c083c71cc2395c70a828915f20c8404384c7093e397a72ece150bd20e0410b8289047e2be25dccdf517720bcc700c25b1c952ee606f856d00820e542f481d706fa0e043248e0703d22ee40fa81f703e62dc412382490f251ed645287b49beb096c69d4bb986fa0dfc1c08bb9048a2d8a6dfc0e30c9a10fa692c0591a4a340c6df96431bd936fe6df82671d153736b29887c9b7f37d46f6825b1c3136862f481e9042e3862692c0591b4233de131827d19ee58fc6924da180b236846d9827d1d6536ce6fa82631bdd36b61e78e5c9b4336846d682632c8634da6d6c26308de590c7004d318bd207a410b82631a6136862b680411b0b17a41318e0703d2085c698d6431bcd33b636b85c497ff1db435b838d010b203c456405989ae362c676808500b12ab65ff8c0109de2ad202ccd85155a34c402c8db29b3b221c442405985f236fc9dc86490ad236246d080031b3a01626d0c3290c920b2406d88950cde36763828dac955b36140d181ab01f20c0c0c08aac8fdf0b243f787c0955b2ab422f84691b42369c36784c7093e3bd46ce4d7d8eda0e32556cd8906fa0decb218d7d065237343448aad06aa2f826e6c37d06f6373455a8357155137361be837b06aa0d6c5f5408589ae362c6c2950506fa0dec17882f31a6236fc06f803f0c92373444d87a502120584042836e9b9b15a401f837d06f619bc37f836f02c204243d18819074d02166df86490ad200fc37f80598cde373444d400d83ae021402c800caa0b0bc41798d3108e636fa9dcc46d1b593d1e2a5868c9e1f133c21f4ef5878636426cbcdcd0fd9135e26b82df1b2e0b8c6df4d9789ae0b7c6768d971b67590c6be4d9789ae0b7c6c58db319da3bd4b318d3106fa0dfc16d80dd2c8a368423386471e1e365c6dc93b91e8d3bd6b228da108ce191c2a58ef51afa54146dc965d1b2d599e3c5879e9b2f0ff46d68d970112175c267843f0fd60fa2b2ed66905c234c2a82c54b1dea35f4a828d3105ce09ac6c45505ac8a368423386471e06226c33787031e8f0b746c44f0f9e06226a74ec66d28e204226d9c4d71b6615a416f8d8a9b67135c17182df1b7d135e26b856d0ad636ca6b4c21719f933960208d54996b08640f448c7836a068c06b44d789ae0b844638e9d008232d46b48ce503d21f2c781c81b276d33961718ce507a23c0a6b4ccb5008259141718d69195e3c3c0438f469ad30104b278f2d1952) (ReplayFast.packedGroup 6 0x18ec3118af09a8b35c400687570e8a144469e863b0c46324a6a0cd71001a1d5c3a2850f1a7a18ec3118c989a733bfc5784aad805e0bd46758ed305ee0b7c6bb8d391ace1d340d68d41068a2ab41778d44955b1d343a2850f034a06b428883470e0a0ca40c0872115593c4e071864d0fdd3b4ea26857b0e9a06b42ef808f04ae3b4c1a082eb1e253b4e2ef808f04ae1d5c3a283631da53c4e04795a50bbe1d343a281a50e4254443004ed38c82180265ccc9908563182017c00d005e59747698f1307f232e47908f359cfe37ca792ce7f1d353c861fc800d1cfe363c17d82691ced3c4e7898f21005e59741368d389e433c4c769802f2cba0bd478dc26d1afd1ee63dc873c8cd31c043344f13801a00bc6b895531dae0f1479582e91d6d3b4e017965d1da63baa77fcc9309de3262775c27f04ca383a769c00d1cfe00bc1fc82711c453b0e07182c89d73163402b822103f93ac618082fb0e3d3a162ef82569cff0f4c1e283cf1d8659dc6694e7b8b1a162c738cd7b25f6365266bc1c70ee60e349eb90fc805f00bc42c4cb99a96335c6a7967707a632e266bc3c51a9521660068d570792353cb3b83d519712096289851105db11d4b3f402f85da2164017882519ae0ba4b3687450ea61b6428785110a2a3c2c2678c8f18aa37562158efa99af00bc66b800d1e7659dc7658db787923bea66bc6af0a1e144c24184c0904b3b94174c4831d1100be42c82ed001a36dcb46802f072a157c01d8e71104a3b8477984610c8e0e9c4098cd710ea07540ec8d9b05d2396a66bc5130a2a16342c58dd525f63b02412c00d0abe20941e98cd6904b00ec2308cf3104a0e9a66bc00d2d1a335cb3b83c51d8d39c642c82ed1b6e00bc01d800d0abe5a347388f1b08da0e9c40c88872d1a3c6c29a96829ce30bb47388ef310b236dc017800d0a6a00ec2af84611cf539c642c82ed1b6e00bc01d800d0abe11841d38813107611fc73f82e11ce139fe29a82ed10b236dc0178461007600342af8e7bad0a0e9a017c02f1d313956267839919e620ac3ca88410f7e002421f41638a2614542c6858b00ab374497d8e94805f3af4b468ea108c60034041802f1d2a0f346658e0b1ba2075c02d82e11caa058c01c82f51b1d00beb468ea10106144c28a92fb0776374402a806303ae332c017816305c239520b1c39908fe038c0b14db79d4a0bb442c800d0abe00ec6db83a7103a1f3473d82f51b56086c4324e7b801a39446ed8e0b1cd70f3466d4e518a2614546ed92fb1d95382e0228dbf84663bd26dbc46d1e6135e628985151bca4bec76d4cf78a26144475c485990b233dc3cc4d6d80c650d2691c50f0a26132267bc4831e4132b666f96771d9d1e3e2bc93828c97144c28a858d0b16377497d8ece85db0bb4325878f0f3121667448f2090a711847448ea48f77177c30047a18ede542a3ccc09b08051e3e2be962a8c973a246b042ed85da192c6a282751a79192e17e8d3504e234f223fc4cf1b7d0bb623f848708be003432583011b1e36c46d28d9b0abe00ec1d384cf102620ec6df82ed1b0d192e23f848708be003401c856104f60bfc73b8e851cfe39ec26783a7102620ec6df82ed1ca1003600695171e4a143c2898683099113563239471276500367a587570e9a1d142878511001a3ac426a8f251e6a545c23a8f131dfe0fec1ff8eeb1e8a1c7431c84cf0e0257bc64844d5801a3ac426a864b1e491e3608487a10f32027a325d6771da6348c2878513034a06b42888515098611d42418f351e2635b40bf81690c963bac2678ac907622b6a325d65d07f2382c1368f4489ab06dc0d280d282c721043c740b78f1a20a467b400d9e96003422f8d78801b003401f80411ada0bd46db400d9e9615a41d38819110e003432380b70cd9040ea0c86ba816f143c28986af2a09003605b8f4b0ad20e9c40c88871026036c40e8103195a144c28285111e260e8c9f98e6b001a35b4b468f24801b19243d38569072a215c06f866f0cda06f40a3864b05920b1c27a84d506a6048c42988590fe620043de95e9001a549205bcf4b0ad20e9c40c8887103a1e9c40980db072a040c65685130a225a1c78983a327e639ac0ec86491e6a3c94b468d6d10ae037c33681bd02c60b1c05b84fb0cdd02de28785130a0a144428a8c7d18a2049cb0280b710921eeab46c4791cdd5a2e324866ead1304940e2876528f2521ab43cf4b0ad20e9c409883b0c8e10fc0708d6d1b7e0b8473556859032221cb41c50f0a265a0633686af099100062e9883f108220a440c83e90002229a9fdc06327f535e623984671af235b2b3fc457288659f6009853d270559ee23d8ea8acf31b3ca2356778a26145473356758f222062b37c42f18d959b623e8e6eacd311d41d656638a1e144456c8c7109de31dab2ec5110a2a330e04b85e707ed125e01f8cc3276d104e24b8495082a104ca0e55179e4a3a262878513098535e67378f12816f02cc05b878a8207040c79a850f0a22545c50181a5035a35e417c81809af30bcc081c1031ada3d2c79a850f0a22545c501811705e239bc7448f130e0a118c53141039e963cd428785112a2e280c0b081a5035a03e4238818105ba0bbc1b38e6b1b6e037c324803d0ad6040c3cf87a30f4a036c3e4889b058e07a43368305042a35e2af0c5130a223432aa9c5130a2214541dc83bb0a86)))) (q (q (ReplayFast.packedGroup 6 0x13cc21b4e7b86aa39ea708c57d1c210cbe1a9832ea87711e4a1d552b837e54aaa94c1c12a51230e37c88c2a83f0e54a0f5483808e57baa0dc4bf2905377e060941a8b0f161c6ef5691863a0dbab47c26f04b6480ab46c19d0352035a8e7c58b0b1a473ab43c26f04b647eab42c3c9079e45cab41c3c9230524ae15582a912555a060a883449b9311ac6e4567faa0e0942b3ec3f1018a108aac5c6ab2b1559e62c885930eb9596e34b830aac5f023c045912cac5b110cabc56098c7a0ffc06a55ef847a4fc2abcc15309c955360e68526aa2f01e4aee55118ea21d2c330943eaa1f14ec2b783a907ee1002a82c5470a7e171298cc6f32631511ea2383d107964ba2a23cfdf07863f4a98cc153089e139232ec01b025619722f0c5e107ed4bb62ec856f0aad4b9e2cc83bc9fc31d643a88513025e12d47eec06703713f5e0e480bd03713f3e7e78fd725da0f347f04fd79f9e3f747e883c91fad3f3e7e792ed25ce3f827e7cfdd1f9d4b9e97683d525cd3f867f092f4a5db0f449765181878a0f3c8c041fd8b1a07f2976c3d3078e4c627f0c3d507964bb27eecfe11fce0f147ee4fe1879e0f0c7f0544385c20b740c053fb8bd2086410b8cc4a7ef145406081b8a7e7070c09c48e589de521a471c8e311ca155a9e1c85f107d321e283850b190d4eb6603842f18513c8630985569e1f0fb4779d5770a5206740d084e70e964e42760c5ef0ec618ba73dc2b9298d39e604782569ce31d0c3a5871c9cbb1dd436c4df78a2255e26fac1d101ad37760e493f69bb31d5c3a2863e9ba7051c6e94dd7838205ca6e9c1c102e9373e3b595da9b9721cc40793d29b9300f426a4db39de6597470942c78c920b1a6bcc76b038a5534b02416382c636dc02a4d3d81c23c3a691c16905d300f49d681e882c7058c7a582e899eb58ac42c4cc19cba2b52652c8471141212e3b594b88b4f133c6d98cf28b0f01541e48dd688af08e403f42e980aa0f2474d4163878a0152099c4651e15015609982e902c6157c02a80530ab24e0c0b1855d1af2157c2c3805482c7058c66085a502660ba431d80310a26145467a845f08ae212c6bc8e5108ea376465292fb1bba549417785a6994b3b3ca928ca49097541422b45878902394222bc16319820f4c02a42e98a261454738413399ea115c6ec81331af2191c0b18cc10066089c2b0850f0a26117c72881e90f92221cb4041338b4a04cc42c8d451ca104ce691858708ae37640b18cc10066089c2b082e305d24eac0f481330f86036c41d884a88af115c6bc8ea908ee394222bc5130a220e8c9f982e91a7a372422f847308ae510cb3e80549b93058c66082272cb61f244438e510c921584b414d3d8b4a2164b468e5080ab144c28a80549a47117c67ace891ca1212e32682c7087a582434c884a8b0f038406f85871bb2197c17445a78a2614546e74163acee058c2d382f71b29169eb3b85a71cf209bc71345a785e6058a2c3c5130a220374070845d1bb10bb61398dc882c7161c2a38d7905da59dc0b142ed8a26144432386491bb24fcc1744163a88e36540ea8dd300c235e42ae85870a92151c2a2854302c616941768d23005e216467a804519ee34f46ec8ec1073621d42eb8df7011e00ac06e80e90b4e0ba2691d4471b2a35e401e8dd30aba389c11281e90f92221c728852d1a463a5435784730cd90bb66e9855d0f862254176803d03d214b474a8ce988e632762d9866c8d67011c03f45878b0e33a4174464b88d619b22d3d65d1d820e64047858981b6076443a82c90ba237d22c3d3fb1ba63b4c2c394471b29161e1768dd30466018428985110ac200f4713822503d21f0c06d95110c8a19346ec845d002601fa299cb5508562cda176cdd30b4a382c42c42e98a2614546e541638b1616342c285a51ca2169c0b18f211ba614b466082ed05d22162296c0491b7d0bb62c5858d2a2e35e472885a702c632742c485870a5a14cc28985050a2200c43258e7b27861f0c3e587c910761e9444386b305da3762359c0e108d610f4083843f0cda19bc09286b30dc2543a325c58b0b1a545c6bc85851ca2169c0b18f211ba657bc6ec846b0c9557be116850f0a26144423a84570036084418d84c48c9716342c585851e423294a8b8d790a5a192ca92c16b0e0a1352a8bc5a702c6162c2c695059ca23d2e24096788b4f162c2c68f4b0b4e117c23984691af23aa46ec45a78b16163472885a71af21b3ca825511860a0c3c72c80df058d54162c5858d1a4639422d3cf4b007e162c2c685850a2614542d38e7b07a60ee466094479ba608e4a0cc0471de932961778e78993b144c28a8ca525f632727a5c58b0b1a39442d2863b10b239ecb468d45008237646bc84670b4f14b429985a70b5258ba7a2d62d03d133a6b3b8dd3046601846744f3f807a041a6e7ce7925f6373a763c8830be1372e72c92fb1b95376628985151bb24bec7634cc18a26145466792fb19813c86289851507713bbe113965a99eb144c28a8cf49da708cca224e918436089c6604e7b8a26145473d4d67811e09526a2c6cf090a511a659ccb31a11350603095d49a7b144428a809107ed34461e28ea499f733ecb2e8d1099d73d3c79f87071d2118ee17a863a955b3bbc2678f168c77359c5568d7105ee35dc380874d0e8a1c740178ceb1a82351427780ab1ae200343ab87451a7a) (q (ReplayFast.packedGroup 6 0x5ae2b7acf8304c23dbab79c27904c2402ab78d1932dda09e414c8d67203158763b681c32c395bbe738836eaddb464c1309128add7070cb74c389010a1aeab73c61b0482080c14c92e72d475a8c130912f22520f547b74bd5824a048c5ea56e58d2e147a9b3cff126ce3f4ab60c1a92d820a7aac9c06b094e0efaac8d591035e564aac8c7590eae1d440dc959106295b2e60b8c2909e230da9ddc6670dc256327f0cc2f05562eaa1e0cfe127760f02a32c2b505522e02885cb5528ca2caa1e0c61b0eb21d5c1e093ef00325b2a87cd10b21f13f8630d8fe0a777186c3ac8757094e4b9c00c80c727755b8ea5e84caa217189c312910aa1f343ec31190f8ad370724055969aadc3573c12a56df8d2e048ca0e56dda33e087c88c56db8c8606e2b6cc1c308565192b6bc06100be0c52b6ac76b2da7071429156d181aa5b3e1fd8422ad6314ec29c96b0ad9b587c45056cb80d64eeea8393bb053d3f8697383b90032031cb628fe0ad9301fc3ac875700325124b62d6c512615b1e1888210ad8b0cd4a8356a3a3525a8c7c156c3a2fa409e8138f82ac3b57a4b0e8388ad5f544c291539783a214ec29c93f92d5d4a463b49290a37f46fc9cb91a8ad830cd404a9506a37f188c8df56bf83865192b5ec80f07115aee0e08f02ad73023c14f56b787621272b5ac1c728c95a6eb4d96b3835e0342b58d3e32d5f0364b55c0c10c395a9e1e683d325dd5a7e87e93d7102151963b9952f102115fe3749464872b0bbc0f6c3950afe07b2781c1030a4515fe78185710afe09dc8b6569b8a7614e43ac8e0101a24fdc05f861caccf1b3c2654f0384ee3c0aa01c6970d754e5e31291909e073c0c3a587430e3e45b48b8857322be4e5ca0154eb82ba13a2a01c74328061d0ca75966716ba0ad461b56678e0245aaab1c063286553ae15c85ef056e500c5975397847e3dcc971c3d122c9438618f85cc9e0715d42c0853b05ea09e413b826120d64b8c95f90e1240639e416f8327252e192406f8f02867705441a041ed872a07b42b8857f235107b61ca833b03da46a411f8f83272e409c8be52918d2e18a435d9229914a222a813c3d1232524c605f829e86771d2c3a1871f072a4a4429f853b04ba24c4b509131011e39e486d8255223a409cb55833b059e155491482b50eb21d5c595821d1f06010c0679562a04f5a843a182b701565a7a498c25d04ea14ec2ba8931211a489c15b90271cf14b0e436888d0c513c0e1648f030fd94a46970857522dd472615c82ad170547065ad82b9165946fe3139192a1ab02fc856c1c901b124d6b33810882fb07240be49318e8624c449a902785be5aaa49ac74b0e865a6cb4f493192622d741a88b1c92630ae4b4f9473165e0d4458945ed824a04521cac53d0a761d2c3a183950c4e17b449881ed2d4209dc1309121011e095430d83cf22be15f41d483fb0e3e45c48b591630e0231ec630847108c6103c8b4909922ce50ec8b049318c4e169429d85390e961d0c0f6916f04ba5a84898808f04aa186c14c8241079e45f42be83fb0e3e46b48d391890e0a318420791870fcf018c1de45ed872a1f9c2f682770a7624c4b5083fb29d524c61e7915e8bdb09dc3a587430afe1c7c17a85810a7609e413096a70bda087c81382df215917b613082790b02189c49a893116ba17b486a83cf20b9435617a857f0b0214ec2ac82df215a16341e792c323ea43549488e790c92037c19387eea15b42b48e091c9236246fc9db8e790c92037c409832701b60b22b53c58121b647ce1e791f48fcf189c3a5874323e645bc12e96a12262436c88e821f01562a241ad87e716b947ce313853b0e961d0c2c0857f05ea1c7cb53825d05be47ccb558e792d5b50ac20256ab8e961d0c1a0819d02a20e4c91482b5186e0d6c560522996ba0d5c59551f3a17648a490891f3276e192406f8813103a036c3d382c9069e215ab54c64901be0b22b53c581079e4b02b52c61b25cd5a8e1e69186ad435a8413b827520455a86808827922dd436e29d853921b55a7e15c94032d3953ae3a587430e4645ac8b7862304c244840478e7904aa0a6488a821f01562d7454484f529d62d3ab4ecb2f06b629fab4dc1512d330b7c1a0569587a641d296bc1c901a1470e06f82c6872b0e548e1827725ad4be697c83d31fd54b5e8c9858104724bdc1e98fe8a38745942c0823925760f4c7e34395872a470c13b827520fd470e831827925a9436e14c820f003209521cad6972d2a5a6419395e7072a09dc8e1821f21b50e56047855923aa464c2c685810afe4bdc9a082f505be0e5487d92ab01be4edc32485891025436e2ac91c322ca4b540eb858d0afe188c96b82f505be24d45ae90db252617b406f86490fdd5a6629d8e792bcd5a5e3a587430fcd5a562d2853b0a725a54107861d29be0194036842307f63f3ab4ac2992bcf579c13b825d2439579e96a826123f53c4e1cd8f1289ab11ac26a5541838a55029bec74b26f951660e29458aa970784aa5552588ca5492334c5630cd1383601f8e0c8a3f1d8428f55df89da577a9d5c03d27555796af395e4abc71d8caf156078382581aac6c7652b1955be37d956ea9df1dc4a77488986a222229add62326b54bb62c892ec91cb07044724dd389de374ab49c03d03d134f62328d3caca700ec1d355f186f2594aaf7c4ef2be152a621694a8886f) (ReplayFast.packedGroup 6 0x9cc137813f042a078c29f85590a725d24a5c824100f65c6c30d80bf12621f9c81580cf21f2135c01e862703d24774b909322a05740ac836907905e237acb8c87cf007a4f1a26bc53f0ab2033c87c91d5263600f426b571b8a8207b4138825b04e614ecb9c971aa9730ae4156854103da096c139813f03c608cca5c973aae9308fcb9d861b2e9216943018319272e5d2e618929117895d269cb9747885a3022ba1c0a902595d062a0813f064215040f6813f2e820c74ba1571bae36359c9135743838a1dbc15c827303c610c4b9f85232e7221ac3d69743048201c4aee974582460c642d68bc8ae87096c13981e3046652e2ba0c54103da09cc2d2973f838a180cb9ec43125855cee9cb8b7eae730ae415685ad17054b0e3b792c30a455cde3b98114ae0f1a2cb83573581e206e2b97c0c12e5d5cce34b8123274d43e63ac875727a243e2b98c76f08620452b97c08d01224fdcac98422ae5b1dcca81572b87aa480ab94c4cb08861322b84c4b702ba055422d56d1848214e4b8480c12da23f3ab93c13d274a1ada26bcdeb09ae07a2b92d0792e470f2483f4f539ea640cc1e69038ae375c6c846572189ae37aab8fc3c720f15b3e3b4939eab2301040f44f8f9f3e48741ea83d11f1d52e61208299243a189c91353ad9ff24c3c1e39322a67b3fa499e83cd263543ee9138f9f07a648426f5c58f1bd51f1615f8389068e0d0209fc7c5027e073cb7f50db837e0d64457413f8f8a07b409f90da90a3214440350db83da519413987c503da186c05f827121b637d4299907ea1b709c415c861b164210b483f47c58f8a07b43a181cf072614ec29c85550c3a0304b5881e3063e0bcc2e696cf0b053e3e9138573242137de0a395712b291f16b8e946503da096c139826f01565c7c87d94b9044a085c15a8223185e2b047c780a3019e010c05f861b013637dc3e291dc9bef14fc3ac874b0eae1d0c86d935b00c24874096831b005630d46fb884b27593e3e7cf90db1f1d52e60f6946501565c7c87d8a1716aa519430d8b37165609bcb6c50fb8c36096c139826f05720adc8e08b2914fe1dbc87d81c1017e026c29f87590eae028c054972103e25b04a83959103722c1c08e937f164a1a64a5c8523164e21ac424849b086a583ab90d21d21b6475287dc53b0ab2033c5078fe9243a00cc73c8333064e4aac17882f321f64d040f480fb1a6f192469b571fa8ca186c12d827304de481486d91c7042e5c7c29992d4ae3f4b548e0c2b923815c763a194a682f31b5c2e6417782ee06240bc47b98a0e1ee4b03418b8c4e4b5209fc21704e64dc413890db205504ee09f818b02755c6e313907eae3340143119006ae2f06440b9547386ce51cab01c6e32c055c560a286e32dbd5c4e139827120d9523627d9529291a578a9f7d2fb27de0a7ab88c3bd018e0a7ab52d6cb00da5a92b55d40d2d555c160aa9374ade71db4a8151c1964210bc59450e1985e2b044258c28a047470415a82b718690e5615c82b70bde2cba1c7d6f3204507b60f68395071e08fc87041ed872a0e3c0f682ef2e0a08fc2e686d726d95c161ca838f047e51943e281ecadeb4edc06f91d7058d1f1611f96f4857b07f43e282bcadff14ec29c94852d575aac06b56f994ce0ec452a55038386540ab64c3a907830c84265438f83da0bbc1e0936d072a0e3c29c807b03da0bbc1e095e5231e0f24b6483bd2d1a1d64ac993f703a20c8426582f32e0d5bbe02d81fc87830e3c18e81ed072a0bbc06680cf071e01f403d82330a7e14ec29c8759078218746b396ed2df20f3c1e497052dfe5bf42be959327ee05ec046802b02aa5bba1e0c53f0a721d643ab96c112620f040dc808f26fe5c44b41d18d2d06467ab88c7430a52132426186cf2e0f0ea42c15705ae2245f2b7fd12504c2461ab78d17d04f2404ab64d01504f2461a1c7c53b03da0e54b7896c9071e14e430e80c101ae5bfcb67c04300fe018cb6756ff83da0bbcb7f56c9a90a010c05f838f2d915bc60f6839528ca02fc30d82ef068e5bc4a3280bf237e035c8c781bb03a25c14b8356f5817e5bc606780432d933bd4b64550f879e404a8c7d19304f240621cac395231e543c2b9853b01aa359cb7a96ed2de20f44b88c2612245543e8c781ed072a543ab73cc35178e30bc34b876b1e05543eb738235126202fc30d85c10ae6035406c808f033e0bc4a87970f9efa46341e89178aa1f4e5c2b9857109961324a87970d893e123ab7dc42b2d3e302aa87c751096e110ca8756f1a04e5002a32d46505720ab415b8af4adcf0d1c2e686d70a760354b738d672df95b9e9cb861b017e4f8c06c81bb2df65bc488c9706a31f0e540f696e7231d5c2e1e69014adcf14ec12085392dce187406082f30b065b44b84c06d0632084ab80c15d0689463eb80839503da463c1c796b0adf35be48d4518fa31e5196a328b2b05562bfab65c06d041d3db67b6821f1f01463e30d96f112625b0405f83470a761d2c9cb80d501b239e40dd82f30b060fec1b183a909ce5c1c15a8c0b185e5b2c215918eae0f14cc88556f18a764e5cb7885332e0b0ad4b81cc0b085630bab63c0692d8d5c061ca91beadff0bcc2c1429d8e961d5c3a187510c860a7288ccf7d043a4462b7ed1a104c244aab7dd18d0c4a4682811d13104be408ab7cc261225d5bde8c996ed04f239e480c56b98186))) (q (ReplayFast.packedGroup 6 0x45208fcb2b0e86180c81185b3294e26a44d28071185e0714215876b1e065c8cae685232a825b9c97a86910d2630840cb811f0242219c01f87d32b1620c42658417088630a41ef83e10f2517b60ce84e481430c8409f81ed24260284b8e853921f2186c3f38603148e295453a8a710eda071c215852310d6219c42488310bda5be453384190d2a065cb5b45ed838e1db430d8a550856148c43588a5017e01f403d85790af6150429f8759063228d4a0196b506920d54137825d1476281cb0d824b03924fa2050c3210e86529cb9f861b2e4a484c0f68071027e1d440508bdd17aa325cada8c8b0ee617b25eac751027e07b490997252e7e186c0508bdd0a721f9c038857b0ade2f52ba0c26f04ea40725eac76d06322f54a81826f2d05570e62c972319092f7629c87e700fa01c42bd85410a7e12d408e937f17ba325cada973697bb01c43b6950304de09d411996b92039028630d80bf00f601c42bb84c90632028464b95b517ba2eee0919736814302843a5874317b2048cb79834706ae1c8464c40a18eb21d5c552842b01422f3c566812306aa5bca552d6bf2e6e57641a4811d154a2eec0e495c2ae7f07b403d972503860aac9098071027e15e42bd853917625c743b68fe12e7e0efc5cf812527525bccb9b826f2d095cfe29d85390c3a030403d82ab00e21d64b9f831916cd5cfe09196f306aa028454d5725ae3a5c92b9ed17523215c961909724ae771d942ff8c36ae4b484c61781ed00e230d4b92861b181610acaec8319178d5c969098c2f186a1dac0f6807b038a01c409f85790a725cecb928c21077e04949d48115079e0f2497457258a7614e430e80c1186a1dac03d81c500e21d64b92573b8a7614e430e80c1242630bc61a876b03da01ec0e28071027e1d64264972586322f1c091813d0f5a02844358ac10bfe521c27d8c36ae4704948b99721a78204f2b8dc4fb06b25a7a909c2b92426519430d81ed2e3604fa050c1c90142035ab8dc2b71642283c21682b700e21d0cb9090232e361dbc08a812306362c1ab90c2b70bd61d0c30185ad2da25c6ea538b28ada310bc0e292c2ad3709c483d5213ae3a484aa5cc0f9091d4e5e095845aa4270ab415c921308622dfc216861b1811484e09f82b924260c842f58603186216b498ec3192e95484e0f6813f06421dbc15c85eb0c06484c52485ad0c52222c45286bb0d2e0c6451852138ede0ae403885eb2e7e5d1408a51c1a2ea096c90983c52415460626b94b8a2eb46048ba41eda72e07b28b9c125263907b6b6891c103da45cc15a8b550c362cdcb4d8a8906aa5b6450b571985962822b68d397238245cc59581ed0c36302c09f8c2f085615bc2bd9414ad9f0b2ca598a08a82b505411482251ef152ce0d38314a6cf048cb2d531b82024fca8e0c2b9272e0adc8b98b2903da186c8e08b21027e15bc2bb85390e86180c3a893672d361b6453f81c126364bbc1d783b910d6219c25d87ad10622c8c50784190202065c09c54ab83820d3ca55542389ce13840ab9436a82b46441118fe6a6374c6c09f53ab8b5a071c9615367a2e607b430d813f0bd6180cb4d82b7204647045948a7f0b5a070496148118ee652cc4085325954a2f1a98ec3b1093b1a5424e531b8af215bc7e74aa5946a2f6455283552d7d1fde0e287f6a5df1dbc29152a1a82a19ba8eac5ad258502862a0853f01411fde3fb95e8a2e704fc2b7857903da15ec12082030c364b9c7e750f3a8464d9a83cc5ad2d9d07b60f69464a0570f4c1e691729f1f3de48ba83d32321135e15682b92e725cfc5bf41ed8a7614e430e813f0af615bcb68413f8a8204fc18e84d70a8207b413882730a723e3c815861b0fce41e4b8c97232119135eb8c85391f1e150409f902b0c361f9c05f807d00f6135c0f6825b04e6085429f853b0eb21d5c06791d5011e39e49e8937502aa03cc0dc80ed26fe09ccb8d8a5514ce0ec4991931b254243cc98e93ab079e11ac977857d26495c6e15c8a3d148210b41d8931aae333e3c2a0823f027d5bee18e90f9a1f252e615682b9144143e652382ab14553e3e2a0813f063a15040f684d721f2186c1378f8f272e291c52a8a71278f10acb5a4f8fa1f215040f6813f09ae3e3c0f182410b4a09cc05f82b90c064e5c06c8a4503765cf27c7c27304b63e3a26bc541027e0c7426b45c180820e9a26bc5392056186c2a081ed027e09bc139825b04e2135c2e087e7047e4f1cb92908ca78f08cc498807d00e202fc2a0853f0a761d643a58757019e023c73c937502aa06e408e937f01da0d04190853b1cf2186c17983612e3a13249e38c2f2de6325a9e3d3c7266917060f185c11f1e09022e0c5c10ae216949cb969b017e03640dd94b9185e325c3b683891012229435d96c98d2e0c645ec54b9817e03640dd861b278e5ad418c96e6a78f1d2c3a196fb08562b3427d871d18c140ae2a081ed027e09bc139825b0a7614e430e90f9205609c411f908d0182035c83f81d1079e41d4b649088a05708fc03e807b0182150429f853b0a721d643a58743019e359c8159205244e0f3c1e49211243e485c2be972f077e564c38e937527d24fdc0aa9690a1f315040f6825b04e643e28ead227242e0f2490e4f8f85323e3a87cc53b1f1e359c06a44d78a8204fc1908541027e0c7426b502b9ace487226bd74105720ab42a081ed04e2) (q (ReplayFast.packedGroup 6 0x5d663a587430e415d5e0de948710d621a43d686ed2e2f5c5c09c57558e961d0c1b6871e8f5f1ebc45585ad0d755d4e2c885c4a95302e4a544f218c2e3c82ba8c4cb27615d3e21592f4ae9b01c48565749889e04baba2c2d1068151de3b086670d6d04de27c81010a3a51dc09b573f8eb21d5c072811aab17562c8b94127914a049c33195daadff01c49d456e789765b9ab7ec74b0ea2111433d8660adef16b4a015699889219829cfc2ef2d311f1634b812303864e7ca0181f1114222b4a8387f1101e1f1418556ed8096046a195c6630cc103f634b812303860dcc435886710e61eb43f988a510f2203c09c813d061a0c2ca01838901fa015c19581fd0fa20b22b73c445025f12cc257812f07795b8e1d1839f095d5b760f083a30cbe155ab66c09b0809126e021807e824f1a64093874b0ea221243f9849aad77071408094791ed1586e8c283c722f5562e34a884711421aeaac0c44509955506111919ea97b077c0ee89308d7b1af4b6e51dba6fe12d235ec2250d79126e24d9581086a1cae15f86608d7b085c8ed46b98d7a1cac35c46858d0a39c2584cb0917092c1658282a905562c8a508ca112dd9322e2158b76826b10ac59040b38d2e1dacb5d40ad815a028464581350c2218f42df95c92e2902b60508c8b026a02cc3088a2f055202b450d52138856070427c9212a72f12d49cb84aea437024c12a4135826a54240508611026a17e429d874b0e86486c2de85752dc654da90dc0a1026a17e431e4135826a02cc05086111f1a16fc645863ca3834704b9e825b24353e367c682ab05522cba7c6cb85056a2c0a09ac1d301423e34ae48134a3a347441449218826b04d405980a10c1e52f4aa082a916b210ac59d5537aa2e359c9b654bd814217ec31e85bf0b4a02cc09a82a916b22d7c0e2876b1e061a5c18b8b10a43b4ccc97883c5262904d60509615014204d42ba85bd0c6a02cc30786110e961d0c90e9537297a53a2a9bc0a10c22183c05981350c6a16f42ba921d0e961d0ca5e9536942309cc50855378142184409a85bf0b7a02cc5da8b03175e01e4aec831716d5487690e95c929d1545eb7396fca9d32e3c2158baea43b132c99a82732319482e091951681670284b0a80b296c31b840a3870d162b53a40b94b0b824a1a546e64b099706199c5bc4b0596f20ad457c4a11a43a096c8c940b3814218440598a112a825c5257ac3572d6928460509541016602843088a11142b28541548a2894230284aa483470166183c308853b026a18d42ba8b05055228442158bdd06ba27ec57a8a0c960b0d1c511842b17ba0d744fe8a1f15eb5bdc27d81c10dc609cca474135a5220282059c0a11f1a02cc0508611026a55044acc95905525bfa4accb7f056a2bf209ac0b301425504050860f0c225be409a82a905562c840e285fb0c7a15cc21592f510ce20c4a9b83dd080104d63078611026920061ab88ae826b17ec31e85a50ae62bd415a807916ee10ac90596b1152502ce0508f8d014255243078603160a02cc154954101ff0de459a8b570a1a1d845ee831706ba2a1c585958b163502ceaa4860f0c2215643018bad171225643b0850d17ba0c5c18e835d15322d9457e8b73037a05141bb81230d2e1b8cb0f887b10fa1cf43d487f303362004af4965b0166548c10e82c30582092409a80ff1ac52c165b082a9014255043b285072a92183c30185fb0c7a1694582842b16720c5c1ae8b09162a2dbe34b96cd28052c160e287650a46219c3fc8b0517ba0d7454595cb163d2c160e287650a46219c3fc886b114a18f42d2940317ba0c5c1ae8a7b2b962c125b0c1c50eca141c05095490c1e184430185fb0c7a16fcb9f842b171a2bdc18b835d16c2586c5b7573f81421844aa485fb0c7a15d429d835d04a65bdc12d82732439586e1bb961aae7728a41558a44ae4b0d5cb5f5715ae2a0ad41548a20ae2b282c1558a0eadff0aac59456f9adf20ad41548b82adf32c041558b2c95eb2bd457b8afd06ae5b628e9c4c923a6132ab73c25b04e6487a7c6c5bd25211fbe11282171f191b7e36f81f90fdd5ade07082e8a6e311d425b5191a6e24642b58c0ab0815474e22187d2a323464410b91d2a8fb537ca3e561b8d2e573637187b310f5562e05c81bd2e294dc6112821f222d446e114821d0446446a1c7d371071d55861a388090711147e0e2851f0cce1cc4ac655418b7e4a42a65d65f0d6d517e1998252a7d31a5cb0f52f58ed6148a948c5fb0c79484ea2f851ca4171d841ad81bd2a5213ecae68f0310d2064439886ed291e09e4b0351d5a4360f4c905513382620c52645c5fb01412f761b395328e2306f43b084fb2ac21c425eaca2b0552285a533c2b7055a282a08fc431023d28d6b5c95068f67048c3d688a5027a08a4a01479380e20902349d13304be4092348c7b3290d105e3b58b5a827f097c809411f8b5a4a42050c13f0142047c0e7853b0a72155430e80c12d625bfc02183fd00fe018c21143e1878645ea1efc43123a9047e18e80a187be028408f9213056a285a1efc11f2426291a0f6c1c92995047e05094650c36484c0f68071027e15ec2bb8743023e0ad4a538b3716aa14cc3b996d92e6e55041a38349024603e458e8b0d05960c0a08fc743294e484c05094650c36302c617842b027e15bc2ac857903da14e43f3811f00e20c6c5e381232e76) (ReplayFast.packedGroup 6 0x5c45c285ef230105c615682b702e20c7457e4171863a071415682b70c062c0c2f783de814b071427c8bc302023da4b5d827510d20644376817080eb184403a80a503fa5c7453841fd814a155403a86110c3602b415c8a49148a5d4ca848a3d085a16b4bb095ed149502960fe9509297a02fc0fe80a50aaa01d430886190c3602b43a88c9713ce30bca1282b503861db45aa86df0cee1a14bac830b2ac11b7e3b681c318b23214ae1917300e22134856880f15d20d541c446858c22325c2658c730eda52f44f394250c32186c3a8812f089e32341ca97a715d116ae2638524872b0d5408084f32e2d0cae00c80c72a0d07f6b8e80a50aaa01d430880ad192e3264617876106ae0ad40e18b550712202445281fd06171fcc424861113ca279ca12861b18b2325c8b98c8506322f6434b81232ee60c2a0fecc732d9251da052c0a52a1252f405282b90aaa01d44d181fd0d0a0ae403a8555186202b430d8c090c225d4c26585ad085a4cca0fec2b90aaa01d4618861b18120adc59486030bd616b4216931c821f597c35d40a585720adc2aa8075015a1d0c0fe94a7297a02fc3089761165230cc2f7832b134630c40e480ab01a2043cba9807b26ea16b40a795e5014a0bec0bf432b8c2230c4ba984cb0b5a4d420fec2b9056e155403a80ad0e8652f40fe94a70c361d2c3a88c31157e268c5948c0918661da41ad94250a1a17bc33d8319178a048c19586e30dc22f94aed8c2686571a5c1bb874b0c061d4443c887b11661fcc387965b09ea0afcb4c8c2683fb01d42aa82b92e3a30c455f8c33182a06f41ad81010cce13f4af188b90dbe22f2081c761020504561398271200d040e0de81010cce5e4203ac61100ea15540818a7505722922081c55500ea184430d810311de23b452a8a4708560ad450b96b515ea0d5453b97a7140d040e2aa8075015a0adc15c8431141e237446d9425063228c434b85ad0ed6180c08f8f030bd617bc0e08a4b2b0e27fa03ac6110c3601d4ada810313e227cc62f81fd186a408cb6c8af506aa326cbd38aee8207184403a80ad0572040c0fe89ad2f460454a1242bdab0212da08ac6110c3656d40e2876f0a4621ac4248c0d06322f24a7d8c23024602fc3a58751022a01c48568ac30e565aec61c8c190cf25d6416e96fc83fb01d418e81038c22155481140758c22186c056874b297a040c2aa81fd042a0af403a842b18162f3c4df8123072a01c4b96835706aa0cac6304395824602fc3b580d901aa42b40ce80a3159a1f141aa83d52a050caebd38acc80eb1844a5e80bf050e1d5c301891b00ea1914a1240758a2e01d215ec31903fb155408180bf038a02b430897530a2e186c3ab82bd2f5607f41ca42bd8a2e14cc21582b5181507f605694bd0c22155449b9425020602fc0e297530a2e1d44bd582cd06565b5c0e480fd80fe010c06b407580ea2f1c992974d154901d60e292f510d622943b585070d2e57643fb94030d6e01d40fe85ab057a1f54b9280fd0f21246e28b89ab2d7e2a941aa8071215a246a1cac071154a57645e3432b8ed60cac1ca82b5291a5afa1cacb2b18422b0403c96fd2a7e305a081c0ad297a15541ca81c508624bd443588a505721dac30897530a2e180c08183190b5a0f7ca0193330bde132c5e08bca82070ae43b5861b284a16b408194032f4225aa1cac1c508624bd4435884905720adc28b86190c36180c3a8892d16420f7ca1291730bd60e545928e710cef194c33b84cb025d561e33c975485a7154c2a882d305a2561c01557af84c24482bd6c6790e3d4da69b49428af5702b406c80d503924faca0a8b2b221652361aa8a888e5717bc09181c50ede0d6ca94948d09f65aecaef886b0cc6523c60c8c2b0fe61cc4224872b06155ea6139825b21750cee1b0833aaf4f0db4bc74bc3ad760644a304bc18cf25d6416e832b2dfa2f0219dc2d106752ede3a58751177e2f0c5db95db88920b443304d798cf21982195c1c525ea21ac452874b0ea235e419595daa8c30404a3057a58cf25d62bd1c9af057227ca081c76b0572264c46e899b085e071497a8695020524de49689ab056a24da496c2b7057224b2bd0c751026218543e9839f284a07740f083148c2b185430c875107465b74a1281dd0629445e02484049f133e241119116ab1f10ac1d8958f0a455e7e2c885c8af3b0e84200558fab1e53fabcdc01d07793e2e1118f8aaf3306fc1ac88af010a51dabcbc5450a961872bcac3632f015c5e0de971707115e06305874b05a25e02bc9c10103860d6427e88af2e2f202440686df8f5a1edcb8b41438d2e048c1bc8761037a1fc43cb88792bd2596c0a186deaf23048c34b94caaf1f02ac0c1814f029a4dd47004487839202ac2fe977b08165a34243817eaf1b02ac2fe863d0816589406a578b8d125deabc4d3eb03de011c06a57878bfa1002bc2c1c92eed5e0e0a883612edd5e06bb7833f2eff056412a577d8cee5dee3a587432ed55de60d780d8aeef02ac06a80d72d1a043c0bf80452c195dd60d780d6ab03560425a432b886a0caabb9c2bf2df95dc63a1835d2ede06741c9576f8c161d2c1a0834303c20b4412a8025287d5db608e84b6aed717f438e576982465aeabb3c1a727355d962a6861c9e270764789576388920fb427057618bb21802bafc15106c20b2c1a0575d8d1239c2badc5e31acd))))) (q (q (q (ReplayFast.packedGroup 6 0x180c14a8beb048a051418c86e517950a563ea82d1185a5bf43e281251849050e3b58507037a0aac15480ad0e9622e427d948710d6219c43488990f220a541458143287d0a2e0ef81e1133a5c044bd414388be19ec0a18bb706322c4c3ea8b268287191445287f30c061a5ca0193672bd2049c35b855d03b20afc14581432dfa266214ac3a3074213844cf41fd8c1618341a3834f06b626dc4d98beb2f02155a081c0ff037a05dc1558075015a07f461989a1134630543b084fd0cce50fc0808b61184e040cb308bc5183e113cba841fd837a182c30782ab015a1d2c30187510ed607f46018995132e306c05c943f117213ec5f0948710d6219c43487ad27ce22643c882d1182605741a282431ace1ecc14a80d5033e07c403883152bba048c5df41fd8ed62f0a0bbc17700ea05c40fe8a9b0392257c4ae8bb10e865334a538b8b09ae2eac5c094652f1e0d1c9e341fd83fa05dc0b880750d0a2ecc0de895f12ba2ec43a5950909ae2eac5c094650ed60d541c4969f101213bc4248ba52af61ae49cd819d0352055c9ba80d88d7310d42219605173d07f60bb817100ea1a145d9950902e201d40bb81fd17611a16b8e817100ea05dc5d884d717565c6c5c0451fa94e1b9a0bbc1772b92147c0bb8075015a2ed4459896312c250fcaa483470e961d443428b9703a62eb43b2867b05ba1ae43308449174d1ae64b18961287e180cbb8831705ba2dd45b496fd06ea2e8434c857e8d0b1a14b0a8bac8d0b040427e87652ead147e0bb8395ac2a1b9a0bbc075015a05dc1ca896312c22e0ca1f860f171a5424bbe8bad2f1a2a741aa96d8872b05dc3078075015a54241ca86850a3e1ae4243977d11f623f4a1f46b98bfa5424bc68a9509965b6421582772669147e549851f2f190e560bb85fd0c7a1694a84860d0c1e01d405687510d722dfc4ab8b8912b61db4a1f977d09962e4cac58395173a5d245d146b9837a17f43a587430ed61b7c1aa83891012229438e86630d711b7e2fe80ad0e961d0c4a4894b287e5df45bc86df068e5eb236fc0ad12962524a1f9461028a5e545b6417780ea05dc5da8b8306ae183c5c687432db2529c5d6433b833e5dd20bbd61502ee182c30780750d0a0cec4b38b8f170a259454f81c92b465ddca7484cb278e097490c46858c1a183c03a875116fe2a644ab8b8912b6070c0e480ab2eee035c06a84cb0fce06bc0389723096a2e7219dc1770c1e01d4056874b0676147c1ab969f09da1b7c4768685287d23b69e3894c8d0b1d2cb4f84ed0dbe183c2a99785278e2a5228fc94912965e14549433b82ee183c03a80ad06760d5c28f93c7170d0cee3a5894912962c245bc8a93287e0cbc19d8b6c865f1b8c1a8958c82ef01d40bb9615037a2dfc5d7876d1002202440688051092200cbc98b93015a1fe44ab895b287e183c5c4850d0c061a145b9961f065e1a5415f96fd17391a164ab895b287e19ec16887d50d0a13d45d141778c1e01d40bb8b8f170a0d549e341778ed606f40b080ad06b613eca43886910e61bb444c880f0f2220045be8949129650fc0bb87d506de06445b69201295609b4b0b4177837a1dac27d948710e6203c40088690dda0d6c5848b790e22040413c8176917313ecae588b90ffe09e43db94aa91730d6cae593772c2d22ce5ee8a9c8fef00641de47e383a61b9eae480fe8dcb048c0fc457f8a0e15fc47241f98d2e0de405c95f10fc622ac43e829528061adc37286e703f2157495040ff89ae0aa430187f71166183caa4831d01fe2d62459c7f709ae0aa40b8831d16a91fde26b82a906f205c403a80ad0e86180c28381c50ed61fdca3988b32ee2552418b831d05ba29ec54688f711f229f434b96e5287e1b8c43d8a812dfa049c54148b3a8e60c7454447f78ed6071426b82a906f205c405687430c06073c1c98317063a0bcc16e834706ba02943fb860f116624fc49e8b3b16222d14a1f95110172048c22487c516a522ce3b582a909f6521c43388690ff22264ae58791162e249c4948b19287e213e22495108fef1dac283837916ba2c3458e86972c06572a3eac15d27b11f162778147275d1ece3ac875704aa023c05d81b901a20474038813c8f2313ec3b5884b04f25652395c3a32c1e278a26bd5c909ad19de33b90928dbf0e8c1d084e112a919de13090a689af05c403a80ad0c06135c33b8bdd2ee20c5c18e8a8f153e2a6453c8a9106ee1a5c3b08507038a5732348c0ab2ee919de3a181cf07260d9c54d44d78e86073c1c9817100ea02b430184d70c1e0c5cbb8831d05e60b7433b895712b62ebc5c48b6516e650fca8887610a1a0ddc34b81030dc610d45c9887b2dfa2124b028b9c8cef06f43b580a50cee2dac4b3896517322c0ca1f95110f66112443588e5175119de3b581bd0c0613eca43886b10ce212442786770d221a1449287b312811a463b58507128e4fa44a14685a87e5444b7e843508925814ab58b9a8cef2be43d98b6289af06f45d58bb30ed613eca438317063a21ac5b387b315fd0c2e27d86912c0d07f65d58b95014b1dac052417182e2542403a81fd055a0ae41858a9302e2187c05680ab28620644ba9973909ae09e4130903886170ae4156807503fa2e0c3b48b7f014a2de40b886891ce217ac8c041fdab9205c603a82ad056e05c4580831d239106462f1825282e35c7403a82ad0572) (ReplayFast.packedGroup 6 0x4c52476cfe526660f3498a48db982a13cc61348b39fca4bc41e9933290f715c4ba9484f8ae65d4a3ffc59907711f8e0cf96b28d0b14e434247d58886057c9fb47b380da4b9a3c8c751096e0af41d18f208dcf5b8c8ed46e5833e5de236fca45037a2afa35cc5910b360902358c56f2ea51a4661785ad2e951a1629d861c8c1b55440b7444d8e961d442a88661089a00aa2f0c5472ec905c63ac874b0eae1d0c0b8408d8eb21d5c045c08d011606e228fc06707790cbe2f18254865b5a8c12d8273244e485c1e68f9e846302540dc417785522dea0b8d4410425050e6458b7e824f09cc90240a58856264a03ac075014a049c0a18a6717a9050e03a80a52df6049eb0a8075014a050c50a8177024e1dacb8a954917ba0d74ae4831702e228bc4fe8a25143a0704b724127814a01d40a181772e2a55241ae95c9062e0b74b8a8bdd015a1dac0b888d311aa50fcb7e812682ef28b41548a18824f141c05686030ed605c446988d5145e289c50f8a1d287e1a541ba86e3024e21ea0b8c2a913f6283445c8a1a82870c7405280752c2a5cec30781770c161834056842b02e2050c05580d50462045c145423189960cb4a4185e082e301d405682310bfa579c50882fd2ef5050e3018075014a183c306831d2c2a05c4b9d81770856050c30580ad0ea20cbc26585e12dc604bc0ed943f089e280c9984171ae7605dc215814309920ee40b893150762289a197c76b065e28bc4fe971b14410cbe05682ab11ba236c52589ff287e22e4b7e82d1146d0cb626585e1266607ac9c192f107a60f147f287e7262905de51182ab147905c63b582ab147a27fc52081c12b1d050e51682ab149103fe1e29316814b01d43a1817102ee0aa407f80a528ca147c5ad40a581fe05dc1558171063a269c4d580a52f4e029407f8177055605c418e8075065a0aac0a1432d863a30d461b876103921d2c60b86672e3a30bc0e284f7065e521c5f3886b02a20d84ae087ad0bc61eca0c8c19d2abd029607f817705561d0c18e8171186a2b0403a971d0d0a30dc61780a5182e1a243a5871d0bee02b4bac836317ce05141228191068e1dac0de89ab134e0de43019753065a1a440ce949f185213bc2bf92250d624882348c0c10eb21d5c06b80d907fe028c9ba811101e6123a196c50706f2302c30e80b90856166c97a88670ff21e5c196811d02460afcb058bc68d0b0aac61780a5182e1dac0de835b09f622e4a438be710d621a442488990f2230a4b0784350886581461041fd868e0d8ca30814517cd050e4d589a72f0903fe0a180ff0c1e05dc1558075015a2f74bc189af135a2fa40c8943f048a5474ad081fd099648620fec1c90aa2154cbbb414381fe183c0bb807503fa050c07f8177055602b418e89af135a50fcbbe817705561d0c18e80ff187202b44d689af287e183c6068ac302861a14a538c308d0b0aac0de86030eca22e4ac78be918460b44b7e4487abe613221cac029004e53c4a1f414381fe183c0bb8075028607f615496f915162ce4aa495c906ba06f418b8b5f163e2c3cae58145024657c43ff414381fe183c0bb82ab00ea02b418e8ac3135e30344d68c19020250fc0a1979517d22acc0a292132a1230c20a1c0ad00ea05dc15580ff063a2b0c0fe8c190202182c3079615099656842f090f505f64b3a07fc0ff0286121c07f978d028703fcbc5839501fe05dc15582a900ea050c5828a7f2a1202944ac42318c16094c12a8363012a5dba0a1c39501fe050c342817700ea132c2fe860b0c1e0aac3a587430c7a08f411880d51ace474434886b902023ac48828261216d1ae6601842b18291a4655b842b157d1a163058075099617f4a9b45e1a31a09c412d907b1ace48620a1d50901fd040eb43916504ba44a207fc177055603fc08187e3028626dc4d9978515890a5622284c8828702b40bb8379055603fc08187e30286045c055828b83925a340bf41438ec2183c3a18ab7120e2424a1f94a7157e07140a1828b10ce5d3a145c909120e50fc33d860f156e1434301961f10f22aa437082d1109e2af20a1c6950d2e2aec55082cd2df9040e1ca80ff02ee0aac0818ac52a3a07243078c0f0c061d4461984cb0ed60714ac7842b184a4bd4433883129fe0ebc34884b4820703fc0bb82ab055201d4056810303a2182cad183790e86535c3b0860f0e96180c55c8ab714fe241c48486670a1a50fc18c8aa10d2e1adc45088792c3e1b8455481431579040e081835104ea09741a38177055603fc3058075015a0a2c0e480ab2b46132c81b428b920e24245549781287d040e07f860f02ee0aac05681030516072405580d701aa02ec1d685e108050a2e55c8abf27762af2081c17701fe01d43a5957b2aae040c1938245099647fc1b781c90156054c81b817f04e20bec8954103899a1d8430782ab015a1d2c301828b02061a14a1f814305291a16266874b0516040ca1f814326322aa214acbe517be2f8c0e2958e81ff585407f414385a25c02081c3a30742267ca75897c81ff02b403a8177055603fc0fe860f0206050c60489a113462564a1f80b90a1a30cc0de8379052a2f94ae581450ffe0c640cd84d782462f1214ac50d0ec206f41bc86030faa0b4461396fd028e1b845858c1e828702b403a8177055607f43078143136e26cc7c68c0f287e02e44d889b50ed6141c22f81bd06f2)) (q (ReplayFast.packedGroup 6 0x3ec47d383c51f492f26b0083cd07a6492a30ec9310c392f0e7d69143044e49fa46dc34b11b5291e52382dd05de121c2c1942497830c9416e9132976f19fc72e4a3194623e547ce83cf1f3128c68ea83d514612ed65da8fcb1f860f3c7e34bb5976a0f541e992ba976b4afc1e892d28fab1f5493f4bb384ca489a5d4c26729c500e601c89a4974f49b47d683d124a129f60f08a7c9743159c0f44b9f8aca4fd25cdd2e107a64b02496c92d157d2e3e344871c971b0f1c92d4b89a31e09cc83f8271231d2a9689f827f2091291e3a587430e3e5a5c55249b1948e26c25bdd14723da099c9454b09a3c2099c89c4b03a276099c8f14aefa4e6479c133913e95d72bac57792550786498a575d24d24b60f149384ab1893e130a523d35d23de098c8a449ffa3be09b492349dd84d24d7c8f746b996061ae24d8d1df248e099c89b49a58e961d0ca9848918ede2242496c34f17c9236e0a28ca083d7076c0f5802a8fc30d8c1a147b389961b7e9b884c88d7324b436f46b186aa0d245584691848a53422f0c5ad0c610b4e55f8c15148a236c884810121fe119c875414d828e13bc6eb4039829a08fc01c42bdae0610c4ba3411fa09244fc9379275218a49ac2b581691b9100e6a84811f0c3605341908075007218643f380bf05a61a2415e42d3873a132c0b842bd804a5d641b182332a0d00e60a6832100ea047c30d86190fce52f414385ff2a1208543a894250cf20b4c19d82bd0992413493f925f046608e48dc91432dde00e43e787c310c90b4e03e80bf297a1d643a587570ea2028c067937505a603cc330414d823e02fca5e85ff0bfa03541ff80a30d6205340fec39f1f9d053630d94252f4a0d8ca8387b31f9d047e08f85fd03920db40558183299a053c0a68e010bc227fc9ba4171a4fe497c1e29250823f047c0b881f98472035208fc5fd02e2035403d89b106765a3435c979713fe4b9c976832100ea047c0ddd27f24da0f2492f411f8bfa5e5c4ff832100ea01ec97387510bfe0c6403e80712a120c742f587590eae180c26584c90d125d6425b83471586110c23a960d037206ec3f081fd023e291c0fc84310d211f863018aeb070a2a7c406876d10de1f8456688e513ba314cb6c8a6a8fc31f8457789428d7305c4b46833b0eb24fdc0dd85d90bfa26c42ff89a504a6527c18c9509063a17ac19080750d7226b24eec431275526b6826914304ca47a235cc603099613243449759068e0b74b7e8f210d7226b44d383df13411ae61c28809114a1ae4b5a94530862246427789dc93d347b48288265228d1ae658489e8890f1d2c3a88d7882e305c417782f72eb105c60b8823f02e2033406785fd01460ffc2ff95090bb20c8403a86b900ea01ec4d887590eae1d444ff92e726ea03940798b750996121c24746b99362269435c84cb16eb49fc93687d5879e494235cc6170d125d6417887d482e317f41fe85ff2a12176435c83190c3a030421181710d630c843584171864205c41204b738ee20e325b6c0df1ae52c663b8862e961f50148634aef87920f3c9254a49aa5e4f4a3f0cc9717b229c44ca81232a011a4630181fd06321a4408f892d0ed6542c3f04a3187a2483a4d2c3630f2226940f08f2093533e4c1e891fa934b0d8c16887908fc31dac3a5874303f227c4518457f861a1f8414841fd949230d461881c508621e820fcc76b038a141c1b186ff0e96180c5c08bc7134e26a44d28ac114622f9c1bc8697024607f40a282450afe07e46148b0f1815291e6178bc50ed216b457746918c0630bc4d086911e425d1a518cbc715825da460b411f948e28c408f8a4495df500c914862a95d71784bcb8b0316322c0c5778aeb101a1dcca964b198eda35f4406952d16312d860e38b3b8ee6148c9eb959e96331784bcb860315d61db41c68809101a202c3d68835111a18bc5ec8ae914e22eac62c869702460d54a7f8947079a04f258ac88d0c552abe1aa8349155d2c463b8862a961f5d8c79049438ee218ac44994c482e3250c0b8956695d72bac1aa8bad13d2325c57594ef1e422a7a585c0a32e851e46a2d977f287105c60ee859b02e21874036879096131db44f296f712dd2bbe5818385071a1dc457747d581821d643ab8491091e1324b9780f309461f52577c35515dd2c0e49681c3037e281257acaf5069a0d645574af598020d2c5764ac38996111c264448789961324095848695771b8c0a28b150e1d2a9633c9424954354a49e59522953f56d4adc8c9683ff016c0ff463389fa18ca54ec50b0d2a507254cc67906051f863f087f4952b071c2914a8391321c2253eca23005529ee5b2971b16d502ce21580b294f306742944a758d2e0d644af4a4b8c6a1ac2520c69712bd28de3248ec2945f5e4c5674a2d87420e742024a27886210b45294a238eb21d5c076973494430564b824a1f83a2530a50ec23306292856b5783da941b18949aa49ff8a92153c30e49fd8eda0e224d8c39f136127ee55f8be506a630ca4f8c6890e4126d64da86270c463fa24dacfe70c4a3fe24d8c3a10bc226660608422932b1dac3b68c2e92bf1db4b744955817a01ba4a3c76d2dd5250e034817091db23b44a183d507923f7a4a1cff107964c82496c1c7125924fe617961d17b124b60e081c513fd24a69818fef078e4c7a493cd0d0919246e2f1825891f3511c7f292f1078e) (q (ReplayFast.packedGroup 6 0x1a8c3ae865b096d4fa60618256a7b750cc2ca851f00da4e829ecc6510c9e1d729ebc23528ad4f2e3799762a777192407182c7275f210c21e53ab8efa4f229bbc35902994dce2b785c494931dc40e3843114914dc634e869b0aad4dbe34a86baa6bf1e0c320535d824a1a543b6838d10121eb442488a527e6581423586b6893b049424e5355a9464f6a9a8c7750e3918c639b863086d70dacaa453498d3e12d2998c8f911da4c96027963aa4ff3eb493f83d324a14c762ee83f6a62f16743ae52ffacf2171297ad567054a186c3ff51cbac3200ac8e58061054917863b485e09e8f15dc7a38600a59f0e841ce854d0a7e180420052bba49a49bc23790c4a54315142e24dc99b92494294dc5492f35498e2a2851ea4bf1244245867b08b942b68569253251211cc86552558a72150c300524b968616b45a052298bb61802149c2bb0c0a10b4318418d8e961cfc31f418985560d2412287710c0e0624149818d032656b20c4c7dd27ce1fec402833103125312375c5b90b7e1baa085c163001904160858003020948962ca85c8a443038406f929a82db05a40b690bea43f52ec828511b873e446a90bd147227e0f2489d4af5956e2f7c1a98c0e941f283c5a284ed167927ee57a89fa841f0a6410752138ede1d9461b51fb89f213ac55e51e3957e30cc8edc4f5184d475627c84eb15c53db65ac84f5150d283e27c8f6c85630ac450751d18b6218b28e4c1c728d1222615688889baf0e3c6eb4b9f8bd62e7a3f0c6f10fc126563b48994a3771bbc273465d8d4619728dcc5a12d95104e28684128fcb0de43f25191ab0a55fa448c89125dd463e2cd96a4a3031a242475173896e132288dc5990aad26963b59486811b02344d2510d8026006c03f510b803e01fa046c5fd0119408e928926d0786497a6ebd36f20464dcc1329052985b375c8a1408d811a26923ebc5910ae61722115c22b0fae20225d9d1a9176642325d4d1911751028600a801d00fd023601c80a10ea202346168bb700ea49fc93683c9079e497c928910980c65752880c06325cd43b68a1904d04f64902858d14324fe086c8dc4f87982a2ae42778c1298bf50ac201408d811a54247d2408d814200e4046861d808e43d230ad7312e6e2caa243c487216102363a58743011a1c82243c61d079e317c876411f808a5cfa046c0390142573c616808d0bb217ac37f8603068e0d8c1b6836905ba0bc412b8615073a15e402493830a5a01fc23a950907f2007403184870d722664a129465023e3e1c4f483c9236a086c89d461580720284046861506d25194616840321fe2baa1c2c13d29420e1287fc59908361f9a107c061041d18562ec836300720284ae7825705ba0da4a8485ff0c2a24c25f4c1a709c9185630c861b0fce1d2c3ab874326b65b1c18d8be909961324b7e8614a1db4d24234910c98bf119c23990ed0436440230ed0b10c3a317c10d92ff262143b62338473213d42be0b48109000e027a62fd09b215e086c8764b0f98be2c3ca2a50f58af607ba856d0ad21a211b486050ad88e211bc92c408daa1202325d4d13f24e2086c8db408d8142572401c804300fe01847d2805f011a51940318c2d07fe2baa046c0a1019e02343ac80cd0eae06e4b629758955f2ea4557508986d25522611c1c511b92e362cd820c9127224c5b942b185620abc15d8baa960f1dbca4e862e8fdf1fbc5c64a0f98462ca2505ca17141e0acc5054af3960e2bcc1598b0ca0ff0b2ca2d507b85c60c52811d36f04ce4dca803d5fd1fdf3ecc113914897532ea4895826d20392abe90f908904ca4682496caaf1259224e4498b109fcf2ca41aa8a8696332c64a624fe580f204f27c3cf871fbf14cc216843116693e1e7c3910a9f7716cc2d88c789cbf070c72f4fa780ea2f227d2c6891f3319fc2654b1991262c627c6d06722d209948ff4f879f0e1e845434f878f4253b459440a1814203527b6c4eb15091fbe88d87ef1ed93da61928f03861e0c0a761c56b251d083e2cd820e9d63504c2b5856d24b112b625684e89ce3191c3248fba9baf47a413392809b934a0c23990c8971b37247d88b8d1ee137266e4948b2225372611382192375317ea2a846b08e6493a5c6c22704363e1a343c6470cdd18768bb909b08d645fa050c0392b921874050860f0c225d6c34380ad27d62844a848959026a0aa415a8142826b10ac09a8af785562bda343c6870142184430e80392eb65d7405493f118be4e0c6e44a47971a49345238fa4971b2e3452383c31f4d2e365c68fa89b932bbc6bc83d11afb3ecc7b882671f2135e658492569917099c8f04c5f8d0e1874bae9509014215cc2de8c5989962e9a523c3cb07a2492a050c687007216442e485cd014215cc36b8ba6926f3eb48dc821922851a1e30e863d0c3a572401c87510d0e0284a84975d01524e0c03a94650cfe3974a5e8937148e130c24f8fce984b497c7d683cd24fd1a1e30e874b0e862f84027975d27061a1c38e461d8bfa176401c95c9185a30941b18e7907fe2f84a32861b0c3a3f3a616c5910ade1722612c3ff2eb219fc03a8be0856330bc1588b7e98472d541598afc980347b49228263228d2fa619287d309912f865f08be59f5249c45f1c3d324992f865f083cf07aa3e925f0cfb107a249525eac315064918762cc96a50c392f3e372819101b24fdc28f4bc99792) (ReplayFast.packedGroup 6 0x160468783e507d6020467c95a51d0a4e4c3968c510972311a2c0c85f10521424283852f1dce522c6a843e380a614242838f290b520f8c6938f370b02120c23a8d6f1e2a05a4a5084328b03000c2c043e38b523ca40018053009e0f8c415884108663c5423a938287c73cdc1fd8eed009e16a479480530aba000c286850907c614d41e483d527063b54671848308ea018c6b78f151a7a211441d87cd112a216c01d8dba8f2b013c9c145a98006117c2c0c3ad07aa338a27fc77f0a49115e2ee855687d7143428480890bae0faa22acca32c92127c2a28e6708aa50dc0ab80ef098607449fb42e780c600ee02384568013018c004803b08ae363201dc4331076225442287cd0c8e018c1cf8ca30aba141442d8d49106e341c06780cd1c424f4412d8df0801310cc41d8895108a1f34323855d008a011c6a4885b1b19000e0298539007615cc2bc80031e860f241ea8ed519c63ca4b248f150b0215e46dd85731e86156479b86470a12141c2318433108a20fc41d87cd10be225427f885b0e0a35bc1788e8c800716042b980031b6a15e429e853b075200241fd82e680133ba43f5882b1082218413e8e8700123c447998407087211c41338d6b1c12512c3968e7885cf09fc69040098a12142c3238433088211ac0718d6b05ce39a2001c5810ab20f241ea8c9d197a209c77386470736142428585d30fd620bc41587950f9a2104220800900061efc2d48ba11b5d32f631085810a76156429c8cbd19ce3474685870119e534766688ee32c923afa685c5d30fd64e242f84cf399ba3b34657964699cf188476f8ec50ba61fac66a938d2726220413f85f11a26099c3808d671c0532761ea83c907f632746734cef88ea3b12673c5390b0232f429e83a919cd32f665e8d931b5259246d14ce799ce33541f68cee99ab0ee43f38cd9093e3352677ccef19b2335424f845499df591c677827f1a3133be24f8cee995f3c3424f8f1e993b0fec2c088271a3a09fc6d7485b807a3272298c5310be120e600d811a906f09c4710403b8076014a297c50d0a1214ba162c649058910e62848507106d10ce284850b0c8e10e201dc5410a7e156429c85090a0a142c219883907a20f3c1e18ce1195e3c8c76887e72b26018cb23849f1e22119c32384391082206406083a7276e00b401d8d6b1a42205442d483988663abc1e48e9307aa332475185392c8e127c74f86470fce018cac9850d0a0e030441c8e210c4e33cc41ed361107933ce284850b088210e406e80e108be57446a44c9d993a219241cc6471946150429f85090a0a142c0b081c90372551c01680451a9211ac21c8dad2765209e284850b0c8e118c41393c30871209e28485070e02118c27f4815819e022a219c4330aea36342b78eb504e63882219c5750ab20f441e18839086633647648da92ac6010440a8f09104e0e9c2368f1e904f018c409938d0fd63b8c20e8ca90a8214fc282827f1a32010c04880cf2b8d10ce2ba853d0a12141c2198cbd199a010440a8cd5287632dc23993b71032218441b8cdc902b14242858826886715d421988151b25209e2338647104e229a40ac0411029339e13f8d0a902b14242838815114e20644308ecd106f1c0427f481588da3b32219c5750a72558cb23849f19ce368c219846d1e1910ce02085392c8e127c4538815106e10ca677c27f1a2510ce2868507086618947194ce780c6150429f85590a12141428584670c8e10e4420800110320e9c9db941f005a01046998cef00b23664048841d10b700ac06780e4907315d42b785590a7214242858ed51b76338c79496470082127c78a84670c8e0e9c413d49508711fae28685090ba60f8a297c08307c9014e7268d7500a63aec01f83d1079e0f0c6738f491e5e3b642ca80632c8e127c78c8469241e210440c83a70ada370411e86b280a739346ba882719ce0f541e58f491db23cbc2b985950fd6003c1df849f1e32014c90784651e79014e7268d750ae61fac0298dc1009e34b42868507108a20f441f87cd106e20a4219861f0b92085413f8f4d2d260fe42978f3d19e63bc23f5c5090a0e4e0c3f5845f08ea52ec69647eb90b63d34286850927060fec22f84751de23c642e983e30fd6483a413c8391a5a39346ba804910b63d3428685090a0e51a41fd8ef10ba60f8c4139361906e10ca6f0c5672d2520e67268d750092216c7a688391bc24d8241cce4d1aea527441c9476a9773cf478c8169241e52869e18500a8ef39346ba804910b63d34286850728ed527622f85090a0e218479e948b82d21402907c5090a16038421d485b8a1a1424283857907fe4e0c69683f908be3cf47788169010614041f2938d10b53936726920f1d7601449c184831e5d39369078ebb0b0215e46e08f4d04e63932a3bc43328d31894726536184fe3702907d361241e339a9b0c3cf1e920f0c76c823f1ad9483e1ea83d11e923aec9c28f2ea413174c1f44811838e2042350c37f0d421d72858c06d216141de2de85b70aad40f63c1860f0a52068421346938d2609c412d903ca0e34d841094f95a412483c1e68f94a05741c483b83c5210d3dde7bb902b2c3542c62d083bc9eef3e047ba83c51eed1af635e90b0a8c31a9c25a5455866e56629f4c61127424fa415054478a8614ec2e5541dadb64e82a09c3b118ad50161d88ad0a7eb196c32b875ca7e7)))) (q (q (ReplayFast.packedGroup 6 0x542462742e78872002400180530a1a12e425e88632a1227040e9884514960b9c53a95050b8a150c46f8a5718c63034a53873f29aa28ba53ac053097a218c0018009087212e4a8489c1108a292c173850d2a3a1e0c294819d2b0a139c27186f7086a127c46f8a57159e318c08084fd10ba3aac1e18ecc94974e4421081a1076614a43c185c49383014c0018009087212e425e886313822112173c50d0a120b9a4e0d7531496187c03a8e291c8e158c68587011c7922d62109391093e0ecc0d484e90de71bcc37b855690c712f425c80090a1a33844318f0f1885218e00484b9097a074c21c8ce10e5a1ce4286818f1e1e300c5f6895f069a542462248278c1e4e422c0c56b08c61c143434451ac8e064221cc0090006014c286850b0a0e218c1f68439189222d42288c4d097e211461d4451801222d4799886307da142c21c850d00a6114461d88271e22293c23a8eaf07a2160245ac50d0a1610e443183ed0012270453a8c4d0a0e31240e98c050006014c39c8505031e22d46278a4f0b02257c1e887031d560fe479b4a758a16141c2868dfb1891270628585070a1a218c1f684391892002400180531bf6142c28685071892074c60287390a0a063c62688b5189e1c144af44518a161434238810f149d10e643183ed0006014c286850514ea32f465184b9097a22d46218c63087211b4231847109fa1c0442e8acf1d6a547492a9372887329d4286886307da328c25e89c10972310c65e83f507e60e8400180530a0a32ac6738f0d195e114421c8ecd0f060f2c2e6937519b9328e65e8a7510c60fb41f9800300a6143428285071372316c25d86d1187e328c655843919e73c34673c46708d63aac9c28d6488730e8421c4ca38a1a141c43183ed14ea316c25d8c3f197a1b444dc83f30742000c029850508da118c238885d19463a7c21cc4db089e10e265eca7510c60fb4004800300a63ccc6738cd10a1a12f44228c4294eb218c1f680090006014c2868a751e66339c4228a4d104e32f2673c00908be110c4138f1099a314342838845187d29d600183a110c60fcc283850d07da29d44dc83e30d5e0024029850519a2317467384ca99df1ddcbb54ce78dde110c9cd81a7035612dc2ca85c52ef61ddc3ae4cd18a0e0fb42868667187e110c5298581021e01c407c848f07f6035253ac6af10c60fb41f983a10012000c02987390a1a14140c784b903a622d446f8c45180629342c0895f00e20f2c3828cab1d9a07442ca8bce91bf000c357800900a6199c46f8ce70b0122d645a87790dde068cbb592fe91bf14342828a5911be22d43bc86ef07c6068c3ae977b25fd218e00480530a1220f44318a7519a233846778a6d0cce54245374cef800614342848cef18aa33cc81e9753110933ce284850d18aa000c1d996150b8933be00485810012014c673c3cb19c6043e39c818f03321cbc0874ce388e211ac6578ecc99c312e4284850118de296c2c0807129cd334641e8a750972218c004800300a61424799884518de209c52d8cbd9e22127c2c083cb1da129d60048a751e66218c41e84cb08be209c788849f08ea327676883c31d5d209e0048053104e10cc7a1884107f20ff440c8eaf1a4215a4b294a758a1a14242838c5110c600240018a69193a141c2848c8f199a2d342868c51031e32f4648831917ae16040388cd12b7e37746138a7515c133461fe80d4999b01e42c04cbd8a0e142428694b718a132c622f84ca993b5d4c2e28595110b03042134863907a002400180530a12141c25d84bd18d6217e36b88448b53141c284850d18a2030419185c92f3e16a242ec3ad270a32dc6ac83cb093e3532422cf3308da11c4757962b1ad520f628585090a0e31f40e98c1d0a1a311c0048739031e20f46408a652a12257c2c08c8300e20d646ee8ada907b1424283850b1bf631f22d4c595084d160639c818f03321cbc9d345018a1a14242838c51097230f222ac3d119c110e6b3c855687c7164c351855685cf31543338c5680130b9c1f180090c42014c28685070872115422f84751e1a20f4219445587c610e400183ad108910e61ea800300a610e422f8471075a16a221cc0530aba0024310870108722184431888511364f121f1c3e305ce014c00483cf0c4215746518eab104e1c0474f8d0b1d2e0f542c08cc887c70b9c0298009079e000c1e483d51d263b34666882719de0eb2173c05300120f3c75186210006143428383d519b20eb422f8f1f08724d8442e400987c600241e78eb480130f8c029850105ce0ff41e78eab07920f547498cc908aa002474f849f2c92399c2cc882b81824e42004c3d519920f240048e9288ab117c23184551d3d0b9e1f183cf1a0e0f5466483c91d260b9c415485b87923a4a41bc3d5199120ae41b8d8c8b031424282850b0a0e127cb248e670a8a0fb420e8c7d08ba0744079450187c60f3c75143e38006014c284850707c60ffc1fc85811a323c7c771852f1056210443083d519b20eb422f8501086605a4784847d1abd1606001858108be0eb4029884508e20f542d4484587aa33722c0c00300a616041d6884507aa32c2422c3ad108a14bc1ea8cd0908b0eb4415886107aa33741d685090a0e14040b485a9ac5632da2c0c5090a0e120c23a8581107e10cc6898f0d1dbe356429781691056218428045818a1a142428585071052) (q (ReplayFast.packedGroup 6 0x14c2ab43b5800615f40a7c57100ef3a8c1e78f2280cf1d441f282b280a71d2c02981a707da12b42114053802a186c30786130eb21d2c3a8845f0006141c25a841b27063c3ca8689e512ae245402993f702ba10044c18601069e0ab438d8e1a80a7141c787950d122a07840ef819d293e0d1447489ed00ee260a001c14f05ce000a004c1570055000e029814f00061434285850700ce31244dc89bb0012121c1da841d075a110c227c6a7025f1bcc09783f30aad107676483cb19b10ed60a785070a1a019c00484870a16312402980032ba612d49c183ad033e06bc02780d2825f113c09740098a0e1434033850b1892053c00483b5083a04be351812e8013053c00485951e451076283850d00ce26ec4dc850b1892014c00186f30aae0ed41f9c3f309c10ed61de800f00a6053c001843508864e0c66a83d11d45019e20e805300ce113c22183a3029e000c1da848727060fb400a8f210841121e75183c31d910ed602983ed00ce0ecc20e8053089e110c1d18003076a4e0c00a84539e421bccaba43b5876a053c0018ea307a2336441584398c1e08fcbcf406780a6053c1f6899900ce0ed42ca96470865019e02983ed1332053c00480031e4616541df800f00ce4e0c3f59390883b014c1f6841c88673a8c1e88cd8883b217402943e58e96106cb0884b2876f06a420e84e8856712c425781af0ea2109a029c0530006053c15983b70a12141c21c800907ca323c24685090a0e03e40878a6887cb0edc28485070566053c2858c7d0d3e12cc357845f13b2143462889db00a63c243238433107e20ec414889507ca3a8c2b4866c87cb143428483ab26fe02041f883e51dc510e6284850718d63c24233846b1d4658ac6af43b7829e14242858439076e13fc64043b78a1614241db84391906053c159800900a6199c632848d14ca03e408744398872053c15984458966067c2934439829e1d04292441faaa20e221dbc14f0ef214921dac14f00123c8a159c2b3029e0b9e0e8852685671434284850718a2030428685090a0e314415993910a1631f417384ab07660ed44ec83a3029e002400180530a0a0fbc1f88557088a196c2298c6b005621141db841f191e1df42e1875d0d422d341c085e917ae07cc5d1441f8a12141c2858c7d088a31ac2828667192232a43bb93f4876f172405485070a1227649ba80d485671424283850d18a2053c00480030c1e186c6468ba31e465d4c2d48c27056638da173c5070a1227642868c510a1631f41d1814f0012000c17384270ea2183c7918ec92cfa5e7c1e586e700fa3362173c5070a1227642868c510a1631f40a78003035e518425a87510d46108412cc3ef0aad053e28685090a16141c21c82e7076e31f4628814f093e26620a7c43905ce14342848507076e31444158507076e0b9c28484390a1631f42868c5111be0ecc1da84a7094a4e4c4ec89db04b2117c004800300a61d2c3ac860f1e42107c33089c127ee288c4af8ae12a8e053c6ee83ad008e01149ba94df169a4894243495f85ce0edc12c80090006014c0b0895e938307244afc08d0a12141c570845f192213f4679884491bf10842118751035e12da1dbc43905ce09641db845f10ba2ac445ac42108461d2cab4485d89c2138c3a59572876f096422f82e70872002400180530a1a142c2838c49137226ec1db8c5d0cce316c34f8cd110ba138427186f3034e165425b485d80a6000c004850b0a0e14341738c4904b20edc62e845f19a2294c21c8435116a0eb442e847119c60f2c66e48b58a1a141c3968bf100ee2b2c431c0ab080501de27e810100ed20f60ae94fc80ef06540c781990e5e0d4c55d817300ee52921dbc2e704b210e4004800300a61bbc27084e70356117c28585070a1a312422784a10dde26ec4dc850519a25ca4368871d25da1d7212cc2e7087214342858507076e20f412c8c49187e31742218d6884b30b9c285850704b220f41db82e70872000c28388630976237a431c9c7139231dc45a86ef10c5237e21c82e7107a5ca446f93910352138a46fc83d05ce5ca421c8d84907b0b9c21c80090006143428485050a16141c63e8c5118d612ec4af93910e861d2c3ac860f00ea4bfc72143b785ce10e400480030a1a1424283883d076e314463584bb14d2323c6668b4d12be108c24f88de92bf141c284850d0182314246fc5070a1227642868c5113b61cbc2119391094a1d2c79083190cc22f5c15f8665a8064e749b343b7800610e4173883d0012014c286850711be26e461f89bb0976110c5298c5b199a199459a84e309c2069c0ad81570e921bcc25b83b70b2a00ac0f58f111b6a00b4219965103d1237e21c883d11be4e4421081a9093e138a46fc439107a1d2c46f844309c1237e3a5800308720b9c41e8507138e2724431cf21089e138242fc70f0bd6101241ec2e70a16141c12ccc670a16141c17384390a1a31249c98b9d0a1231f400480030fd64e4421080c501920efc2a185950e5a2fec12c82451c111fae285850713a21434624850918fa274c3a58f2108921382173c50d0a160b9c43184bf107a1fac7878c3a8fd7218c25f80090006217c02942fb8efe14a203bc3d100ee01e474b8d491cea1fac17d882f1b1a1f345d0483d85ce20f2431c2e7107a10e477984390e5a074c17380090e7214340c7850b189a2fbc602895f069a) (ReplayFast.packedGroup 6 0xed40a9938300a24e021dac0ab0816141c28680530006142462881530e6a063c39783b505fe060a1dac5eb0cc605fc0c281cb068e1c6c6048c5d0e16053eb5e88be821f000c2b8857d0a72014c1f287e7088102163be87770d19014e042957700a50216087814f00a6142428383b507de32443bd8777184e021464643ef876a053c22988ad101e22843f8810f00a61cfc284818f0332141c2228c2707de27f2222c0530a12141c3c285ef19190ed60a784531146226408780530006198c39a850903321cbc2838445191a0ed43bd8c9111961c2c1ad8ae0888b1ddc3c28c91088a309a229c0030cc61ce439786b6888b1cfc45088a30fe2226438583ef868e0d641a68ae117fa4d94baf82bf2cb62f5a1dac5090a0e142c63e814f0d5e014c001861f0b5a1e2438b80c11e860fac2b885c4821f053c029873b0a12063c28587830f0e043c60e8c7f010a16b415c8892821f0ed402987790f06053c357810f0e82000c1f7868d09721114243807707661712222c4b908f611121f7c0030cc61ce4284818f03321cbc2be8571088201c4b938a6a876b014c3c38779029e1abc08780030cc61ce4284818f03321cbc17384b90d6e1a34456857d0aee15c440783b514860edeb93807108810ed60c7872f010a0e343138f42810b000c3318739031e1cbc31086250109053e02983b50f0e014c0a785090a16141c63e877f1901053e0298509076a1dfc536814f18550ed602980030a12141c3648c8e829f0b9c029877f0a121de464a810f000612e4257868d2f2615f42bb96b115c9043e02980030cc6142432a814f076a1dfc3bc8787076e0fbc25c84af021e32545368c2b2f26232c572410f80a60ed43bc877f00060edc3318655029e1e1c1f784b9095e1e0c2a2853d0b8a1ce4284818f03321cbc0878a4329965c9c08080711bba2af2087c6530a12114c649810f14dd114e39c872f0cc61adc456880f031e0d5c4fe410f8b5a043c78884651e650fbe39c8509031e1cbc2858c83183a32042298d24876f014c1da87830efe053c1db83ee88a71424285834706b20d3456d936517f10fc6386951513f90fbe29e85450a16142463f8c810b8a16b479143b780a60ed400186530e8211121dac14f0006194c2a985510a7a014c3a387430e821424285850718fa0ed425981a7033e06bc095939107e20edc33d85090a0a141c6358f0919b20eb4ab28ea308d2357a1dbc07108660fec3f143b580a6000c36380030cf6132a0a7c0030ca6014c3a1873f07da10841db939080a7000c229845707660ed4a5385070a12053c4ec805318d619ec4ed83ef095b1a2c2ab44578a12014c28394a7029e31ac001867b294e114c0a7850900a6141c6358457076a27644ed80031e42109c0d783ef0aae1a9caf9946088af019c00143b5a94e053c28480530a0e31ac001867b294e053c1da85070a1227644ed8f2110550ed62568002829f114ca5380530006141c1f6885d116a0e8c32984430766127c4e3814f2aea1bdc37983b508ad053e001861322360ed40a745ab87da55d2229c053294e141c2858c6713a2274c2848c7d000616ac9e583ed10ba11ec200857708a516ae28485070a1631f41f685090a0e142c63e800310ba22d423b847b0b2a01da257c509097a31bc52d80030cc61ce40c781990e5e12bc670452f8b663332257c3d52e4d014e2978053095e1abc22f85aa895f14bc357805308be000c284850b0a0e31f431c84af15ba193c346857d0aee19461f684008c9f19443299578895f142c2838c8908be141427e8cab0c9e183c9ec84af0d19193e28585070a1231f439a8195031e3214644866307da532442e8bfb0ca60d4c346864f0afa1e62327d571284118e602980030a12141c2858c7d0dde117c1f694230ca621722d4c15d0df60d02297c0530a5e321c001850b0a0e142463e86630e6a063c39786810cfe0c7c6448c1f0b5218e445f880f115d18e622f870b0bd60fb42008795080d16a6285850706ae3222297cf0f0a5d047e1ac811e8a5f014c284850b190213a429240538182014a257c5770ae218e222ac3d107963a4a220c4af08aa3aba042c38d010a1ad2033c57d0881014e02980671962014c274c6cf000512be1e7883680cf3c3c0334259ae4e0f544a3411f89fa55b4319406787d6014c22f80030a12019c12c93910846184c307839f093e12bc25e83b5023e277c22b911a876b15f49c180150aad047e00184bd10f6117c28483b5079e0f542d68cc914d60744a6b811f15c604046a444af8c26000c284850713b2446c256c57d08af15dc20044418ae20f9220dc5710d190fae30b83b3084d0f9664e83cf10b50ed61da8eae84b3529c12c43b59e22118479942b3834614a212cc45f00a6019c26583a10006142428384bd13b2096421383b307de1a042ab425993b20e843408f2080cf014c001867508be529c265405380061424285805300ce184c30d82590c8a195432982b308363b8c7848e6301c6110441f882907d614bc6ff8d671a3109663a896e30c26117c001939704b215f49c180152235096600183e5029e3c82033c05308be000c2829391084e019c1d983b507ca053c1d0825887cb1424283852513b10ed61d0857d2706005412c41b1874215dc22b405380a64de2033d3d90ca6193c0d884b280a70ed400180670ca61d44b7186130c2e))) (q (ReplayFast.packedGroup 6 0x177c73c47e588624bbc435881f0fc91fd63bf84bd0a491fae2d8876f08624d523f2c4312bad1f7e1a39429207627723eec3470fba09bcb5047dd916e452413d90528fb71aac89947998ef214aa3acc5450a7a17123a7c0451de91cee030823700fd080610082a48e7305141a981748b0313d46fb4329847e4cca175c3291cc20bac1708d5c85d71cec7408f1d06523984b228f070e9e1d1c0d181ab01f205ac23281810b02369c1758f2d0e4212346aa458186523984b228f071e3a119439d8e8102d6038401e81090f4a226c2c082e31e590ca63ac8da705ea1cec74081a30356357478e818102d60ca46fe963f2c861ce479343298bd20df41c08e3506520a2454847598e763a0413e82631e4e58fc6fe473b8eb2345c1778da70e760bbc6d3875904fe345a3acd6431bfa0bbc6d3825b1c691cee793963f04ca37f239cc2811a2d07ee06d81d70c92037c43a878b03f60b1a39ac5132a711cbe2a2853d0b951bde05f81ec8d8f110cb0746b58cb20b6a351c0a91b7d112e2f78b0682af055c22584e28cab07240c046318ed2202440588a5111a18c435d464f86ee048c3de46398bd232ec10e8d808c571d9c0a384f519410b3635282cd06290c361a594c7028a56aa184c6f52e890a3e37894108327155418f8a610326090c1478a01144a091451c862b2a92395c52f8a5b0ed2181c156830914c60c341ad85ef063a565450988bb0b5e2c52184d54914be181c18f8a610ed2064c121877b20fe1bc4a2d831d14660afc1718a1303e61a5c38f85af061217ac58a87f48c57064c512824506ba28e2309d255284d171e0e794dc83270c5c0c943318e2a1d720c9c1932b92298a148c77b039e0d7c1c941938326297c14882ad0aaa2892186c28f140213ec186878714b90a46519819314be0c7450985ef0ec60c7c2aa8a61144a16bc0f9860705221f6c315430d89f6529c52e4193863a0c34aa48a3314260c7c1ae855514c228e4512869703e6064a186c555063a28941548a12851f0a3c18f8a60851f1554a058a63032e28e437183670ec228941228bdd281e0c5c18e8a5f14ba28cc5098a670a0e1a5c0f987e4832f05441b381cb28e6510c9b2419386a21b8c122828f0326065c19887fd061908c6128809304610a3e1a882450dc60a3c3ef87dd0fe61fecacb830c827704ec0e1955c8a5f070c9ae450b88064c7420544e98a9215042e244af8bde394a243c5650abe15a49ac447b8a8614ec2e344578a9215042e344558a8614ec2e2445387021e0c308875c889f1d2c1a04445888a113cb21837d2d59113e2228eb31c3e09846f744459c3e1114b1f825d1bdd111670f8e732c7e37bc12d82ef1b1508f62ca823d0aea17242e584418efa18fa219c6cb295d05b60b68fff02d641020cacefd032a36c4219800d076e3b3c1e5948319bd10ce77e83c907aa32b220ec48f09850f9636584c0876f144c28a815a876b08dc6a04195832a381412d8e3e832b1d5c0db85130a2a065471f82711a3e569c15283ff25f63ab477e83c31d9d06662b58f450d0d065679c82731c7d063e070846b025f191c21f411fa372032c858410f89f60704ac44077897e14aa033c3810c321d72029d43f0c81000e285872f0332063c284850d0e72000c331805300ee043c0338c470a0212f45288c55023e10cc564411f8a1a019c0298509021e01dc2858c47097a3154528852f1666047c18e8c06823f01dc087850b0a12014c2868067188e12f4aa78c5718aa063c20e406780ee074c1da810f00a6000c33187390a1a063c0cc872f076e12f408f8a3d181a300c0338433156d019e03b810f076e12f41da80670005047e03b810f076e12f41da8003023e019eaa794d702a6193c39f84e50d1a127c033411f80ee043c1db84bd076a014c00186630e721cd42868195031e066439783e5025e310c567811f14ad04be029850d031e04bc568841d88a622b412cc80f100104be03b810f097a0ed402980030cc61ce4286818f03321cbc0978a4d188a0d6412c412f8cc61ce439a850d032a063c0cc872f023e5e6452c411f823e04ba1f2d50900ed0ede03b83b5021e37ec26343b5821e01dc02980030cc61ce4286818f03321cbc28584b9090212fc6268a4f2e4e01c422a844102b716541dc412f988a10cc631410f85ce01da004c15b001101de1da810f0a16141c28680531892000c3318739031e0664397812f00ee127c1f284bb14a6316c1db850d0a12141c62889bb1372558c2ca86f3032213921f2c12f00ee000c1f286cb09950f96097807700060f9436384ca87cb014c1da812f0a0e143422087e70a8a44042858c4900ee129424f810f0a123144001850507ca1a34377875d03564e6a1f2c12f09d201da097c10f025e4e0c1d6804f01a904be28380530a1a043c4dd89b90a1631242848c510006120422183ab025e464435381a72b350ed6087850d0a0e014c4dd89b90a1631242848c5100060ed403b841d075a384422795d2876b141c029850d0006198c39c818f03321cbc52983b518b6132c24084552e4d0ed628380530a1a0ed4565810f0a16312400184bb0d9630fc1f281012c624e0c0288d4d079632da219c10129950fbe028811a80ef014c21980772ac6121a1dac0530a1a14242838c5102a626e42858c4900060ed41f78481075646421f7c0530a1a14242838c51021e) (q (ReplayFast.packedGroup 6 0x54cac242af8396243211ed51d259d072e055839d0742100a08fc4b90f3104560e583670301014eba08f8c805b59dc0298381047a251c08a802d0efa1d74253946a805b018cb3b8053047a251cb0c80bf055e045408f946b26f601fc02380490702168485884ad2d1a1d3cb0a93910bce0c14abe84a7005a124c9f6834105e60b149b6936b093e340c22f82cd04f2406c9dd900e859b456c9dd9198858b0e7ca3182c52522155c330849f214245e48d19155113e4672162c6b32041087eba09168822b167445b87e726f6560a016c053047a51ac031821f005a045210fc4ad0b4215642b0856d0b9609c42969072822b08f44a38053070259dc9bd88b7094e114c157811f2b9e0c14256821f00c6382c9f68271022a3a1419381e900fe1f0cb46804901b60d04179895f21160b1482b411584e609c40f187dd022a41b482d80df1ae60bcc848421f847a251c02983812cee087c9bd88b7094e1d743be8787292e08f44a3821f0f0e014c1c0967726f622dc253875d0efa515c2b8948308a60abc25682cd0e9e4db44afc49f091e340a253c947023e17942534787847a18f4166c053047a251c166811e894f251c08f9619073e129a08fd3cd023e44b2166c23d128e014c1c09677059a14cc3be875d145e58641cf821f094f1684ae7937d04ad0b36029823d059a1684a3542cd8c3a014c157823d128e0e04b3b80630fce518cac1949926f6177c18288b72b9e095c1668333066e1d3c229807f00920bcc3c3895f094e45648bd96f52355129eb3b8053070208f44a382af0c3a1f9cac1937b060a52642ef88b72b9e095c1668333066e1d3c229806300fe0124179878704e2129a4afd67700a60e0411e8947055e18743f3958326f60c1425694990bbe22dcae78257059a0ccc19b874f08a6018c03f804905e61e1ca3190a504e240123c3c22512be1e1c84e83cf2135257e8ca83cf22fd1e1e3c39151079e45323c3c49301be192416380db112a1e1c8bc849f1a0645dc22f93ba8f0f157467446b3aa1e4062256c0630935129e2ef825726f604c418287e70196518c24983812cee018c199833503721d3c067900500fe416402482f320e6423c23993bb2106127c84342cd80a61f9ca4c85df047a573c12b87e72b064fb44a3961900c60e7c24d968d26fa0d02157d5672b06399a11ec06300a602fc198937b06364fb445b849b2162287ca4c918f0b424bd403f80452b9e0b34b3b839f094e3a14b4681310aaa02fc050910d2b9e0e04b8c823d27221e2426582af0965129e031849b00fe01242054331ab064b9c15242cd80c61aca157c75d09b604d211ec24d070228243c4875d28aa1bd42568302843f014c031958325ce211209ad3f508b503f631f86410b2a518a042c2cb0629014e11e80fd23720abc511863d026a46e407e82af1446087c03a805300c601fc02480450142443424d823d073e030441394c30bba0cec32081c9010a0c94166895e810b1ddc28b85390a8a0fac264948108ba497c0428a0f160a43a49a74135ab9e56948dc80fd055e087c029806300fe011c73383bd0b3a2f0409a8102855f03f403a8063093608f41bd81cf055e0cc42ce8786855f073c1bd80530a2e03f4031807f008e573c24d8dd70fba4db412a82510992129c2a187e727ee0cd4b8996a0843f018c03f80472b9e126c11e91b9043e0aba4afd2910aad22de2ce86ab2c8d0cc60e79677116e0cc429c8786916f073c2a18787a9861f9a198c3312a321802198c77b0662502210fc27104be09e410f895e80a7018c03f80470142573c24d823d01fa46e4b3b839f00ea22dc50583bd0a72150c2a2859d04aa28e40298a2306f61e1ca07875d071e1c5492a4a3980ea0aa415b89592a322eaa505c0c1143e035c0e78958916f03f403a8063093608f45058a1f116d282e07e8075047a282c45bc8b72a322562505d5cf00c60ef42a182550a8a14e407e807f008e028424d823d23720e7c0298a232b9218046eb40538f06014a45bcb55055a2bf211ec0fd00c617342ca956328c6251c11e849b0182573caad838e8c2b13ec0e0948e8a67167434f9646843f5694888821f225d00b6016807e855f0abc10b88b6855f40a4112900881fb14cc07e877d128e1b5c32040fd80c60abc0609465039e03f2158c4db091d0abe03185332372558c733807f008e12f4038831f05620abc5d48a0b0c2a048c18d8af28a6714cc519c31f28c914ce031839f0efa251c320863f0b2a558cb2380c1104e177429949478c1e4402299c77d0936028419d80d720ee251c0d1865b0e690abe158842b057a10c45c582af0a6528be2ec85db0eb9288e4f2946493db048caee48af915e0e4a4f2c0751089277e14b95451d09122ea1285570bbe44b20d8c4910362122a4eecad7182e31ccb8d8c7a93a317642ef94c093930ad415c8b54938f45a41389066872351541c8875c8d331a64092972129ed2706329845a8cfb19cc33e85568933049409e93c1093126e62f2834092bf257c10f82252239257e8d4821723b9251e34f84b291d30a949d088bf815a5d8242ec5df10b922ee42182c8916f087c81048af83420a92451c649059122863bb86408363194c0d84193832628fa449c7410ea2190242ece8504a6024c152485b824a5c8424e4845817e0a92413c0c1104d20fe0e084ef0a4120de051833a8ffb) (ReplayFast.packedGroup 6 0x5e444e787d312d90bf6012854d21be0d8417e836704ae428c01490b904b6514a384c2c50eca198c012854d06a20d5c07f802904aa04540a8898111b21b8427681c52172521c1358485950621a2209c329090a0bcc209410f821e56240e288d088271d9428b839f07420e8c38490d921ae350c86e90df09f6257c468958509c207140a081a703521d2436d874b096e10a4487841312151c263b286630a2e20cc14e835b11a2244c0e286e1290e21a444c870904ee432a419c765073e0e841d1883d2b0a13840d38749096e20fc1a988d1123e20cc487483f8eca263446c897f10671a5409281c5299520c61ad835112091fee38487c58dc61b844c0437386e60de407f895a8f7b181430389bb059a256a11ec86f100608f23ccd51718591cf639e903704e247a239ec25b04ca4132394c1ad0eb91c9e2b695908a3b14748bc468f813628b225ec15106790ca625e868f0652114c1cf83c3079e08fc990432988a60e7c98a83c506511a3e2298017221518ce90e83c3079e4c8228ed183078a467a25ec39d073e4ba4229801f002e01fc11f930507924bc2253c7650615114e1ce839f11f110de88c82171f1507fe2c781fe8833441c2349344855f25e43e989d6826f00942a682552a8500a609b89a3073e0e844cc8993085603fc4a580b90c12141c01489b706f20e8c3c382af0646267c48484ef0382147443388310f2e10641d8868f13350c8e3c38025073a02ac28542af805226dc3c3899f0282051c0a5890912fa0d940c1423d90e21ca441f4137805254244db40a58d121c92014c029014a17ac5164029805202ac48440a5826e268c3b280291212129c05282c5133e13b411e8709055e22f211ec23d132e00a4484839d0746198c48642af90de146a11ec45f026e268c0148909058a267c27680a5047a26ac3b284a70a3621a444c870f068e0aba052c23d135604dc4d18323014908f609b89a3086e308c11e4437873e0e842178436847b04dc4d1802912120b144cf84ed01fe252c30382ad160d04de01489090dfe08f2014c4a701fe252c1bc8029135e24a43b0813708a6268c25e863311821fecae546338a1214344cf8f0f132512f639384a707460e844be883d133e051c01489af0ec224a407f894b06f204dc284873d097a1ef43cc863313351e661cf83a30d1f1f4c4b5812311b9129e1d083a30dc6129a229c137005226bc3b0892901fe252c1bc83a10746141c0e084fb290e219c437887d2c3e129a09bc0ff12960e7c1d086030c1210844c94029897a114c4d18765005204dc4cf8947133603fc4a583790f8a18ce09288dc897b03fc4a5839f074202e421bc999132504de01489471336114c4d184fb0eca03fc4a58379073e0e841d1883d12fa1384ac281450e9606a4214899301724f7446e402988a6268c27d81c10eca0e841d18997005220f44be814506a6521c43486ed0c6500a64cb8453134613ec0e0816100520e7400b839f0746267c21b899b0fa625ac46e811b0246040487890eb07860f1c09b443789f607043b284372aaa521a229c0ff12960e7c1d09615135612f44cd8453132e13f4347899f086e215441989992952264a347c16108a6265c25e899b0052005c1cf8f0f1326237408d8101076243c2229c4bf147d0c8e1cf83a108a503fe07f86f70aaa26dc3cc868f064626ac16689930a7e15341cf83a106de18042f78a628f331a3c07f86f70aaa26dc19189ab0ec6242429f854d073a0e841d1883d133e13d430085ef080a026c6fb8727837a2372347c6f701fe15544db835b12110c8e07f86f70aaa26dc484835b0dee03fc2aa89092c2a268c0e0949b048626dc1ce83a107460c8ca948aa110d225f4376883d133e577c6e985eb2d990c8e2aa961513460b34052429d92be282c49140ff8dee03fc3c3940906be00942a6825729821d5c05f9507039e0e04014839d0a8e0e7c0af81b9053a5b1c19182331f4d03fe3cc86f7121254244d18727059a264c0a384ef038217ac286839d073e0e8c215851d10ce21cc53385fd135618143b792c301fe4bf475392eb09a610541d888790f7a266c347976c81ff10ac277839f01fd299e27783a1264d299604694c094c74b24966840f25a92986189821094b30c5c46b4a578bde1602529c39f0746048c0928a5192e2293e3e989d294970bbc6eb4a43948627ac3b789f294871da43b589e6928f12ec4a34a0b941627ba51fc39d07461a0c2444a3992021f4c4874a0f8e7e0e4a505c4ef13c5257e4af84f509f6276a4afc91709da244a4a3c69f2dc524a61cf83a30d2e1a544b587d31335243608b848e8c6718cc46e44bd8d3e12f4b714799933e1e1e1d083a31ad10b3630d82cc894f25f4370883d133d0b361cf83a1019610a2157d615055e0b34253874f0f0e1e6245bc0ab03091e662a8801f0a7e0e7400b839f0746130c9a1931f260624a423383c500fe4d3c9a685c30d191e1e3a7839f07461e1c34f84b7034e060a3c3c4a70aa214fc1ce83a30d1a132c9a1930308ce4d3a3a7c5fd0e4f0e74bce46b38d661c9c8d346b384c609f491144a7858a0e741d084a713b613c4bc389ee894f0b141ce83a109ee13ac4f185fd01561022166d615059a0aba229c60f08410b3648b839d07420b3427b978712450b3648b839f0052005c08d8ddf121610ac1ce92f3074643dc234932c858b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe7e2cb823728890e7624f956686e70d0419e85e51acd007e0e3842f0c0a007a1b5c4bb26910d4e9b78ca509390ca63a887430db10c8e34e85a2861743a420c930885fb000437a86f920ed0b367388fc10c9a3fb2162c4f309fa13e4648416d82da413a157c1e103be1bec1a2429d89f61c3a0b9cb3f15022c8cb8d8b44803f1dc49c34017802e3f0c1e692be802f0f1c1e28fca80030004190801f002e01fc22980010dae05ca0fec3d3242904de1b081c9015650b2087c60507bd03fe3a487208053023431f4001865200a400084ca80535854a8492ce8003043c14e89eb000200a44b180ff2d6a043c14e89eb0052258c09b80fe83970234422414b8ee6052a014c001021e23c40e281cb00521dcc54a813705565142000c10f00020e7c1d08999138610bc3a789f283970c7408788f1038a000449d87eb211227ca09bc10f00020d540e5891e821f043c3a78000821f0e7c1d182af0fa60a7409b80010742541446f82fd0ed61e1c08796d50a36239c277832311a1043e3b585070f0e0e741cf83a1074621ac43387ad1f9e01c40fe88e711ae043c47788e106ee16b4302932f2652134c43c41fd8f0e0e841d189ed12da0b149979329099e4cda0a6c3690e41052e6e58a94826f0b34000839f074607f44e987d312e223ac09b8a4313ce072c48b87af11d606f41cf83a30fa625c40918001073a04e407c9180826f04dc0de81c3122e0dac01441378742209c4dd81230f0e276c2848373029a1fc4af481f128d6256c05c8797028e052c48b813713090536402814d130a0c2c0e5891686174224014834b13f905360a68917211200a41aa89fc829b0d940a642fd885610c44df42cd89260abe0008689053a0e741d184c909110a76a84800084b31dac47241cb873a0e8c344890c829b1ddc378953c821f154429f854d0a8e0e7c1d186950d2e238c3e988d680030004087814d0396245a0fec39f07461a5434b8a5082e70e740fe414d8002053408789ee829b000408788eb13d605cc4ad8259137602e4304814c84b30e7c1d0899882e71d840de8a53073e0e841d182cd01fe26ec1ac90db0a1a5bcc4068805100e01c43db87f9113205cc4f387bd04b2276c41e84e1130a56143a4961f034e12dc34a89d284b313d42f7959482e703fc1ac816107420e8ca4d824301aa548c04d8985107a0a74a5a89da829b1d840de8a5306e60e7c1d083a3029a276cac284e10282069c3a486db096e2a744e9414d8ec206f45298373073e0e8c28486e1028e066cb6f887d12e21a54527410fac2a4b3a012c7830c7d00060a6810f04b20004012971b005205cc4f084fb0eca0704a43886b114a1fcc3d6831712da57a44f6940304420c74497417389f61d940e0948710d21bb41ce839f07420e8c41e848f2b0a138407c8141034e1d240b984b706a65a244bf4025804a5c6c0144025804a0d1c27d87650382521c43488990dc21c3c2f581470d1e0c2a012c38301fe051c37084fb0eca0704a438869113200942a6835b04aa0c2c387827904da477a0a6c10f04b213ec3b281c1290e21a4376886f0002141c47882fd11ce1b840a382af26ee053407f8029068e2354aa4837911de181c209887c855f0d6c3b281c1055e0c2a17ec39d07420e8c41e88d9091e0d4c0a280f902e50abe04d84fb0eca0704a43886911320e741d0816710bd0966000839d0746096448688d084b300041ce83a304b2243448f4259838a043c3b280010a2e141c1ce839f07420e8c15787a90f5a211c43596d5290e123c08b825912be20f4ac284e1116a24140d387491216587c25b8411093a243a157c001073a0e7c1d182af0fa6243428b890f024a577403884c908a50abe0e2839d0746123c07c81170272048c48041158a2e1322087c8f5022a27e40e28001073a0e8c24780f9022e248ca3c810e822b0e7c1d1812502460aba087c76b038a141c1ce839f07420e8c47296d513c61cacac284e1132222d40a081a70e921b6c1ba89c50802100c25b842f0ffa275c4fa81250d2a526c087896680030e741d08863000227e447a86631246045407f8967090a22ac17e44858ed607141cf83a1074621bc47289e32b0a138445a8141034e1d244e295f1096e04944eb42fd8ed60e7c1d182fc822b1dac0e2839f0746045417ec6b71b9e1a5c1574115915622b4437880f11ca0e24395834b1321000622f82fd022a0002209c69714b10b162d6897484b30e7c1d186950d2e28e2000c66304b20bdc00042598eca145c283839f07420e8c27d895f11a2247c41e958509c207144828141034e06a43a486db0e960dd421484b71216243c0928695021e23f407f8d051001043e3048dcc80031d94012854d07420e8c12c80ff00520954000835b0d6620c446885eb107a071448994870dc21212000c39d07420e8c08786db0dc61b8436e84e11302278448988e706ba1c4407d92bd25964b64000843e84b3071c87e825910e5045617e866301f21d941ce83a1058a045427689e111ce071420983571002202440388a51132100435b85eb0e621c2a08ac0f9022a43f4209c02906ce22da08ac2c50eca21a44398899101e104c0e2880100520d9c08a81510ff617bc3e2870d06a254cc4c44413858a239c370870d06a20d5c46c802902a2045217ec413022e1c2416287650cc60bf427689e111ce07141cf83a32cc2) (ReplayFast.packedGroup 6 0x542409c415183ca05440f081df0272516c00f8245130607840ef813928b6007c122890303ce0d54ae4897a83cf077c0ed89b103c204e4a2d85fd130e10c491e41e582a2097412d828882a307840ef813928b605440f381e512f5054609c940903be076c0a8834f224204e400f824705560ab413989a70bfa4812123c1df02a20d3c8ef41e7a81204e20a8c01f02a2246430382ad03ce0d24483831f063a0c5c467891d11ee23fc0f981230d2e15fa0f3c01f02a2246415681df23bd05460f081df0272516c00f954902a2241a0f2c1e103be04e4a2d801f02a30aac12391de82730a340a881e50272104400f81e72c2a37ec157824512f6240c4c3898b055606fc30385ef0b5a250a157c5410a9e1804146815103ca04e420881db03be448490282730bde261c48c89a72a4656a4a9541e7851a079c0a881390822007c1838413048a0aba209c90309f6260a183c90709f62682157c1e5003e077c15591de851b079420941e7803e10440a881e712f60aac0f2924283cf079400f81df048a48020a8c1e103be0cfc39f833d02a20abc09c81e7294e106427d830683cf07840ef833d02a2079c04d801f051a0aac09c876702820cfc36d81e503b6328420f85eb1361107ea8d81c3119d106648884ed12290c1e27a89d8851b079c0f081df067a054404d8411120e04e4157899d09ea10644b4819d02820cfc39f86db03ca007c1bc81dd0a524a5490091c513420c1c14687650f71079e0f381e5827210440f081df06ae0d6c0f284bd120d04e620881e103be26cc09c834906aa263c25e89208273007c20889b30556077c09c893d083e07cc4bb84192a76263a20fc01f082226cc1558484827310444d981db06320c8409c4289803e076c0ee81df226e44841449114827325dc47989f703861db44fe81391011104620f85410a9e55243008410883f0c742a0854f2a92180400f81db03be24cc15489b0883307840ee81df067e0cf43a494b2882702ac0f34411803e076c0ef82ad13610d2e10c8fa2803f52f400f429d83c2077cb40424786920d5448141e593660d444bd4175897e14920a7c35b0c5500e62a0854f0c01007e0a7834b003e23ec01c8411048e07944a49453167613bc218842b12a62574a58894c803f053c1b6801e8073053c01c81e51292076c0ef82b9071e17f44ae414f848e07944a4814f02ea0ae44ae88cb2a3a253446996d912ad05d64b2824703ca252414e895702ea56f44a7417582ea254c0a781530072045c1efc1c902fd0a760ba8953003e053c0a98039039a0bc40bf4175829e259401c81db0a82153c2a481df02ea13b42788957129e5474a0d895d0c0225842e285ef0b5a2eca0bac96503ca25243b3824708220e2c4068803029e007c72985eb02ea0d844a2417592ca1b8401c94e107ba101a0a7c9650822007c12381e5129223ec1b782af12a613d40a78957294e1e0c4ae82b9095d053e0f2894911f6091c4b28767003e0dbc15789530dc210440ba85eb029e0a720bac03903b6077c6eb40398822007c0f280ab007205d41d1c2af06dd00e605588fb0746091c0f289492a12255c1ef86ed100e567c73d82b512ba24943bb80390c7d0f7e055950912ae23ec1d1809b048e07944a48dd312a61bbc1578945295613e44a7868907be1c72208c1e51292070c469417592ca254c0f289490ece026c12380ab11f6051c27a841f02e90e8e04d801f048e07944a485eb074625943b380ab11f60dbc0df82af0b02254a1d1c01f07460db447d43a383ca25242fe895d0572007c38c871507fa17ac04d8247037e39ec40694a70f6e255c6e9895309ce06a40469391129a049e302842f0f41007e12381db03be079c00f89b10746096c09343a383b6077c161d7af22dd079e0ed81df03ce0924160d01104be4482124c25b04e240ba0f3c1db03be56ba00fc24703ca25242a0854f03ce257430082b90dfe490c055801f11f5091e0f2894906920d5c4a283a312c9079e0f380ab11f5079e0ed81df0bfa58544b2895709f6490c8b5825b24010796229831f042a115c20981e52a9210620f2c41308ae07740ef81e52362085c8ef41e583ca079c4668411128a115c18b894108260924123825b093a134c16182c11ac5134e0f0922a893b115c242c1dd2365104e469845706d20d9c4b2841311f5115e208894508ae0d3c47d445788ae10441a8894488af502c4b24419924a25840ed895d08ae16bc8b64413882613ec20c44138826114e18e89248833074c4ab441388260c5c4a04413882225144b08761037a104c03c95ea88271b8c0a287a90f561fe437688992a4605d4136870e882307840ef835d067a0674507833e855f057415743dfaa12255c3bb895d11a65afc21795771299007e4b283a3128a05141ef894f0d1254244ab84ef12a61bbc0e081e103b60c0c392872101f217f43bd895d003e252473d83490c190f7e27c834baa12255a00fc965074625143bc877b0eee255c4a4895d003e0d2a1d1c1e103be0d8ca2d434b924a25943bc8957038e1dd44b0875f03b60d2c27c816913fa253c40483a30e320c64469813912810e8e4b286890e4a0e8c17881db03be429c13690928747077c13f826505e242ea00fc6ef0e861dd44b0801f0b56253200fc2bb0b5e007a1d0c1c109f6269209cc69702461eb43f988a502724d9c35b80f92bfd)) (q (ReplayFast.packedGroup 6 0x4ce0a281330312143c289867f098104ce0998f3b026600340b08d11060359dc76542ff86e21c9a099c2ff060204ca17fc2ff042a05140c4867f0b990bfe0c487450bfa1d5c31f41bf801e20e20b0c14503121d343a2857d1d1205840df821505fe336c36682f71b5608646ed82f32a7a4d1a17fc00d02160bdc17f41bf828a04cc180800d037e042a180ce89028a08ec71c8dab05e609bc74141bf837e3a240a282f71b5506fe2d281f1026605840f1824082c358a40a24133826605842878511037d0bfe0f88e91044232fa0dfca81167e13bc59e4133828a143c289813308ca06fc17f83e50afa58ac6b042ff828a06fc2be813308ca33d20dfc85302671d340c48745037e1c8c0a28ea902663a8423782ff1ab504ce0a28ea90afa04ccb158d5a826705147548f4b026506fe0a28ea9036e06942bb81bf06023a841ff83ad01a50c060a28ea9037e11bc6ad8d451e1506fe0c485f7028a1c6c0b081bf0e9a06b42328461061a0fbc009802110660c04074834104ae0dd473b8d8f04c637ca1bac3ff06ea00bc1db96711dca3bec2078eca87df1194230830d02c206fc0a2885307fe0dd401783b707de355c6a9840f1a9d0dd60db81a51a3658c4069430d8312051438d965d07fa0fe46f98e7704d234220a2c7450e9a062438e814507fa0b1e0db81a501ad06260b0818910be598a0c4c50f0a220b140c484eb09e22bb20c4c5110a1e0b1457384f715c105160b0850f0a2205140c482c7037e0c341ba82c509f217f464643758a1e14442158ae0861b13ac27884f315da17f457441bf837e13cc28785110a2a2b2427c8c50858f05140c4850f0a22145416384f309f210b462842c7828a06240b0842d037f143c2888515159613ac564418983123bdc7378f0508e20b1a0c4c4631e0905162f581610e9a1d1428785110a2a217cb3187210bfa0d1c24a814515aa2b1c56b842f0c0a1fc41b48f86828b1d343a2816110be598c39083470bfa17ac28785130a2214540c484ef0382319461e885518da1dbc30287311f0e0d7c5f98375028a06fc20a945914b506fe3b794a30a22145461e86050ede1d5c314862f00aa0ab40f88845172106262f5816110be598c3a687450e42143c2fe8c730a2231ac26885150a1e30fc30283470eae06dc1b48363182a2fd415c81bf031253b418689431726103c12187fa892b1d343a2816110be598c39083470bfa17ac3ab81b70a1e144c28285110a2a329c42c836906c62b5461f8c6b18ce31cc60a8bf5028e181415c8e7b037e1dc4374830d1286203440281890486200c43c8b9309b212543fd485f82c2143c288885f15a62b5242fc50f0a2213ec27a8c6a90b317f442c84ef10aa3b7242cc5fd02c2145456b8ac7085e3b72163c2c71ac120ce42c846308c235dc6b096711a9505860b082f310bd20962b490b30b8105867448160858f35dc231846d1ab620946a5416190be0bbc16e82c710ce20cc35781611e6236ac73284710ad600f406f86491d390b1e42f82dd05de0d9c43381611e6235846d58e6508e215ac01e80df02120ba43cf821501b60c9418282c690cf0bc442f48638e021c14747485f835a060a42ac5110a2a59bc61e48478e9a1d144f8483f908e20fcb2e8eeb1e3636f241fcaad04fe20fa423cd2919e2345413384cf19f520fe6cd84cf1b4920ce42c86d71ac120c677284cf1e151fee15381f100a91fc60e387308fd7124467b84888f8b15742b08dc28f27070cb0e8a41024607c42d287932de51ef62fa85fb0a351ee6288808d0cfe1dd4377871d0eba1ebe2fb85ff0d3519d634086750a351eae0e1876d2e651e861bd878527e91e5e11d930c8f0f0384234843c8ef315a423687012cea229a379c4f50de51c3e0a9870e8e9f15bc300406b80d63f72398c2b9163105363bd868902991cae0e480ab02ff1acc0bf472986ba5522388c0970bce0952387c1c929111c360f894410b2e042a064c0c900551c2e1a281b9052e51ea384c4432ece566a379c1472926214486d46eda72642c221fc0e1087d15262a485410b951bae7f9930707a24cd2037c5490b2e1654037802a8167303c5e58ac5016630e236ec955005516665e68a4118b5067e25c852b033e566a245c599262d0006000848a8cfb000433e46db80021bca1f1c00107c5002600080088d6f00048e546b38002551a34ec0010dd51a6e00093708d1f000453e463980022c2a0f5c00103d518ae0008a20814f0004053460d80023c82303c0012eed171e000960c8aff0004add4565800250922abc00126f9154e000954a8aa30004a1f454f80024efa2a6c0011161151e00093fc825b0004096453f80024dfa292c00126e900ae000802a8a3700042ab45098a12096c81a4509a252097c80c44bf897e4daa283d68d0131134e138827320e912fe138827321210e160e18384897b1d2c32041ab83561ca2253c1c1094d08f6277823c895f1e142e344118d3610420bac77f02e912763b98a94890b4fec31c42018c22080203bc77900ed115e3b9921288a724ac00f444d811e5152001c0031c59107e0018ef885a7123c169437786ee5b7a20cc037215d104e2a9844c88231514b7343078eca22e2157c6052da10a36b4291748513590c9de4247a9324fba122c11702fd079e2b285f0827304e4055813903cb5a340c14151a05a098c806413982a2) (q (ReplayFast.packedGroup 6 0x6940d6884703ea07dc07c816b0302058a0fbc0551ac204cc08c80550016382c735800d046a056e0ad8efa83eb015474141b3828a078c02a81330a261444493830282c7144c28a940515bd056e1e58ef519b505160a281b30016058c0ad822d261906de4318cea836701546d54163828a015409983a509220bd46d54145801607c43ad874d0e8a05120adc0550266363c17a8490828b1c3408585710d9a50f202ac00b0266143c2898511028a0154119852d00c2382c264910d091e11742a2831b0421015600581f10366003402a83cd001607c402a83c919a505160f8875b0e9a1d14386810b046a10ca005c50f0a26002c0fb81451b56056c0b1800d0366376c752856d0266117c0db8ce482c3058474d83c719a5056e0058163001a051409984812cf6376c785815b1dca59741fc83fb155d056e1db8ecb099e06dc0fa823f02b6336a0fac5130a22145459983b1168d06de10b8e3882c7002c099816309023bec1ea83c9036d058e00581630436143c28981f503ef1b3c26441f58ac204cc22f8ce51d4906de1808cda8313133c57340b389da2a12017c5df0e361802005c145005e002c059856f026606dc0d281b30fd6151406c823f0b961abc09987eb0c8a117c7988ea5104a36aa0b0c3c30796332a0adc3cb1df502ce00583ff058d002e01785130a2a0584005815b1db5002e0b0800b005e04cc0598189076e353c2418eca825f4824003812e8313144c28a815b1d2902ce0b0802f0a261454059870102b63b5a059c0b30ad604cc22f85c11032221c1d28161005e05940c481b30911062628985152bc2056c72c41658ad65a2a0b0c0b3001600bc0a2816102ca06240d9839702661fac32281f50b1e378c6e880410ef107d62b581d50266117c0fa85c11d6e19bc44a88750ba6175474c965d1be507d62b5967483130514017800b016605841cb81d50266117c6f28f4f1d7a163c5cf85c1102606cc3f58645031106ce287851300b50596017800b0a1e144c0d981651aed06ce017800b0a1e144c3808d7102cb016c0a2800b016605841cb81d50266117c3f5864502ca2e7c3808de51d7a163c2e08813031321d42e985d51b6505967a7870505e23a3a0b0c13302c235c42418f2a82c304cc3a2874d0e3a144c288851502c2120c23a8d770e020594a098c8282cb356c26781651aa505863a2874d0e3a3cc428885150e023584b368161282620c40b2c3fb107d058628785130a2a32246ea8c4e8167002c0a2813308be370c6bd8dbd1a6a158c0b081d7016605946cd8189073221d444a86690d5e143c28984c91b5505966de965d1afe09846c1400b828a002c6e18d7b1b7a158c0eb80b3036605946cd965d1afe554c6ca83970b1e1efc40d826d276e33c41fd8d8e82cb370c0d981d71b7a06240b241b38c8e19241b88da48313144c28a85850b1e0ee46ca4165873202cc6e18563020b21d4b2b40b38ba617546cd965d1afd002e00585670ad63d3a005c00b1e9e09cc727400b81f200bc099850f0a26002c21a805b0919002e00582ed1bc5002e07c802f0266143c289800b0922016e36b84c880171d143a6871d005e04cc22f80b3042a085c7248701001619c43578dd90b99002e38082170432085407c8133112a226c44b87a5110609fc082800b0a6a17c430f85cd0dae1234af08e1680170edc09983a903aa016c0058d0107f605942e988750be216146d041658a2614440d9405b807a0754099845f0a26144428a81091e7e05940c4805b1c4e163c43a85d10ba60fdc0d9ce5b1a1a3b8202dc0812b9e1e2c02d8cce820b00f4133889b0f4a225406d870104320754099845f01be19248e181091e7e07dc0fa816503121e2c04081048313144c1cb849913a90416288851510ea16242e885d307ee37e2059c133075200f42d281e90f961f243e387a5110e220c05981050e023c5c23a8f2a820b04cc22f8757036e19bc33885350c921abc0c485f104e6099c30f85c50a860a9470e8e1728be37a2059c0f90266117c2878513034a06b428a834702d61c140c08aed15a22b7c54681050ce20c64190831d01661dccac541898a2614447368d0d1e2d0586322864719ee3692017c145001a1f142c381330eae06dc152816103660624110830d1b1e33c401780f9113e123c1b8d5e11b0d0c361388cb284430034099845f044106260a28587036e1d5c1528161036600343e2813308be4ee40c482219b06388c10d8ce4831300340a281b70eae0a940b081b30312569c7928f3504b60f3c6c74189880259747928627015606246de825b1c1d06ce006874d0e8a4ee416383ff0e3a06cc1108d9f04e63c02110c3ff0e8a1d3438e81b3036e069431380d9015659dc0c483c91dad06263a2874d0e3a143c28882730e023bfc0c441b38a1e14547178e490c421c0465c41898e9a1d1438e8dbd0c461c0457841619c9e370c138825b1a5e384c13995a71e9d05160a28239036e069406c414585ee0bbc0a2816105be1d340d687450e42069417a81810ea606cc18a863b0b0e0034287851114064c343a681ad0682062473e83cf1ced06263a687450e42143c28a89fb02d639fc0c48ebd08561c1456841898e9a1d14390850f1cee3af44fd816b0e0a2a345538ac504422eea0b0c13305ea0bdc0b086d70f2e12420b0c75303660b7c18a8325028b1d140d282ef0725) (ReplayFast.packedGroup 6 0x26a2418c26f0fe2217cad3825b07fe47d4a32810307a20f0c4188f9290bf09bc12495a5002200644298859847e0352429c07f01a9200e31a95a50bbe217404a88028fe31fc4139826f10a61c44ad3975b1ace4b54970882b0a860f541e48fcd0fce4b22429c7f104e6096c137920507fe040c8f992028fe309bc138906b04921c44830906301aa214c41380d5044a09bc138906304e641b41e783c920ba417c3f88579075a399cb18849f090641a48379065200221563238d3d2ca21efa429c22504e609bc138906d04920f3c82e87f10af20eb4b1887bb08be11d4241906f0dfe4194800803d0331211e0e780d685af165c09c95a50bbe15bc00c809504a6146c16b86f5068121062378ce485ab010c03082d4907f2bdc59042d59ace023c2a182d504a120e61e4916090670f0c8b048318c5e47da2abc557068518be317956290530f447b7481597060ab461a4803827216e42b786370592146a16ac1390056084c0aa82d506e51fee04782510272010c03d862b06e60b3c01547f1ae82271a074c0e900551faebc4857525211c1e38087072491022e1be82cf011600aa2ccc59918111d4e8a59055251d136e1be8363066e1e24186445da27a45148a0800d201911265c48aa524e50ed638a830c86d744fc824827b247905e692a85c480b716e43de40538e0e1c149a0401daac608fcaea805f06d6016c2b983b5047e575402f805d0fd6035c0e784490346589400e87530032520cab1836b0036014c0bc44498d9a172c192859320f5014e2b9868b01f2123422485cb064a164c18a82dd00a626b2224c6c30da611742e481330a36112432d83f703ea101a22ec5450b6e0c3422e84db0dde48a420347eb847e558caea805f06d6016c1ff8573076a01743a980190d16520c3cc47e9960649923e6d14523d6099c94347c5897612dc3a087490ea21d5431f84328f7f15acb494179847e05e221dcd9d0be1001e9c6883b2412001c21d478b8a7e12c23b5c5df28bd0e5e1cb839b24b91a2e12a876b288d05e6345817907fe520caea805d00c21d4c00c878b288e1e8612a87988f3f425485a8267219d1e2eaea806100ba1d4ca41868b07fe05e42b980190ed61e620bcd5d52ac6017c1b5805b82f2585402d475d856a0aa45bb468babaa558c02f836b00ba01843a9857301ae37d40e7868b0dae1d723c3c08d06dd1d762b995d50032017403087532ac6017c1b58df501ae073c345876b0eb904ce30581328ed7569412a832f0a8611042e4475da9061d6e39e91430eaf407412f912a8d17520c00c85cb288e13242c982550d160b84b6b83248d1742848018265216d0daeb12857306d61a2c2e584750b2612da3a9d3a10fae0a923a6ca1115dd1426a7a809b0a1244fc13291e68e8b10ac5c5473186b2137e26f8c6108623172122c24506dd137e216842b19310fd62168aca8357137c0d541f383e61d9c115838c85fb0df417e81b2801b03840b48037001a1e7c084412f8ac6174c1cc84cf0c8e21dc29b8829108204ba04cc5c700561174051800907ea0262391d1d9233a085c93e470d81e600aa385c1590dd3055401546b58ae62214350c60f2f3d1a2ea3093490b8119c6575910117c119665e78a46825304a407b463ba74618be1fe8826893b10c424e46298c5210c42168885166918a65aa842b110a2cda311d44f0bbe10121f9c44307e5181e12581592a4e44b22e0c5730b95169e2b792248a2b078c28a8223044a3fea2c7d30d04723f341ea92d480d301a403281ac8b0f191c3c3455f8de20d7c390454d8c1e4e449c9921a8a8f165c1cf86370aae146c35281b2882b1daca0193a513d90e46308878506f6073c05f8391082a19021c8d49b2a9218443c2837b066a02541c88e8504ae51d436194468a2b452c94682271f69144e14c891a8a2315bc2a692288a1f1d442ce882b07791416950868c8017002c38544f380161e82245c00b0915136600589de89a3002c5174135801604d21c8c00b0721130600593988463002c118449980161ad2033c00b00cd125600588148913002c9f9443380164bfa20ac00b2839022e005808a87df002c9fa43e580164f621dbc00b20e10dd600586a086e3002c7eb430d801659e2180c00b1a050bb6005865881e7002c07942c9801654d2163c00b28910a2600594408443002c9ad421980161fa20fbc00b0a8d07d600593b48373002c14441b780164f3a072c00b01c906ce005875c835b002c0dc41a58392181a0cad3932ab501ae005806b0779060600581dd0e261c5c2fb94410a350596388872c82c3018411b94da82b7151429e85c8828b193416441338bea18fa085c6d727ad002e0058194805f15dc01740558abe3832006d38d1076169a005c00b03e201547288055001604cc0a2810b07524f5c6db800c821704cc005810b00aa144c28a92fb09221fac705853d27ae43ca085c1f10eb61d343a2870d02161a2ca1e4145801601543a281330d061d4c36c831b073e058400580550e8a04cc34187530db2165c190814503ba1d341d485c902b60bc4170966d036e19843de415b82661a0c0ad81b282c7165c2e441458266058c178805505e612441d483ab05ba0514005845f1ac200f40c093d7001a3cc47328165113a1f34777886519b6085477a418182c6056e190813305e2015417984910756056c00541638266)))) (q (q (ReplayFast.packedGroup 6 0x13c9c185c50976559a288c21f0206144413b883122d914467c1919307aa46a210fc1890ce6087c35182c0843f0b040c488030ade165c10f86370591087e40185970ade0b041ff810303120e0410f85110b8a1304b8748539f1e214c7ba83d522f5214e1e783d11f01200e16083ff03120ff49c984dda1623f3a1fbc5e707ee1bb426e85e728561bb4b6e83408587040c42f82c2859304e405f82c9000117662ec835706aa2b62164c6112936064416487fc8ce702fc33945d998360d6c55c421f827202b403a85d9043d1366308962f00861adc1c081390ffa13640aa812d01da0e7c1a0873f0c811fc659b82b50aaa302a376c08f0bce50acb0783f68583040c16096a103120e0409c80d50dda1fc430886d328d51fc608196a10dda15bc0c480bf0582177c09c88028ddb062405f80d502065a843f886ed20320f3c1e49013202a018c42983308ddb040c3f8827522ca062405f80d52d420f3c8af83f927260f248b0859b80c642c419843e5ad3a0d541ab8a8c84df0f94176830283174e4c9ed4103831209bc1398103031602fc2cd82a500ea1b5c96e45b58e9604e402180cf00f618ac34783408b37062c139826f020609c483681890b364b042da92d51f9a0fec1e5939321624b222cdc59b046e4b5401683c3259116d611b801d005a1ad22cdcfcd07a24b520c5c27304de040c0c4828725c208942b0859b2b06471c2c680bf054a01d435786ed0f9e21fc0c585b48ddb3ae46f58fcd22024b222cdc26f020609cc970825b240a09c48368189052e0a642cd92c125aa0f2496490b107f64e422cdc3cf25a915361fd86ec82070624081859b0a9a2154a3586370ade1ff430885df070204e42cb85470a3606441644863a58e0f4c7e248558312166ca35859b03121844320873f0206153413783ff176a023c3fe83810272010c030802b02aa0d0407680cf09b115360c4859b28d606242cd81030a9a09bc13890630c220e0409c86d31eae0f441e5905d20be214e1fc86ec8da715bc2ef82370a8e573c12b454d8b3609bc138906b0206177c83183cf0792417482f83f90a9a42c22cdc1030bbe062409c80bf0ce61b4c2b7859b0c0119ce09c86728da709bc369885307fe08cc5da485387fe2ed4419c06109351b4e0c480bf0206177c09c86d30ade200e300859b011a0a922cdc3810532165c2cd46d3831202fc09c867304de09c483588030da520a61e9905c900708cc06a46d38206062414c8225017e09c41378df520c6035401686288ce723a415285ff00ea159433997588b37171416bc69b03ed092638b83e4820709bc12d824907fe47d40c4949902060f3cb4783d107863e4cab191f6843f5d842cd867d2eb10626431821f0da60b5cb50880304ba09dc8988db90e225d6c6b3808f2312150c29d85e50432172c11f8f83104e20a48be804f01564e2c09991a72aae1ddc1e5918723420ee49c2849f2ce2429c8cc8189235920a62a1853b0b9608fc81348038da60b5cb5088630c3e087c6c4916f04c24484388975b1ace458c2e885430a76179410c85cb047e3dcc41392e322be013c9c1916b22ca117c1e5916122d20ee4b388475092645c48b385630e02133c2f8800711010b5e10f86d305ae569c1ff810310aa200c12e88331051155e09c8556906708fc01683c32249200e36982d707fe569c42a810310060f447b948038da60b5cad383ff10aa087c081823f005a20ca16bc863043e1b4c16095a505ae200c008801910a5218e10f86d310ce15bc431886905820ffc42a887110ea040c12e882890eb1b4c10f886710c621c47b9856f10d20b041ff92e310a921c62b7823f0b92502492a4869a8121eea433c21f0da65a84434825d04ee44c46dc886690d31b4cb50821f1b1245bc130912110cf5d6c6b385430a76179410c85c490c7087ca32823f0da615bc434825d10c6569c1ff8f6f10aa0f1c8928867225521a610f856f28ca08fc3698f7310c6569c1ff8855078e45848b488678b2a33b2431c21f10b2519241cc3e50a35087e369821f10c609dc8d488391f060f548c948638da645b441888398da6087cb50883904ba09dc8988d670a865d6c38891a91056464c3f383c9230d20e6369821f2d4245bc13091211ace150cbad871122da20ac8b287e71071217e12e82772261087e10f95a702061b4c1ff885510be09741e7912e90bf087cad381030da60ffc42a83cf22d920fe41c916c843f1b4c3f880d50da60b04388885f04ea405c2ef82532b4a024c00880d72032072441f83cf2026087c2bc93832c6217f423a8483203e55bc812901b1ffa06260b58705031120fe36982752032189c16095a50126035c0e48711202e00441e79013043e15e49c187bb08ea120c80f946f20363ff40b5883e90bf1b4c160871122c64044ad2801122ca0f3c8af821f0af24e0c23a848308be45ac8b3800d213120fe2678ae285830b0412e827520151d763ae883e90ab457c12e9122906345941ea8f728fe345b413a90208da709bc12d827304e21fc436992051d1641b4bad8d670a8614ec2f282190b96171410a823f04de09cc7e6825b240a1c44413827120da359c2a192cd25aa0f441e592c125924b7402783b9270a127cb3892df21c64b6c42a92e48da71fc42b78831039e5524a04839324aa1b4c2e248318fe2096c137885f2b4e0ffc8fa8831047e) (q (ReplayFast.packedGroup 6 0x18414b820110c6011c0f6836f0666575414a48df84e2467214ac6410efa1cfc3a08201005a4d7c1008287003e0e0402382f3064a08243de8661052a1472207c8dd00c20a6414b820110c60e040239255288a37d406b81c906de0cdc18d8789081e06ca46ec0d510c7080404788dd0c22218c0c4c1890935218e46e86110c821df43a080470ffa0ccc1008863274206bc5ea48638c220ff41ff886291bb011c3fe8333089a062c100838124aa1eec05f80ad11d25b1c00580cf09b904fe09f912291b3405412f912491af3d4c12d86732e163d4246ac2cf0689176e2ed88d38dea146a0c4c00f0311234639a86a70a35233e250848e90d309e48a88a372315160e265936c8403160c43480bf040251ac1028ed2852b0a541804869916e21a2466c4a10dfa06ca434c5830c7a03542c182410c221372130c1fd04c221a237cc6f90a3523060799436917b330c20048b9866a05ec1b7448b89160ef22c1c583116f0bbc02348b186c61ff406a487d868a0d8c91446a9a3f60ae48ea46a58d521a9428d4677af5219da43cd10504e64282269c4d32de1160e190887d27c60c842c14757a93242c419645838b060904023807501aa080c143801f2c5e013c01581910dca4fe41fd939305e20b7485880f7158623b22c1c32104821d5c02382051052080c43c80d5089a160a455cf7704e621a22c1c0bf07023f3c41893f92ace50ac1b182f30f12160c39a944e91371afc36481b2913331e456b8c73109631b2440ca71127e325a43fc50910fe096c1389039079e40c243fc28d0ce5147681582710a391d5e190875710fb08cc4f2475786421d5a414d499216220a243cc2990c364b9c414cf7704b607f23abc0750482137406a42a190ba0a8239ec5df0a351a8e422874b0ea201ec03e80bf050e007c1c096b9019e149434780f30cc119ce897825f204116d639e87568b3f17dc16144a9868a5a4213cd08104e2465212ec4a9099107be143801f0702095c29f812883170cd404a8e8482530cd40d641038e2a1c640d9404d8d8a1b540d940478206062c43f804d008e15d49f893eb00221a2c9b44047809a21fc081818b261a04a402381ef0a76573c12a825c8253013443f810303164c3413c8673025220a213cc04d10fe040c0c5930d10fa16d4094cd670a764faa026c87f0206062c986804d0aea520c9f893eb001e04a4ac194330d4621e413c859e8d47040c0c5804d0aea4fac43f812927e2003cac1943329064c3413b827520ea5c7c7ae41298aea1a8a026c103031604a4440804d10fe4c344148103031604a44409583009a4c349f58539015a0a9428f80168253040c0c59419009a040c0c5930d17690136081818b009a04a4440c04703de02b44224129809a560c13b887f0206062c98685b510d24fac29c80ad0a3e0a92026c1030316506413b887f0206062c98681390b6a21a402693eb04ba01b49bd853b011e39e42a9802b05ea0554094839d0dd521fe0c5810310cf15ecbc446a3a8ae0c6ca3345b584ee09d4433425d84ba1a8c43f85b484bb097413b9227242221fe1e795e690fb097413b90fa8317040c11d818a84f30f1c964827920bd21e6960827920b921d6046976090e3068c0da80d890071344300808d05851cee3888404834f069c31582308b1f2b041a78be687ef0aac54d418b820608e406a887510e2062c0818139100608bc06780cd0e76579c2c781d70d4616341e785b52c820fec1fb80a308be09842928ded23f248048ff80f32c6247f409792069007064443c46738ce616d45cd83d3100521e643a88710316040c5da83f704c20b7c2a686732e56579a43bd70d099121d6081823907fe2ed4438c103047221c239dc07b0272023c6b382510bca18ac39d487190e209dc12e818b0206064416f854d1f3e489c1ea95e6821351c408448718316569c1ff825d020608e45184869a75a5a9c7ec83c51fc507f67ca886903fa3e5a434c3c5078e3e7242ac8311f9e20ac28f44dd87fe0ff441584dc831721540c588449053167c5cd8279105241aa433cf5d2d2a423242fcac322e520fe41f8fcb10be3f1a41fc83f258e0f2c969483f90be20fa431c2971061217e1e483d51f8921561168102802f005c43192b8907f0f349624831a7221372401c26124051fc658e8aff15122d541838b5c82fb38040be473b83d657dc12846a3a406098497046739f9a09847c945b5a3ea0984960459f9f9a09e47ab458fa36209848e3454d811e0dcc12845118af61eea207c59f14c10fde2c792e085870b5c30042c18cfe087e3ba871e83170c8403a418980361ada081c1890a9a560c0c585110582087c161808f020602fca358a35054a02b430c91010b6a172441f8103043e15340c480bf054a02b4a35861905820b0c0478a35031616d42e491bf2b061d2c1fb91010a2209dc3f89187081e46222a6c2c10316010c39d821f03120b0428881030a9a09dc8b683cf07921a8a2a6d1a9079e0f248be854d230d144610f810322ca09dc8c9418b8312062c1608139017e064451a82a50e9602b4ba285648317144410f863d0582040c0c4867304ee3dcc8b283d10796457c0c591608ce718f47c1919307a20f2c8be918703170fec0c54511843e062416081030a2219cc13b8f7322ca0f441e586a3a2be15348b046738b2e3e0c8c983d1079645f4a0091872342) (ReplayFast.packedGroup 6 0xab62688600851b007c156828c860f10ac15e82ab17150026190800885733f8415c82ad16fd07ae5038a3b145629c41838a76801300240f580ef808e0bbc07741a78bca19ca077c04d071e1c44203400980d2011c17780ef00f607aca84804d008e0da41b1963909a60a34034804d008e0d8cb1c836906da010c04d81a70dde002427297290f3103be034823901dd115e051853e8813371c24740ef863a03ba1f0c62b0a7e06b2077c04706320b7407783e101565a421f0c06903d6134c146809b008e0d840c481a70c560f161a283658e7e529a146c01f0556269a0d3c04d0621062637d970081df013487c8069019a033c021809b03d601d40388047068e077c388844d2c86069c6b3808f105606b42a1854b04a2149408e853f01de0d84356883d03661d7ca81828d055a0d948df8b8516fa06f40c4428d978e30845608c0b076206f434c41eb809a011c14687150e361c64034807b007607ac03a836305e2548431283c507f2231c284882b09160f2413843c58d2618942ae8075042a04fc1e283e10b6909c646c825b04e240ca100c047068e080463c8bd30f26305a1f0d5090992132c37e845f091e06cc672849f1b210a3618e803900d201ec01d807d008e0bcc17882dd0e5600e40f58069008e0dbc31583e10af20a321f0c7bb10f90a36026925500ea01a41f0828d0a3a1f9c41587110b690f860268df5143e02ec28f95a510fd0a36023836f009a132426586c72e1a0c44138828d2e7a0f848c24311808e0d1c204845705560c420f5c31d008e07ac0348719294e1c5438d807b0076013487c83ff013601d41a3831905e20ff4043882b091606cc37e921d057a2a7c15582b90f262d9a37ec4c9119e132a0f5c3ff009a569c03480cd019e026c03e807b008e0d1c01c83fd0156028c1b7802b05e61aa417882dd06fa18ac39680f30e7e03dc24794a70a7e1314204830b11310566172834502b205540f546a9814602ac015836f02aa2352279c78506f60d7417884cb0992123c22184f3119904fe09f825b04e240c2339c33704a51896339825b04e240e22fcc34506dd15b661982ab175d01a606a80ab00d218f406a80690ada173e18f80752a3115b602695a700d2011c2fe8191065a144e1b3836e897b18f406a81912b4e17f4196969106cf0b741a2432d8e7e12f20fec70f0df901a606a8069062e0cb2034c04705de0cb418e804706ce0d741b481fd07fe073c1bd804d014609440c881d309a601a43f787f089a71d348df86250c4e096c913445797562a6c5d2884b176107f602382ef03f901a6034820a83fb0cb40e7837b03fa01344298bcf04b6150c6b38a3087ef13243cc432d81aa011c17783f7009a51941208319009a011cb2681fd07fe0cb4047836304a107f60268f771156096cad381fc87ef011c17783f6885359347e743f7809a519418c804d28ca09041fb81f10bd2026c023964d065a1c442268d672eb622e42a1825f076e10a405581d109ce0c8402383470812220418882ab278e2e2a204c047068e0ae41568365102a2dfc4258b7c87ef0ffc45f925507fa21521bac36507ee2b021b2c2b9055a2a4a188c047068e438440a425fac96068490d8543076d080615c82ad16f10136100825f009a530449887430e9601d418d822084c31ddc18887150441097e0268201008e5304498918f04c20bbc41483ff11ae09c412f867311b20f347b7432b863e01d2130c04d293208048588757261a0982188c611050e007c1c085f30eee17e438a86a503650a5639f834480170824143801f07020ccc1258335025a002a026c5550099019e16e8314809b013414a863c809b013410080bf052a011c0338365015650ac96b84092baa018419540678402013405f8295050e007c188942b011a0a9422b959d00ce03546a0840480cf011c046942b2a12090c04d844d0152019c1ba800923750dd6023834706ea0ae415b8b1314fe2c9c2e7856c86eb011c1a38375056a30a45608c35109630ba1bac047068e0dd222bc201009a0c44a158295080e011c22683250eea19fc38e437590c615b2188c04d06c6011a033c77506e9013610080bf052a011c026942b06de02ac96b95cf221a59fc28991170d6d013605f80670e860a940238335070201340dcc31b06221e240e881ac831309cc2c0404d8702019c3a18047066e08040dc804d05de0a549b680670e86092c10080bf054a4dec02381b907020cdc026818911d906e605f8743054a1e246fa80a91dea4fe2033c04706c2011c19b824d050e007c1c0884100ce1a940d9831b00e9019e023824d066e2104143801f0702237434d81b300ce19d436c82ef008e0ccc19b824d050e007c34d85650cc2080414a84d30152115c9fc81b900fd134eaf280d5171259a41e784d288af186c14c824b040202fc143801f0702011c0548457019e06e4386445781361ae402383470fde15b422b88e108ea0fec0b9872d0d525a7c5978b2b14fe295c59348e19f9e127c3ff48dd84020c92420c0bf070202b40d982a506262102431cb4f1512212c5ad4841840202fc05682a504424dec19280ad07020134476456d93922ca2108c28904210a5645b8294881f15b442042958aaa177c1008287003e0e04023829506c61c642fe87150bfe3a1443a801910ba06cc14486a504210a5614a80bf11d10a56207829911ba))) (q (ReplayFast.packedGroup 6 0x1a40048273008d09e690c825b231909ce2b785c524aa1c6438a8871086504066b3874c80d3002411f8068811702ec2bf406981aa002411f80690012040404586d727f21322045c10100121b5c003810100d20a34004808b008d084e16e82f101ed022e37280ab0152132410981d12a1203641b780bd0115093669c84fb09da2b8a109c0a30156115426482552a12529c0c8829506dd0406190810084030ae42188306820322dc0518007020200240038075108a08142e281b78ae609e2080c00908aa1e82034c009047e56dc0348009047e06dc08086d7001104060db8007051a02a4051853f0012011c45b821303a2542425c93f901b206441b790f906ea02f406085c7059e50cc22a8d67068a1d2425b831901d608040808676842706dc2658075000e0a3405480a30a7e026c00480470322084c18888452982080c102802b0b8a2b0c29d8e790666044407b421389965ca4363939b06dd06de19080a901460024003828d0a7e05ec2e285730aea09e20bdc59528c105661be81b3036e234a09fc5db03ea0f8c3558213049a526a003d61500d202ac04d80090b8601d42df85b9008e1ae415b84c9000e17ac31b85fd07fa5a44396837d082a1ef42ed8734800f00242e182b7099201a405180ab0152026c03a8047068e18fc0c687470eee5a4400380cf019a0f840ef81e1003e0d141558141134226cc2538906800f01a415b88b7027e011c05580090b8601d431f87772d220c9c265845f0992124c10a83fb08ea120424182dd000e05640bd856b04e61f0c0f487bf00663daa139c0db107609cc3238271087a03848694273a2065aa4957417ba21e4d5c9a5932b02f64ada0acd15b235a09c48cc400784e60bb40ac864704e2425c8a7800722ad05668a9919702b2427a176d15d2152466c06f864d117658ca09fc1910012170c15b84c90996011c03480ab00ea18fc3bb96910d8e063445b813f1bbe10046618366827f0c9c22f8493042a011c24f82dd05e60bc409f96c305fe3f64019929f26264c04b2a8d3f146d04fe139813f05da3d7c7c285871ef50bb61e8803522a246548c588a723ae28da09fd09b22fe45dc8a69221027d0ade03480090b8601d402382b7047e0bb220ac047068e007c15589a11366267448387650b010bb605585fd2d220df431b863b07fe16e40c888f925364f6c3de82ed03d50f5e088802a856f011c03480ab0012170c03a863f0eee5a4445b8327008e085416e82f305e221e415b935323424acc3df83a181be34da15bc27322aa468c0ac919c84f35c3c13986ea84e328dc421963283d702acad3805b0bfa5a4437a834483174e54464417b81be11fc32688ba82b3037c32488c9272a228a003c8c9099e001c44a413f8c924ebc51b406980d20352094cac301ed03be3888827003a1012034c23f00110136138813f07861422004c009009a04a431e946503a601a40778009005a033402681290c7a5194067831f00ea109c45b804706ba58e42698a1106d20dec24d82c702f601c418b8629153e07ac15485b3175610545b34129801201a430e80ef07fe0134ad380cd005a04a4a3281d323820ff4211815900ea18a415b82a90e8a2eaa0acc009009a28cc094c069001200b46ef96150b9e0024034861d01de0ffc02695a7005a1d744ac842b2381048e094823081df048c0774143ab4a062cb1f80bb0359048e00480690c3a00b402695cf2b4a147202ac4d10ce90026023806900120154091863d064201d432087470eee056430483ff009a569c0a14159819a033c03e83fd0156028c41396911cce4a6c1f04143ad0618cc12d920c8247002419080751142002431e860900aa19cc3a08009008e0564b48833b0f0a1d7cb09832100d2013420f85b50e22177ca2f8827143a097402685b50e2201a40388047068e1cb40a182ab04f2280ca81812314f62a3a13cc8df21090976b4d918c82b301340e480d70176569402a8069047216d202ac32100ea01a403e807b0012013402380550c7a569c1ff832d0c8254643af87830eee132c264845f01565a441fe882702b21cb428086a90632007c94d82ab0286470202ac32100ea002445080090c7a1824190807500d20024038804d008e0d1c34c8711034e56940c5963f0bbe548441380bb28be0c9c6fa84cb0992117c12e86410ebe1d043c2833b0d72287431286c7075e127c28082f305e201545018403074a09e40a182ab0712540c406812310de2da45478b6507422daa13cc3d71046208440787b110da0e2409e96d309ad015602683210012209c023834700aa050c155969f04f1015602683210012209c10a8047068e0154155881104f328a405ccbad0f262d9202ac6b900d201c40268055148a30c42b680b916fd0156290951304f228541eb855d19ca21a484e918b0fda206c02a425d9bea072434981ad04ba06ca34cc32100ea002402386992d22190439f968d06cd1a6619080090ce61a4e0e494c30e821cfc3c1833b0996132406b962d01764c740d2929b0c4919ce004832100ea1902304c23900d1050e026814306ee15b48ed8abe86ef10ac60784fb156d050e35c806900e201340a18673148a30c42b680b9978a302455f8c270c1202e40a386e106ed19cea43842b10d628f45de87ad13d9161e9db94950b0d189626586df08050e561ca85c68a3b189413883c90a11) (q (ReplayFast.packedGroup 6 0x2614e81ef0172064415583ff0c6e18d405585fd0c760c74003851300120b0e94d8a4685570a7437281910b7e07bc05c818d015202ac15596910a260d140e7888f03c20e5406c42ab8eee54249d1863f07ee0aac3a8977b2efa154494d95f4856f001c58442ab89961e6214ec1ef017208fc31e832d07fe02ac2fe83fd104e0c74b4880070a2618ac94d8aea83df03541779615063a02e4154823f065a07bc122d68d0bfa144c0e481a5053a0912154c4cb0eb509c60038de72b6233f20f7c0d50172375ca41863c827f16142c6858b077a46d205cc2710172569ca3581ef0c22137413880b92b4e51ac0f783ff040608143fe963f03be001c2df813f2ace291a0f7d5a7040a02fc04785df000e01f411b80cf07fe07bcb238aea84e3035405c85df046651ac90d807b047e0cec6fa8711104e5484193945f034e0bbcb1f8215000e0bc4179929104f21d043a181b71cce124c15b83ad08be0aac138828308ea450a138c4930ac20aa424f826104e200f40f487c30f9620ec3d2879b0832411c825847f207d09c686890bd04e2431a154d231209a4324154927c856f0ae415b403f807e425215cc45f0602372215bceb102660ad467283cf228d0ad6249925124b248b424f82ad84e2493a155d147250a48d4866928d243e037c2b582e88553037c69142798c82122c3a881b78c4a06ea05cc0b928d608d431e40b9817206dcbad888e836f216431e4177a07e09fc91b40b98c7a1c4441381a70486077c1a3861f042a001c2d282ef046a08fc42c809b2eb6023c6b39639004a17441938335066605dc26484cb09261f6c22f82f105e60d841b186b90dca18fc094875f01520fcc0158955075e127c20083a5037206dc1308283050a09e42cc80b923c50a162b38ec2850744d48a08271229509e60038377071220244068807103e21bc3ec828304f20a12146cfa11f6a09c47d5427988560f640198ba10f8e220c2f8940709da2b22130d233251209c493b41b7940606da0dcd275245e09c493540b9871220149f394d1017106de0db8a73148a29a40a78a04836f335c2158a3c82ef2164b1c8333064e0bbc10a800705e20bcc86492312502450c94183a11bc104ce89f8ce5249902b6067820080531ddc0144075861a518a026c7110805011e0d78643054900b623a9640801711cc24b40098b7e16e43a4869d02b20dba003c009008e001c016800b0ade013403a9465070202b203ac56f06f61e0436184d100ea1802056c9d10c021c6403ac715061a1722026c56f0c264d1c38c8a2306f604ca005c04d000e01d40048177005a02b41c0800b29060e3c02395cf28aa13049b641778016002403a9483071e01340168007008e51940d3837b03710136016800704f100b600580070012011c0268381017e52f4a358611005a15bc4e8948501aa035c2a3826103920dba016c04d27560024026946b0b2e585400580070722172c2ba85730b0601d4192802d2b9e377c9b684c90fa6110c285407580160352026c00b001201d406a8007005a377c00e856f2f12573c345804c80eb01d43be80090b7a002c00380d50c7e5e24ae7832f071d01d603a800b00120354447816102ed04ce14686128017011c0048007026606dc00582a9015a0e04a60844d04310aa603a847b298258bc6a341b7826615540058133000e00240db80ad298106de02380070266002c0db8009070211340dcc0ad043106de05f838100ea288c19294c10626113445c81b90365002e09994bd0702001c0048047293651ac308844d011e0864005856f13a207d474285470d4a4f8c192400b82660e040048611008e526c226821928d6190c0479615297a001c12d80a9015657149e483250eee0b74178959d06de22e4015800b019e0024a2b8129036d0a562b782ac851b0ed4a134133800e04cca32831f04f317340044133851a04cc0238009000e0ffc36186350c6e15bc12d809b063e0bc42298087015607da099c0ab051a0a5484484af001218dcad3800704b602a405183ff0266074c0048317271e011c17882f30c6a18dca3185490e5e03f427985930dce124413c88f9221a50dc18582ab05521c8c54b8b9309f62e62155cb3108562cfa14ac009051a001c0238453064a0b742b7863928c6515cb05428d851a0cac447428d831a0a340038009008e0a5403a81770c7e0b742cb94df28fa1ddc0c881c90bf10a561468009000e096c36b879882ef001cb8a804700ea009431f82dd12b21d7c3a081c502ed0a360038009008e1134b218d672eb60864a234177800e5c54b7c8325001216940238bc1062a05dcb7f86e4815b02b4bcf4177851a0ad40bb41f78b6e0bf40fb836e851b2bec1558b2484bb359c29d868a84b715d49f54201819a03942924069868a1bd437c4007863a002400380690ade0a5411b820110ea2112100c009000e01a412d8295056e16ec10086d10d8215bc14688c7100508060049483056e15bc14688c709fe16d412e85df040210e416142b78012011c4638272852b096c06a42738ade4dcc92a87190e2a10ca12dc00900d215bc003828d008e096c1c080bf13a2180438c871b0e2a0c340008273046e1a8a139c069008e00242b7800704b62744300871907021c54186828d04e61a6c401425b801208fc00482730dae22dc03483ff2b4e5c3c12d8f9b241a0f4490c4273800e) (ReplayFast.packedGroup 6 0x56207ec075003218d431b856f001203f418880ab0bea050c05081598d360bf20a1c31f06dd03f603a831f003217d4463833b2d1a01d42db86350c6e15bc00495cf01421a6c3de815903ee3a140e488cb06e254742bf806b0912130c3ad40758032050c03a83110552006431b94a70bea002431a80fd05ca001c17984f32045050e03a80ab062201d400c814305530ffc00c86350c6e002400380fd148d050e1b780190c6e002402180cf06fa01fca3182c706720c3203ac07500320cec1959485039e050c188800901aa0b9439482f105e60cd4a0b81d305520ac4201433580320024a31432b86220cec06a80090656526c0b080750e920cbe033832480eb00640048637118e01d2132c007208644e413291e086570cec195801903921bdc0a1432b803215bc2ef81df00120354463863506de151ca3582b8862317f400cc0190c790c2e09c867d0e3d0c1e2758ae686030dbc1658344856f021411842b5800e46bc889412d825a0c9212ecef5056908de385836e837314e42a2868c81df4cf4077932307aa3f8a077c3c907963fe200cc009000e03bc12d81b90b7a4eac00c825d046e182c307975b25ce1ffc880929b22921d340078279223610449c183d1056d09766ef801903724eac00480ef04b6001c11b975b22761d341e583c31ee20074146401981de001c12e8307060200641fd823721fe3ecc1e89256846f11040dc401983724eac1838827003250cc007929b0b6e0ee4ab1830104ba16f400480ef04b6001c220860b22363ecc20883d127060a3200cd43300321df41978236860f09741808307000e49941e58fb2860f377c003801d24ca0f0c92b430184ba001c939425d83724eac077800906020c1c3be93a304b90c1e0dc93ab061603bc048830686170c040dc93ab01de0024413830b04bb50cc00c800f253616dc1dc956304ce16f43be80070c7e09747c8860b223610449c183d123c10c2e0dc943300324eac07783078012096c12e874c8603099c18081b90efa0024077825b000e18fc9d5975b0fd23e441e5874c8603377c0dc877d001203bc12d8007003a18fc9d5975b0fd21d341e1828c85db0dbc16e8188856b573c096806683730024077825b03720ad4003874d04f20f2c1e887e9292e0a3215ac1b9001203bc12d874d05ca0ad414642e585ca007215ac007078612b43f4428d800e35e20dcc009288e03bc12d80071ace39e4b0a946b064e515c2b885731066291cab38493174e132c1ce845f05da0b7415a81b907a20a32176c00704c60bb41e89239227209f492b42ed800e3dc47d9827d1f45098e003913f247a09f493942538bca094a11bc1df0b6e08dc1dc869f05f9076e13181db15520d4456242e5a92e1ad216ac5e5036503be00480d52906375c07785bd2756573c34540ef81de0354a418dd700120ae4a3582090b82102a077c0d52906375c1cf946b01dd0ae606a94472dc10aae0038cfd1c8a09fc6c0429d80fe573c163833504a109ee3ef800713fe50a213cc0071af909be89b9245044e3e8a0fcc1310d5602120edc34906ae2ad2004c1f903b60ffc137800904e3001c11d8be083b7076c004426f847200220fcc1f90011098e1aa835b069e2faa11bc25304a2150c3fb41ef800e414413491ec83b708ec31e403787a248f2004c321001218f401b81ef0267001c1ff8be0804b49147d183cd2475002601281ef046a51acad38009006e0ffc11b81db0b7206442ab88710c6e552409c80070cb2291c0e481d1174e24b426484a5085607d434e863b15ea0d5c1aa8ad0804b08d4a3585bf03de00dc0048215000e26c43888827032215341318025009e4e0c00382e105c604cc8a48f71228a42548a580310ac6450ca928475228104ce22f800704fa3ecc947928700661c140cc928108ea49e2012c23528d6002400389b10e22085401b81ef0b7e590cbad8025104e098c0c8854d1ace179400382e105c63ac415c813304de3dc41e8913884df001c13e8ce524ad098e91e9137248e3e8c01983cb247650cc00783d124724e0c921924108be59c423a92490e0e066491f4237800e48f47d183d124710806940827d228507be06a8037864200da05cd24500b70f2491d4037801200dc02d8233000e18f4a3595a718020ffc05c81db079e47841319138817302e491e415189b20b5205cc3cf2471016e05c8037046e51acad3800902a2016c0f5c0071bce098c6c0405b8c6a18dc06781390146016c100826e83b7001c89f826323cd05461ff8007247a48e40a89563036f0f0c91d41518c5e377a05cc23728d600dc00480070ff626c204fc00706d500de004808100f6085411f8233006d020600380b9010209ec134911e8103001c0a84037a8d60cb419d968d118e00a400385df0e225694a90921b104e02041a08df505c60b840ed87410e864a440db8e6703d60eb40b6845f006e027c24f81ef08ba42520f7c00704f641447ff904b0ac25ada04fc007209a09ec8a14037a26e410492490bf006e1efcb1e809e83d70cb40038eb1057204cc0f581ef208609ec89c41ef879e0bfc8a341eba26e339491c41db865a001c13c418dac7e09c205cc0072b5d00a600387dd226e410413f924680130c840f780b929360a7415581ef0012076c14e80b929360b940c880ab03d6063401484a880130a740f780b929360024155c0ab0979))))) (q (q (q (ReplayFast.packedGroup 6 0x5c601c840a810b018c575407f893e2baa02acacd07ea2ba201cc03900aa00242b79225003a0284ae7979f0b92231c44292550f72142a02ac007007237ec01c831b2d1a231c88695cf0142187400480550eea023404288452b4a1f8424c807f0af24424191859e80ff19fc463807f0d8a083c0b9407f976e14cc575405580720c7cb4688c701421874004925500aa01fc2bc83ad24521eec0d2851301010156364805480ff00e418d800924aa5114ae7807f2b4a2114ac1867080ff002492a88c7014200e403f86c50daa200c29e84d106360c7cb46910d0c3a05c43a583910392144c1a182db02e72bac6b6830282e300e418d944512620c7c004807115d60ebc0318d6d0fce59241df88cb10560fb458784bb0d7227740b987e50b620b4c5c98c7703e62f4203fc0390012495419d910d01420ca40b880630a661f9c1df807f10560fb425980450bba06c422d812d8a7a1802042c77504421bc4296840328560a8a01cc0090b9a001c01c95c9001249540e7837b2d1a0cec16393f70fce0a2403f405d8aca0a9201cc039010a37d402e803a810b00e416f8325081200ec26486ab2dad018616583410e92021201cc0610072573c096808d108a5694040412da21a573c01c8325001207f40c04067a21a573c1929109009204b42e38df500cd07f609c85df0f765b847428577059610420c0c03901010186192830f00c200e41bf81fd286a3c0c54c818083fb0c94030803900124954a6f89d10c0215dca1a8f0280730b7419281fd0fb6102401c9509099100e619287db001200e426382a9034a1d0419d808506dd07f617882f3064a0dfc2048313041e14b4192831306fe002492a94df13a202fc3008df50a7a1e2420a81fd017e37d429683252932573c8e9850a882b01841df970d09950a8eb1180612c4202fc151440980121734204441186060114705812d08211026173840888231adc3a88314866f3ac419b4247a372168412344098c3a102400390ec88131874192830500120bcc16e82f101fa0c4c208808d081103f651186bd22864a0c91880fd219110463c4837f060a134430085590af2001c19bd143250648c486492511b9200f46cb91c2841f023408141fd841e06cc19b81fc88130dfc1b181030626288c42e89ac849b145c12643f7806632d21f9c4bf0ea50fc600387cc87c7001c3f441818bfe06021f0c0bb0a0d0006a5e8000852f001c5bd425f852e097a1efc00910e90a4e3b8829287b3001c4d843b5800e3b021d0d4bd0a9d0d2e37a834a873f0704a03401d8d6a0072061c0c30c0d0e563bd855e803307c400c439180125aaa1c7c7712ded0a4e2d882928403001c1009240870f0b641a04377a272495c13f904286eb001c84a90cf04fe3ffa1b5c54b0c45057e24d910d02be0b1a1b3d5411fe10d8601585c70a0d0d463b083f081e303c40d6434b85a20cfa1a2c40906050ce629f84b2866b01f4292853f01e612da188c0f30269088e11191a4859350ccab194f2857323440d9428980922baa11bd137069646ca0fbc437126d07b611482251ef906de0868113005505860c180ab1c0105463b6838680cf132435587b280b71acc11b4037808a443408d40198bd20a22004c0090fd600642fe81ed0032001c0a883ff148e00640f6806700b605440b095a7006e21c40c895490b2a2f3c2ab81c903b5058631b856f28d6165c164403780ce001c0a88fa303da00641ff80372471054600c805b0c6a18dc2b781ed00ce552409c800902a2526c0b081b70bea02ac0ed815928c6164c24d805f010a0c920dbc1ed00320ffc0338007247248f40db80190c5e07b202dc1ed00320ffc17e81ed00ce552409c8019000e010c196815107fe016c05580a303b62bac1a180630dd105460f680cf00ce0064ad3815128d507b606a83110032019c04085df031a04e400481ed0ade07da0f6c2b90032019c04085df2a920024003968d065a07b40ed83412dc251ac77a82cb00924dec575432b8682092c2a942b98032019c04085df031a04e400485fb00b607de31b86350da651ac42e81590571016e0338007247a491402d800700ce491491e8009079e442491c41ed8dee486c0f6400d88ca003203ad5fb1501015635f805480cf019c18f81f700ea019c3be947f0655034e3b29490811702ac0e493e50fc63804069837101150cae00c85fd065a0caa122c0ab1c020f7a0fbc07500ce1df400c800703ee0ff41ff88270ce219020fbc07500ce1df4a3f80190bf600240fb83ad2b9e5694196824483ef019c03a877d000e07dc32042c385864a12197c4f909ee2a32195c0d5032202acad3851283fb07f41b742fd800e2f82172cb5f14362cbc5a2852f1695019e0338075000e58245f042c39f5e0f3493042b1a43a18cc97483c926090aa6a5384c882871a9c2d140fd807a2db2033c01900ce0ff441383ff00ea001c07e8067008601d444980090142097419240fd8ce25462033c06700920cec03a8893001244340508ef50b8e211c19740678286002405080751126097402280090676224c033832d003217d4948800715d616848dc90b10a36526cabe833305e6198407e839d0fa9050e03a8007028607de30786708287002403a9519064903f6824924d24ea4314917889f24dd01d600c80070ade18dc31a807501fa03541ff80ab0bfa17d431d81430586) (q (ReplayFast.packedGroup 6 0x15418e82bd06422a7c18c87b30782132412c84a108be124c19e826084bf06440e894a701b21cfc12f8512807704cc18180d508a6090486a8191017e0c7400483ef095600ec289857907fa0a6441843ef82660c0c06a8241040608149fc86e5032252f418e83210632028c054802b04260fbc1b191cd2afa001c1de86e5094d12b67d483cd879a496a253c85f18490fbe06a845327f243540c880090a261e2414c81b307de1ab4253844709424cc2255c363011a1ff4a6044538e961134a604441885e0dce1b98aab06922ada1b9c34f06aa2f7a099c0d502660354177831d05be0644255854d06e61954003845308821c940ed83d5248912ae11680bf108a28d43a5939e8953189c50644a389462302253c4ab0b3a195c356436b83220daa10bc2171f11126e90d89b9046107ce2be86c903e620e2208c411151512667dd924a892f04e41ec85c70a9a0b3cb1c4395872a3052036c1dd00da00aa1cacc03085e305a0c3c187072a5482220c4411f650d2e243834b2622158c987434b8ab6157498940e781ce0d2a1e3c3c721dd122e1ea8fd889130fcc3dd43678ad259d219ecbdb154613d45eb4223867a088a0f6cbc303da0d9a142c2852292156c8a3446184b22f642168bcc84b3096424e842b18a50d2e1a5851a88bb05a42814453a4e648f413591e684f7292c13d44419f2209ac7d141eb83d6386221cc46d08c249ea197cfc702ce3d62006d04924ce4314006926e85970cbc1658b588447088c7fa43f7a4ee119c94441598b7a056202ed4bd00b90aae2b583f68287185c0a1418d831a0aaa12fc1a904bd0a6e2f1829a886f0c6400e40e983c203a221ac1df0e7910ce00489bc883f00244b94415801227321a1c00912650cae438865882b31df40ac430b86560d0a169c7750615010e660804305a510465a884ef16ad1026003923d209209a48f343f5aeb25d82152c2a5054206a4a1c403ba4aa00ec00043f38bbe1e44a90429b8536486a15cc74105710efe9c884230c2e0efa0b8c17124dd0036006926a87af03143069390878749d4382926e877710d437943b7888e084a1d9d277219611ac94443af9f52496c1e69270874349d4937846324d508fe11f801c8727059c83e439188620932194c32100390bee065964c843b11b417f40c985f603241e783d11ff5032ea4c821c818f4bd406380cb0775087619490b10a725c4210bc21d042e3de21bbc7130e2e10ca1bac515235634ac7c2436b876e0902197c32f00e90cfe5af8b5709f62a2a19ec229044a3dfa19bd24f24b2118c92942d783be081414c82d686470c8c8dc4329a93242c41d09263053d0c8e18c964c8623505489f9271044e3ea2183d145250a089c7d742d585c60b52064cfdb07aa4c42062c0c501910bee97c933e81ff1d0407f41438766050a050c63101410b5619f833d0e7e29e203ac075167d0b4e57684f115c10ae63a487510eaa0ae2165c4fd150d0b1e1638c3306b62afa163c35706aa2bb215bcd6707b10ad676387c68247486c09142a987863d92153d64305aa39e2059c4fb01650a8e2b99456853b00242e6425d861a146a0d5c61b035506ee45981bb1fe20f3c7e941bb87aa0f4498241ab81960a9a0afc007174d04be2b98162825b0d7426d411981ca5bb2050c1c316e5021608c83d680cf15cc912405f817e486a021c2c509ee0c1a01dc54b025900e60768302803b001c01d80390936018c7158e2507920f0c720801d088900ee033930d000e00e405080cf05f60c7c0508039019e126c163806703761b1436a963100c6007490b81d507fe017c066800900863bd41fd842302be130c22f8475007649ac938927524e6499c93791cf025d00ee0048039019a126c031806701560fec2118055003a0af404283550075021601c849b00c600741ff80cf058e010c77a96c1053a02120afc4bb096e0eb40d5853d0d0a057c51a41bb8072126c031801d0375021614b83e307921d32033c0a100ce1b5c01c849b000e02120afc4bb2e11019e01c849b000e019a050c0a10546074c1548039019e126c02f80632b9e132c23a87b30e821d241c9947306ba0fec270815e81434434ae7803900860aa415180cf09363bd402f80ab056a14a43a186b70e824c341ff80a1064a097415b83d8856b132401c849b00c6033c0218ef52b9e0c948e987db0596057a154c0090072126c00385cd00c606ea151c0390936018c00480070b9a2baa144c2b5237903c6310928681db03b407842218d62163a0d5c1ab0621083e2cb884483fb289c52a842b14e107ce2f285e3113505de399951a82e71dd439040b98a8614ec1b5406780c6408a01cc007007100ee05c923c807300e401d9109003a4c340334171a18a11c493a4067abca112490b83c9208a09fc932403b80ce1abc01c803b29061b5c366802905ba0bc46e48eb106ea0fcc1bb93b71032221cb138177226900ee0b88085007505c601c84492bca0f3c1bb40fd8e921cfc36c406780ce00e40b8930d0051019e00380a1221a05cc02485c701fa211c050806682e705cc177803903631cec6eb40fd83620124050910d0b8e3bd400485cd05e20b7417982ef0012211c192830501f906c6ae7817305e20b7417982ef0072375c0d88305066d06c6192835d04a106063888dd682e715541928173009205c20b9d10d2b9e52f435b875104b9) (ReplayFast.packedGroup 6 0x7418e801d046601ec1bb80390012012402d839125ce21141de854303fa069402a81bd153e08e415e899500d200ac12a844702da0fec0ab81a7068e0e243c9880d10de11820d3c3ff07b105b6b468213010101a600483770072007411c81a500f6012402d8391077a4b9c11988450146231c034805502da4954014416d814602941fc83e107e60b840b6406980d2040c0c0c181080d01a692a87890366069c13d405b88ae0cea01cc009075201241bb81fd0d561a7c3538a9f07460af400e807b047200e41a382dd0402069415c83af2d22016c034824f005614fc1db42018f26080201cc01d04720ddc353807b00121f9c3aa80490272069402a83ef07ee033c06680a300560f1401c43f7803a01ec09c83ef02db001c0b643ef890611f4042883709610f1602484811c221e2a1d7c7490e8217dc5c743918f6612d21bbc00900e207f41bb83a307220ca454f4391857a070c1c843a3863a00721c8c99510b60f249d44377a95a10c49ff43738c2e20aa1b7d5830b4256ca1b5c21500390da600390d08567493410ec2ff227d07ae00381ea825b494c17f914481a71b8427680d2821f1ae45598373125a043c110411983b2599202cc09b0232111417c812d05ea01640038e4b043a38ea096c2f5042a00742424119823206d40d1822c8233046419082eb0906132a08cc7470565011612e812c806f120c02280370f1e59041e081d10052033408c87470a510d4e24180ab03920eb42a08045021a171c06b406f8026006c03742498aee09241bb42958ade495414a85c4853702fc1164099a19211bc93e409381260a6c04c8218868b031cad9433d88420a6c21142958da21b0414a43378ad219ba12cc6470c9501de0e88076845701e40e187710b6208ac12c432385621f9c0dd42fd86d20c92165c23300390b1e2b8966a8587001c8f241078c8e03843d188870d0e041c336876106a50aee02395a4856f15d411d85951b890ab611c801c854b08e40124283815608c2139d7190649098625181ac84bb0cdc21c83f684931ddc2b887130be618d4124825c84bf1c94a2a9350842f085c9ef41098c92037c084425985760e32126c1251fc908c600e80d4845b007406c4227844e1dbc20b422796aa1da45ab421f80de130a101c3a3027108064b78431083d04060808448837f15c4282419f80fa171c292808f1be901d6165807482b3110c0cf852b0e9217b2023c5df037e43d40088e85040215ec986861d05be0bf4308813902b218dc2e593d7115e011cb058324840306fc87a80111d0a0b7c2bd87bb14121874a268e00837f15ec10081bf0f750806116823b0bbe4e849f481a9065a4e7a0dfc22d0af60bdc16f83f5054905f63f3817b800e2baa0bcd2351f42089c89a4151a12a43341138f6082231f8c06880bf0461012e72f8b48804b0c8401280bd009605e2037c0bf108a104c02e404b81aa0ff42b780ab01460bc41ef882b009606fc0a880d52866132c998404b8272035402586e5001204442e3806f26e505e605e802501aa064411a82f505e20b840bc80d50012115415b4179817e21142278a3482470884496812706e503a6218892c817b035401280bd05ea0ffc1fe80ab048203a40df8319085209049fc820527260f041de933081d30bd41ff80a300960904088806d1f9d02f606a8191017a028c01282f105c20bd409c8241000e0f642a68203010a03a45f040f58442110449640e983220f642a6800707f64e4c26590b1184902f6012804b0146074406c80bd01d21b940c893f905e20bd424d83d88133179412a402586420094091809901ea03520a8c0090ade54240bc40f5846a00242b783f5108a569c0c883ff04760c6407a942f068a001ca848c5881eb15bc004817881330354012823b02460c0c0a88139046a05f40af800908aa1d640548573109e1e5437285c5108a12342ca817b1ace03d44aa809882fb002422a80a9014604e426584c90a7e05f415b80bf146a24c4ac186c7117905f62b984750b8a16543e24151847602a40e893e101b2064424b41338182560c0784123863a0c84012800904e6048c06a412d85060bfc91682ad24b1048e01286e5024602a4051823504760024274812d02be542426584c9091e111c24f86dc825b002422a95090ae6213c2e291cd108a16543d981299ace1e62091c0250246002427486e503220b7405480a3046a08ec096815f0252054436e412d81560dbc00485730b8a164c2ca812d0f661e62091c02527f20744372819101560dbc16e800908aa048c1e240fd8272397407e87af043d03c6047955a8077189c078402581aa009401d82dd2a121c941ff82590375009601d82dd004a02ac0be402581aa04cc01d82dd004a08041ff81ba804b00ec099825f01aa02a4051824105ba0c741e082610646064406a8009000e0ebc0128bc9058e0fec23a84310586138c126426184820784004820300560b3cabe90b1000e0ebc01282bd058e2924110425f81aa02a4099819100760b7418c800903a24fe41b580d924aa125a12ccfcf02a30c8443b83c0807700ec099824106461b9406a8321000e2f241ff8151239a54243d98c2482a3090419180d50606001c5e483af048a07c43728347063a0c641b7825f064e0c74190831900120fec4cc872d153e0af40fe961d02a22034437825924fa0e4419e42598012))) (q (ReplayFast.packedGroup 6 0x50c17782df02460424381816c824700c42b1929d252e1c0c26a92ad005a4ac2064c09502860ab405e82df01924edc40e87a710ae048c7de83d12551048e16f80bd019202549db881d0f4e215c02382ad02aa048c05e80c9012a4edc40e87a710ae205c4418819110e11cc0a1804705ee121c16f87030cde001c29a81e70c4248ba091c143074a0562064c2f702860e9415680c8812b050c15682f702be03240c382f505ee0b7c17780bd008e0ab40a1815f02b605ac04d834b08e64edc40c8887012a4a5c95a87030cde001c0914095a76e2064443881d0f4e204c06d847301be19248e196a9012a589c005833725c21d840de870128061ed439c418785ee0b7c17780bd008e0ab40af815b030e0f3c7e38feb1f723fa43818473276e19241b3418782be0f4c0ad416b82d60f3c1e9832e82d73d6c1e8839325a50256239809482bf057c0b5416d85de05ca0b5c143017a0bbc0b6816b02e7001c922416d800e4a120afd641008e02f4177816d02be4b540b5933882bf117c05e82ef05be0bdc0af80072479057e2ad816b26764a9c38186490cde057c44a416d85de0ab405e83d502c605ac0038fae82c7001c7d1415b82b602f40b582ad1faa02f40b58143261605ac1ea92f282bf036c1a796a882b7050c0acc2ad05de2ed20aac3d31f7d050e11d857527d61e5c023840a8257193c4569402812b15a406f864912a1011e02382390c39011e095930d008e025417780071f223e8c1ff82691ea904ae1388866812b0254038800717c2291c15b8ba682332f842d38a46812b0ffc08c8243012a0bbc1ea840882334c3404a8047000e0f548f3409582324c341ff812b008f08ec2bd82ef05be0aec0238095091254841968340825708ec17781ef2405048e94686492469046612182ef000e1e5c92283ff03dd02f615680bd05ea046409183d5000e3d82091c0072189046600390cc817b046405e823b003a1e5c00485a711f102f617a80bd220a046608c82b7047e08ec17a812302560f2c9868f6282574c348724123a61a439a08cc2b7047e0bd408c83d1078d04661548f6681ff03040e8822c817b0bd41778007217e02f498682f50502001c7ff90c104b643341e980fe817b0bdc17a8007064208ec11c8d3b0179043e23b84ca81ff00747b040fd803a03f411c909481fb03f411f90cc81fb58c41b4856b2cd2431c1d690cb08be03fc7ff82cb01f903fe1fd83ff218a430c86786210ba61c0421d868681fb42ac2c6856b0c8e09fc86783f9218639542eb800121690396b3485392c9102b602c80ac81af0e6c08c40d180b21252063c7832745025e1af828e80bb12e40ac400180120002026c2f305a901160558ddd110a4424205403987da20aa00cc4b905cd000600c800105cd006602687bb008a58fc00c8039003a0a9411983f5108a569c388882b040100e601c83632a41013600085790a72011411f85df00be007403d82b1064608cc099833100990116022805d018e02540c18096818f000400c87bb00ba031c07e963f004a177c02f95a51d0a1554139819d01b1025e3dd801900ba03fcb1f80250002031c07e83df0bbe017c06b80972b4a3a142aa8273064a0674b6784dd01a1025e00080190f76017406380fd2c7e00941ef85eb0146025c04a8187105609cc08740d7800201740039240818f58fc00c80250f760f7c063821902c605b2063d63f003200942e6405d808a22c43dd4045800215e40af4039803a08cc0e54001807200040e88143017e0e0400c81df0f7615e4a538df527f208b40cf877f0ffa02a40aa80f301ca06b4247805b098d00e6a848001800e0002017c4a5018d000602285ff0286011400c800103be0e0405f87fd011e0ffc017803927c606441fe80a92726035c02e884502b619c206bc1df0bbe035c3fe86f102860e0400c8299020605cc185832480730e0400c8024805f0074067862b0a4a02b40d6812b01e61072000c143008a0e0401785df03be17aca4280d504621ae410a8001049655f401c8123247a1c5438c878703660a8406b8cff045e15e422f82b28003050c02280190bfe08c40ef80d50a4a3a1403d807d06765a3405f83810bbe035c000859b10be0b5c02e82d90cba087a000c6f10702186c1b78103070e0002022c7bb0af201143fe8c5e808b1eec2bc92550bbe1d3c28881430032077c125832717c22bac00e8525018e592410a8493059e01120a1d5a702861eec38885790805069e11f80d4828706c40d385ff2a1213242ef82552b9e08fca9095a703be08cc11c836307e60b4428d8143040300ac04f41b1aa420064378836302e5069ead380d481af0ae434d84c8805f1bdcad381c90bbe486c06b40198aee1eec2bb85df03be006433c851a803315dc2a287170e26006402e802f05c6122202ec0bf00b905b637882a104a504a6306882a805700ac11f801d00f608cc11c8039000e01a45758671077a21142a18d67036101a614683cf052d00e600e831d06520074003807b00560ddc11f8071001207f454f8995057a2bac5ba813b077a127c26580f923024952015c02b075a1504024837700b60ddc0159641075a14e401c8cff0d563b4c3a8853b00921e3c422812926d900e601583ad0a721f9c1bb8329072100ae194801d047200e41bb823f00d210dc015406983be4a6c1c8833b07fe0f8c1e482968057) (q (ReplayFast.packedGroup 6 0x48c18c8b62824700245ca8431172654245cc842d170e28942d6802f038629043d5835900e2377454b40d3901a21bc24e40b7801208fc01285cc805f02dc0c3831f16f200bc0048c17000e542460d85ef0326300c302842d076a222c42480d30fea3042069c009182e10b409194fb0b62034a0c9c7f50689048e1d88009182e064c316888b103e21241ed94fb00f2034e5df8319164500be05b818703260c7c5bc8009182e30540e28007005e300c1ca8605112216c41908b22805f001c60a80d30eea186c0048c17110a10c4936957d005e1bc409140d3982a186c4658009182e306c2f78193038a1764069803918250676003844a816f064c0ce8555063a2be40048b950b5e1da40e7801d2b922e640cf80b71726503ca73831706ba2e1c5b18b710a1a18145b7419f8aaa57245cc80090bde2e5205bcaf900122e542d782af016e2e1a0cec6af032600245bc8c170ed216b40ce8319177e500c83c88a903e22234ac188451806180c21680070bc106760c980091646173403c818d09963fc421b8324831b074414d4187983215545cb417f8d9a05fc0afc71b0272057a0bfc2f702db0bcc014416b876605ac863846306d104d623a813482d70ecc232847124f505a6178872480a7014c14a415f80a60922012c05300490446029811082b7014c0f940ed80a603b2081c05302050566029833482ab014c108406b80a601aa0a7c0530f7104d602981348293014c260414380a60dc2079c05301e504ae02988c48247014c0d9411f80a606b2086c05304c1042602987770dde0c32083d59b08862fa2077cc6d18f6305c0a78ad681bf1cbc20d40118022490c91c840f226d010e02195ef058a31c427d8c6a81af1204a8f40c9800e451c13e928a817b014c10c40b7818208b204fc1d1023d020e0298139015a0334067852501da020a049c215003a00143f74083800a0c0a039d5b30e220cf2008c007217d003682490c524de05a42b581e3016e2074b29924d04fe49cc2bc83f924ce0034041801101ba037c917865f013e142421a83330ed60b6c30c82090541004601e878c801f590489f90c50cc615e41ff878f075a41241fc800f0022004c93781711f52499c0068169010602dc41780730a6a19141f484cd08b501ce44e83990ad6198c01e81d50cde19b41e186af247a024c2e885d723ce095c1938333245e037c70382e900e624d2049c053105e0e643e083e707d2161420684cd077a116c049865b0cae07d43ac40b78f4e1e7420c40b18c8e11ac0708bb8812b00e41f68d84812749c42c5925a81230014027408780a60a92027c0530012013c043805f017e024c22a404f800e013c0668f71227e0f548a3404f810e017c29d8543017e02ec12881df000e033406081af034206a419587950a3e013c61280ef0b8e120c23a827d01ee0ccc41f4087819a1d3413c808707aa0a5a043c0cd04f21d3406081a105920f2c1f14059800e0a2202bc399010602da029c007000a0bac02b8e4b00a606d40d1963101b1015e6c080591a7600f42f4856b00ae390410d88650f92221c0438e312c8a385432480910cda11c471d40918d5e0bac02980871c6217a402b8e4103e20dfc1bd832504820394a5f40878bd2360402b8e410436016469d803d10ca1f2c3d287c31076191c2358199087e4ecc27a8e3a80af360402c8d3b0ad600f42f485a5010e1efc3e187c90f9e20ec44380571c2a5914718864701c211ac0cc8259087a58dc3b081070cca07fa02bcd8100b234ec04387bf0f92221c3e587a50f8620ec06d87cf0bd20bacb278cc500ae16942b5803d193e037c32491c3012238c4235819901ae10fcb1993b304b258dc3b08149020e06f409580b11bd50246175805308ea4c940c64087847e121202cc0590319014e003808700a60df41c08e191bce5484b218e45050233f2043c24300a600140f5405385e2014c04d88c680a700140434047893e59ca013c027003604340bf40318012285a002c2ad05ee001401880071f6900c617b80050062001c93a403185ee00140a183d5000e4a32002c095017a0b7c091855d00a6001401880472c82117c048870309aa04241ea92a3005a4a92048c2ef008e590422f80bd000a00c402981230aba025416f80910e0204241ea929281230bbc002812307aa4b42023c143055a0bbc5da80bd000a00c402981230aba032404a82df0e06011c94c810908e24bca023c12307aa001615680c902461574029815505de3f0c7e8862105be02f40238143012a3edc32480df0e06102c2008fd5012211c4464810904d6225444b80051462220c298858882ab014c15682ef02aa1c043818fc882ab0ab4177816305ee011c17796410e4a117c029812302b200b40aa41598aba0ab416f82f7059a19bc0ac82771f41056644a80db02860ab402380bd2d5205644da86211f5105660a1804706924c3418e863d186d055615682771f59014e156804705de05540298fcd0e0a3fda029c1550246011c17782f707aa4b54029933882ab048c06482ad008e055424592f682ab048c04a964108be0ab402380bd05be05540038fb282ab1574018810907aa4aaa091c0c902860ab402382ef05ee048c9708f41105a4a2c13a908d004a4faa091c143055a0bbc0918fcb04ee3ec2091c143019202f4091845f08e259049854123817a00c42b180c9012a) (ReplayFast.packedGroup 6 0xd424f807f078619aa03fc45f0d5e199c262940f05c901e60058037005a2f8201ad271006e12b2019c00b006a01040168035006e0c4401990c5006a0104028800b08f203ac17c82f1023648f406583c31689010601b8be4806b00dc01990c5270a002c36b8a470e5e50ea019c00b00661b5c01a8595093e0ee426485cd02ea031a01ac0370066002c5238475264a0352019c0371f5249c400283cd006a48bc005849f24e200dc89f80330ac2221c5f28475098e1abc367962724e900d6005849f006e116423a8be480671f2400580371f5244fc019927508ee194c022857d1dde49c436596710b9a1a34009815502122702019d13f0f9200dc00587bf0622085c36b82a3073a291a005c005006e002c01992750902117c01a8311030900d6005803324ea12040ac80788067002c01b8035000a44fc0198483218a1efc10a8311042e1b5c1514033800a00d49358647006e2f9493780371f5244fc92680330e4e1de410b809124e500d693586470016117c3e187c9107600d424190c524de038469e843d24ce124c1fd83f9209202f493940358f96206c005845f006e3ea492680350ad20e9a005d26b00fe49d4002913f0ad60104862800b0f861f2441d88870161002e02090c5000a44fc03f9275006e1efc10a8311042e1b5c151800a808300dc7d48005227e01049388eef008249c401b8fa90f862f8c41d926b00fe0014020803706223ea489f803324ea0b84917926f074211fc0cc92670e020fe49394041806e3ea4002913f00fe49d49359385249a119c170922f008246dc15587c3107658cc36b8cc68083001403f926b24ea4e1492684670c8e165c02040918ade042a020d24d227e20943578175008101fe03f926b05f24314232926e80ff00dc03f8005042e056c188407f80fe4314aac804480ff49ac367807f24e2055404881b880ff01fc9269641227e0b8c917864d006e3ea477785610f865adc41d816707f649bc69e926680ff0e94022c03717ca0564523403786d601140c28045249a00dc862845f08e649d436784c7006e431411f8045249a11a403f926a808b00dcb18817106d600dc862801d047244fcb1892750f7e1f0c3e782cb236e0114b3480e50a7615e492d8deb050e0402022c36b006e007411c9631022a49ba01bc2f924ea00dc926804508da49ba022c2ad227e007401b8045249900de1a982f1006d02b606880ac830b4934002821c82cf41240b382f3247901e611f8a46801749ac93a8005249a08fc005924d08d20aca005c0e11f5201e4005417f803a022a0bac56f016d03a6074822081db149406680ec82b7165c0aa412f8a8614ec05b40bb841e02da031c76d0ece326a024c17f037d008eb2c87be8043008c0108063009202ec1fc800106c102ee05d801d0466018c1988005030100ee01d9284822b49ac93a913f01f2431205ec701110e2184334845d0d5e045205bc0090b89019e05b932502ea04bc190806702b605d400283ff017a11343a6417582ea15cc0c2415b8ae6056c0ba818580120c84ba9417580121f5a0adc15b07fe0014097932504c6019e00480670b9a05d4314415b82b616ec05b415b801215cc19085c4825f085411f930d016e1b5c004812f03ed05662ca815580120b1a09dc15508a6082a04cc09924a1048e2b387bf0e020ad2083c007251e099c8f84103a49e0bfc8a040f9807a1efc3e587a50f8620ec0cc818f09ea4eca020d273227e09f4178923c8007000c0cd403f808200fc89c4041808200f486040cb81560db40f2404788ee011a02ec05d0e821cfc0834091aa12132a022c21505fd000e0038002805f5304012820c803f007c01780450122032c5a280f906aa0d245409431162d03e60048b4114262cfc0e1800701a65312065cb3f1426070c0048b4101a62002048c02f003e01140048007294e1dfc24c80908143181421694ec8123284c0e1800916821dc45a18b731012202c452888d0d76542439b8b110bde2d12043c09101b10116004802f003e001c05080cb010e297c5ca8c730ee64f4c03c88090296335c09d87ad085603e4905824d18822f4c634861b00721aac63684ed09de31ec56b80ab008a040c0c24087805e028404380cb838e070c52e4087814200bc00f800716e62034405888d0196297451280870862186c8e885eb007220ac0228a5b07ba08f450040cb801200bc00f800716e6202c446880d10de202445287ad014201e4115849d052609340f88b93187e319c0d580bf0002048c63b801d0195048e0d583eb272650ac2f381f90de20d8c09182d318e9032e2d885ef1ff2173436b95b300ce1baa050c009005e007c003818d144a2e540e1801d16e6539c4058b87111a0a4a043c2931499007e00f80a1010e001c0ac80090196056c422887b000a09020adc23502b64fe4b33415ba4fe15f43ca80d481971b343678c2524fe032cb208241040a0a640ad415985962114ac19629047e19c2043c0a1003e05640c380d5017e064cac1829f00560004043844883270b2c06a4187804a007c0508159017e085403d807d019e0b2cac18845000e0cc451a96b900561a3c1938525236e49d4917925b01ba228c3e88dea82b34fe416593f900f602fc6fa81d1108a0cc4b5c87510e8605642958321098d048e1c78bd081430c840178009172e2e542d68a250246001c0504123972e)))) (q (q (ReplayFast.packedGroup 6 0xc387801f14be305c0e1841518f6200440293e7026e2fdc02780130226310406283ed00fd003e0018a5f182e070c00f828715ae003c63d8801100a1fe4ae58bf702ca000c00f8ad7001e31ec60b8a5f0386200440287f92b962fdc0ae86fb10121fcc72b818906020afc5e9936718f237ec4ee400f982e2b5c1aa8003000e54246398b61001a10ac620400d811a00e2001c007182e31b40068ad706aa000ca848c7309de514a001cc6d15ae051c60b8355003e001c52f81c306f2272c63d80ef100202c427a809d101a201472987b727ce09b4a2e94d101f6015c09080b5000500366368007182e003409b8bf6801b297c0e1801f069253948e487f918e62014a848dfb00910006004800f009600940068017000a09041ff800106320bec0bd400f802e0ffc007804b00f601f411f80cd07fa00b4015882b06e6108c1df800707be15042bb8b7500b659241e080ad091d005e016804b01aa08e40d380010122003c01580170af20fe41ef882a802f0f3c132400f802e0ffcb4694a70e7e003ca8480410002144c01940178096529c3a181d10a4e37ec00795090082000492a805300ba0ff4212817d004a15dc1798f4705c6022c00c81db002d01760e885272a12014c92a8a1f2d1a01ac0bd400f809602ac14582f9004a0bc4007405584460c1a028c2bd0e620152025c23107fe001c00e8009023100de1058065006d00c60188041165500c60038077151200c45a083830102014403c83250096027c02e84b916ba2d3c1dd93b081032d5403b948d28a62d8403b8a8909de2d3c0188081168101de0188b4106860692018c0c7161a01dc5aa80a700622c741b2975e8063031c586807716aa014403c80a72a9e2d74333803103a2070c1a186e3069a34c41a8869509e22d245a781310e1e054c0958096818f01dc5aa805100f2029caa78b5d0cce00c40e18697000e2ffa053c07716aa0e0ca8480a680ef01dc27c8283151101de0038cd680a3001c03b8b490fea01dc5a4801d16aa1dcc9e9814b101a10ac4378b371bba2a241cf946d11ca2d745a08051169d01de018812500ee213406394f906362c32063c0c710121eb401881c329b20f2c0a58dfb16a9031e01881c3071a4f4c3b38b552a122d7203bc0310386203c3d8838d27a61d9c5aa8b5d00ee553c5a0931b151102c6058952a801b1b34006815f0012495205ec007251d012e004803100962caa028c4bb00a102c642894ce815f3fbc11482251f05029e004803116562a24bc98b5c8143019c47c4097828606da04ac1072295009e23180f88027004c0134035806a007202ec4b900b9024600389e8811704e4073408787da055c9e5860d07ae16ac1d586db24aa1002040c081010e0fb401c8095116a1d2c30b844308a2139a043c0090a2e00ac26f84fb00aa045c12240818a32145c3778689010e33bc0468039057a00ac0fe84310856001c219808b029e015454f83551cbe4f4c625880d08861edc2728d690282380404d83fb297205ba03fd3910e96535203cc07916ae074c003807916ae5424004807f010200740b04081801202045968b5b0ee201e45ab834701222d0c04b8b5f00fe073450c81c30716203441a94a72a9a1cfc3a184c7014213c45a8815300725354abc931916720f7408680af29a502862f781771631025e03c950916ad024603c8b572a12002403f893902fd02060048b5b00f22d5c21680ff167101e6048809716be0204545843100f1025e05085170012089c5ad80811516070400380a70822532459c842f024e148c2f58873012e203c73d8b2c814f028428b8009044e2d6c0408a8b0382029c4399486814f203c73d8291165902860408a8b163e0d3c003800916b6572459680d32b3d021e377814c810302045968007010e032c5af835716c102060438081012300245ad408181020244afc8b00812322240cb8b1e810f00242188b5a8103032c5af407f96b62d7c5968a8b06b201fc5ab833f0862204203fcb2d16be2d6c1ac80ff1672001c2f780a080f30d6c0e084fb0bde0674399861480c7021c06a40518d3e1c22027c0070d21005e1dc801680930e2ca628062808f0be4012403b895200ea022c6f101d1010600280410002073c18e801d008a0c7400e80410002073c014835d022101060e783a30082375c022c04f01b1010618e83a3000e002406a83ff023100d60f08034806f46e45c68426806b033c05180ec80670014040402d800e002a007c139014e060a006c571016d002e9368005001a49d4022800d24ea1b3c0058477006600249928048801b002c0208475008244fc007803524de00b486284710019003e020926f005a4314238913f001e002c01b839d04820036992800c808300b4862926f08e2003c10a82b2805b00b40058479006659040204033801e002c01b8241073a00d2016d385001611e401b86d7098e127c523400f801600cc22f804700f201fc93a8051270a4c94016800f08910146005803308be011c0288037148d01fe365815501be270408485cc80f3002c019845f008e004c075963b257501462ca849f2c6a0ee400d94370a7a196c39786a10291011e0198051006a05c401b800b008e004c06b8be480a300dc03c805117c101e617c927524e201e489f8561006e0c4400580eb0066117c7d482f105c2046c91e922f01963bbc32487c9110e) (q (ReplayFast.packedGroup 5 0x65401183ed1699012e00480310ec61bfc005809b007a00b4020800700421ae42188b291fce016c72988db169a2c6c1768e56807f000c0dd403d83a2000c00080628077000c0b18065005900e6016800901e900d673c85e3054d00ae0258b5301662d32013c01d0182000c9ea402380b616045ac402188622a1a00ec02d00123f7a00ad70d0921004600195b680170354001c001000a000c0b680070016004401580c10006007403d807d002a035c70883fb0146108c1df850f05e604e419c4015800e002c008802b003a08ccac180c101e2001400080768023000c00a82f900210056001801d0466001400080c12b06287c07882f307b1004600a801100b90056001801d00fa0052008c003003a01f40558011002b035c173401180060bcc00180070002001400e8215014603340e88015008204e429280f308020044376804d03b50056a8480150006001c11f8fa516e9005600186892c51000e010803f000e001401a803907f6028c06680cf000208fc142800b003a01ec10a8041046601c4004800308be0ea400a81df048604ccb3f852500560c9c31580dd01e601bca8482e7023e359c2a680fd023a17441a3803b004602f401392868077451c89a9141027e3c4a011d63705d20e140de804f027a1ea49f394d100a6302a00ac285052e016404a83f10b1a00ec3cf81d7002a008c89a913d224e19241cc81048047008c29a8122802b47bc8a48015246d00ee9b18621219e47bc8a48015a4d200f43df83990bae02240fd87c2800700e4010803f0146033406780070016007410a8005000208fc00480150f2a149429d80f302d6000c00f803b050e359c14b80950c42433c8a48027804e49e2010c00500020084a068180804300140008dd7003a08cc003800b03a200acac181a10072556c0108072807300e40028001007e017c6eb403f803a028c03c40398002001c002823f050a002c00e8215046600fc03f8083019e033401a80a303d202043e181df2cfe036c292832701e62c3c08182ff007248b2041c23f000e0004002800b00fe020402fc001080a001c005801d046602e4388805f2b0637d40154081852e02041e7925681030f3c645407fa28e0f3c89c407985e2020a03bc23f00d101ae114826e80cb0f540b9405d8002102a01bd5b3006d00ce019824080b717bc5ac405785e60092029c5ef181d013e5c285ef1701012e2668f6d016613bc5464015802a15049c14049815e57f201cc0e3028900ce11f80298026009200cc00915e20d5461b401787f620aa009c5710d9a0bcc00280b70b2204bc000802907b202ec6b3400f85c603da001c041001e032c00781c90156) (ReplayFast.packedGroup 4 0x18451a401d802a0a7200dc041002a0014192800d000e0bcc17882dd060a00242e68001000601241ba805502f20544324818b23850066004847b29b639e45324017807a00e200ac0070016000c00e8017002a0b74005800d003a0c6c00380050d5e00f4000802d000600240499007050a0dd40bc937b006e0764324817b07f60154380866b110e137c18d937b02f6028c0ee8005000e00041428003011a1dd40a7825f239a1b6409d802f0036161409a83970a6e17542e982c2802b002c006801d008200f4000802d0012005400c80450581007600986cf0d061a043ca803e80330104005800d002a001c0028001005a000c00e900706ea1c0c00c86210191007600180178dae019c5d340158636001c0028003046e09bc9bd80130dae0282006c03d003a00540058021001a023400b8007000a00f40008023004e0be40b44027a15a3e6404c4023967e2cf454084ef0259005600186e50042002c0028001005a023434480a5105622148e6836305e20b741fd942b09220054123831505fa1b5c0344021807a00840048031005a10c45ac4021807a008c37f802100ea00ac101801d0002002404383a90ca1008e01e8026804300040018021039e018a010c03d00961ae437f83e50016023c00480310ec61bfc04d803d005a008400e84310182))) (q (ReplayFast.packedGroup 3 0x1c012857d027200a401e8001005a0024a8f803b014a19ec0948050800f010400a8005064a003401e80030dca001c00e8093062646e40bd87b303d9001e0018191003604e40208015000a0c94005828700420c3c10380170b520c2406180070032004c0338f69010a512c12e801e8033006c0208015064a00841878017118604e4104800303220c2428d85a914120004002800d007a5c1c0218054802f010400a83250042081c00d8005001a002c0138019004655f400b40278082005419280210626006c002800b007a00040048789006a0f62011c00302c601ac0b94021817e000c0c886e50036010400a83250016) (q (ReplayFast.packedGroup 1 0x1a000c00500160fec0548000800b002c0028003000e00cc0c886e5014602a4014802502f601b40078003000e0094014803f0d9e00f408740018006) (ReplayFast.packedGroup 0 0x2200040018057000d00060028007063a0002002c003008e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37996 : (runProg 6 (evenMask 217) (s37996,get4 s37996 0) p37996).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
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
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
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
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 45] [30] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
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
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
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
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h44 h72 h76 h88 h90 h92 h100 h102 h104 h110
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u15 := Z724
  have u79 := Z725
  have u86 := (R u22 Z1076 22)
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37996 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3596,Z6890,(R u1 Z4 1)⟩,⟨Z948,(R Z4914 u76 76),(R Z7440 u110 110),Z948⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),Z5704,(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,⟨(R Z2801 u86 86),(R Z6334 u110 110),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z194,Z3810,(R Z7021 u104 104),Z194⟩,⟨(R u22 Z1096 22),Z5066,(R (R Z7559 u44 44) u88 88),(R u22 Z1096 22)⟩,⟨Z2176,Z5855,Z2176,Z2176⟩,⟨(R u90 Z3006 90),(R Z6514 u44 44),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z472,Z4140,Z7160,Z472⟩,⟨(R u90 Z1334 90),Z5220,Z7757,(R u90 Z1334 90)⟩,⟨(R Z2370 u38 38),Z6052,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3194,(R Z6648 u104 104),Z3194,Z3194⟩⟩,⟨⟨(R Z720 u110 110),Z4496,(R Z7258 u104 104),(R Z720 u110 110)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5461,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2577 113),(R Z6178 u88 88),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨(R u127 Z3297 127),Z6761,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3656,Z6914,(R u65 Z28 65)⟩,⟨Z980,(R Z4955 u76 76),(R Z7483 u110 110),Z980⟩,⟨(R Z2024 u104 104),Z5740,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2871,(R Z6363 u88 88),Z2871,Z2871⟩⟩,⟨⟨(R u72 Z275 72),Z3858,(R Z7048 u44 44),(R u72 Z275 72)⟩,⟨(R Z1177 u88 88),Z5116,Z7603,(R Z1177 u88 88)⟩,⟨Z2218,Z5903,Z2218,Z2218⟩,⟨(R u127 Z3051 127),Z6548,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z517 15),Z4186,Z7191,(R u15 Z517 15)⟩,⟨(R u92 (R u90 Z1435 90) 92),Z5260,(R Z7788 u44 44),(R u92 (R u90 Z1435 90) 92)⟩,⟨Z2478,Z6091,Z2478,Z2478⟩,⟨(R Z3226 u110 110),(R (R Z6676 u44 44) u110 110),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u79 Z744 79),Z4538,(R Z7285 u44 44),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5497,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2636 113),Z6210,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3415,(R Z6793 u88 88),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3703,(R Z6948 u88 88),(R u1 Z45 1)⟩,⟨(R Z1019 u88 88),(R Z5006 u76 76),(R (R Z7517 u44 44) u88 88),(R Z1019 u88 88)⟩,⟨Z2109,Z5820,Z2109,Z2109⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z6390 u88 88),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u79 (R u72 Z335 72) 79),Z3880,(R Z7085 u88 88),(R u79 (R u72 Z335 72) 79)⟩,⟨Z1247,Z5145,Z7695,Z1247⟩,⟨(R Z2289 u100 100),Z5968,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3105,Z6572,Z3105,Z3105⟩⟩,⟨⟨Z618,Z4318,(R Z7209 u88 88),Z618⟩,⟨Z1496,Z5295,(R Z7832 u104 104),Z1496⟩,⟨(R u113 Z2529 113),Z6120,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3249 127),Z6702,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4642,Z7343,(R u15 Z762 15)⟩,⟨Z1817,Z5602,Z1817,Z1817⟩,⟨Z2688,Z6231,Z2688,Z2688⟩,⟨Z3467,Z6817,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3746,Z6984,(R u65 Z117 65)⟩,⟨(R u22 Z1080 22),(R Z5040 u76 76),(R (R Z7535 u88 88) u110 110),(R u22 Z1080 22)⟩,⟨Z2141,Z5836,Z2141,Z2141⟩,⟨Z2961,(R Z6430 u44 44),Z2961,Z2961⟩⟩,⟨⟨(R u1 Z415 1),(R Z4092 u76 76),Z7125,(R u1 Z415 1)⟩,⟨(R u92 (R u90 Z1317 90) 92),Z5183,Z7730,(R u92 (R u90 Z1317 90) 92)⟩,⟨(R Z2342 u110 110),Z6019,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u63 Z3127 63),Z6608,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z671,Z4362,Z7239,Z671⟩,⟨(R u90 Z1532 90),Z5435,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2545 49),(R Z6152 u44 44),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3265 63),(R Z6734 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4704,(R Z7401 u88 88),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1886,Z5656,Z1886,Z1886⟩,⟨(R u113 Z2738 113),Z6286,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3540,Z6853,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3616,Z6901,(R u1 Z15 1)⟩,⟨Z961,(R Z4920 u76 76),Z7444,Z961⟩,⟨(R (R u102 Z1975 102) u110 110),Z5728,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u63 Z2826 63),Z6339,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z213 1),Z3826,(R Z7029 u44 44),(R u1 Z213 1)⟩,⟨Z1130,Z5070,(R (R Z7563 u88 88) u110 110),Z1130⟩,⟨(R Z2183 u110 110),Z5859,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u90 Z3010 90),Z6524,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R Z484 u26 26),Z4148,(R Z7169 u110 110),(R Z484 u26 26)⟩,⟨(R Z1363 u28 28),Z5239,(R Z7762 u44 44),(R Z1363 u28 28)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6064,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3198,(R Z6655 u44 44),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z726 15),Z4504,Z7270,(R u15 Z726 15)⟩,⟨(R Z1629 u28 28),Z5484,(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u49 Z2596 49),Z6190,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3316,(R Z6772 u104 104),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3665,Z6929,(R u65 Z32 65)⟩,⟨Z989,(R Z4962 u76 76),Z7488,Z989⟩,⟨Z2029,Z5744,Z2029,Z2029⟩,⟨Z2880,(R Z6371 u88 88),Z2880,Z2880⟩⟩,⟨⟨(R u102 (R u72 Z286 72) 102),Z3862,Z7052,(R u102 (R u72 Z286 72) 102)⟩,⟨(R u22 Z1183 22),Z5127,(R Z7615 u104 104),(R u22 Z1183 22)⟩,⟨Z2225,(R Z5935 u44 44),Z2225,Z2225⟩,⟨(R u127 Z3062 127),(R Z6554 u110 110),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4208,(R Z7195 u104 104),(R u79 Z550 79)⟩,⟨Z1452,Z5264,(R Z7800 u104 104),Z1452⟩,⟨(R (R Z2504 u104 104) u110 110),Z6096,(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨(R u63 Z3232 63),(R Z6683 u44 44),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4543,Z7290,(R u79 Z748 79)⟩,⟨(R u102 Z1755 102),Z5502,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u36 Z2657 36),(R Z6215 u44 44),(R u36 Z2657 36),(R u36 Z2657 36)⟩,⟨Z3432,(R (R Z6799 u88 88) u104 104),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3719,(R (R Z6952 u88 88) u104 104),(R u65 Z65 65)⟩,⟨(R u22 Z1032 22),(R Z5010 u76 76),(R Z7521 u88 88),(R u22 Z1032 22)⟩,⟨Z2115,Z5824,Z2115,Z2115⟩,⟨(R u49 Z2921 49),(R Z6396 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3885,(R (R Z7090 u44 44) u88 88),(R u79 Z344 79)⟩,⟨(R Z1260 u26 26),Z5167,Z7703,(R Z1260 u26 26)⟩,⟨(R (R Z2293 u76 76) u100 100),Z5991,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨(R u92 Z3110 92),(R Z6583 u44 44),(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨(R u15 Z633 15),Z4326,(R Z7213 u88 88),(R u15 Z633 15)⟩,⟨(R u22 Z1502 22),Z5300,Z7841,(R u22 Z1502 22)⟩,⟨(R u113 Z2533 113),Z6131,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3253 127),Z6707,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 (R u72 Z786 72) 79),Z4660,Z7352,(R u79 (R u72 Z786 72) 79)⟩,⟨(R u36 Z1824 36),Z5606,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R Z2696 u100 100),(R Z6240 u88 88),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3493,(R Z6835 u110 110),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3759,(R Z6988 u110 110),(R u65 Z128 65)⟩,⟨(R u22 Z1084 22),(R Z5047 u76 76),(R Z7544 u88 88),(R u22 Z1084 22)⟩,⟨Z2145,Z5840,Z2145,Z2145⟩,⟨Z2986,Z6439,Z2986,Z2986⟩⟩,⟨⟨(R u65 Z440 65),(R Z4106 u76 76),(R Z7132 u44 44),(R u65 Z440 65)⟩,⟨(R u90 Z1322 90),Z5187,(R Z7736 u44 44),(R u90 Z1322 90)⟩,⟨Z2347,Z6030,Z2347,Z2347⟩,⟨(R u63 Z3140 63),Z6619,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z689,Z4426,(R Z7243 u44 44),Z689⟩,⟨(R u90 Z1539 90),Z5441,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2549 49),Z6158,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3269 63),Z6745,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z888 u26 26),Z4714,(R (R Z7406 u44 44) u88 88),(R Z888 u26 26)⟩,⟨(R Z1896 u38 38),Z5661,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2750,(R Z6296 u88 88),Z2750,Z2750⟩,⟨Z3553,(R Z6867 u104 104),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3620,Z6906,(R u65 Z20 65)⟩,⟨Z967,(R Z4929 u76 76),Z7451,Z967⟩,⟨Z1983,Z5732,Z1983,Z1983⟩,⟨(R u127 Z2841 127),Z6346,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3831,Z7036,(R u65 Z227 65)⟩,⟨Z1151,Z5090,Z7578,Z1151⟩,⟨(R Z2188 u110 110),Z5865,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u63 Z3019 63),Z6532,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u90 Z495 90),Z4170,Z7173,(R u90 Z495 90)⟩,⟨(R u92 Z1375 92),Z5246,Z7767,(R u92 Z1375 92)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6072,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3203,Z6663,Z3203,Z3203⟩⟩,⟨⟨(R u15 Z731 15),Z4512,(R Z7275 u104 104),(R u15 Z731 15)⟩,⟨(R u92 Z1645 92),Z5489,(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨(R u113 Z2621 113),Z6198,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3324,(R Z6779 u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3680,Z6936,(R u1 Z37 1)⟩,⟨Z1000,(R Z4980 u76 76),(R (R Z7496 u44 44) u88 88),Z1000⟩,⟨(R u36 Z2047 36),Z5748,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2884,(R Z6378 u88 88),Z2884,Z2884⟩⟩,⟨⟨(R u15 Z314 15),Z3868,Z7062,(R u15 Z314 15)⟩,⟨Z1189,Z5135,(R Z7624 u44 44),Z1189⟩,⟨Z2237,Z5955,Z2237,Z2237⟩,⟨Z3073,Z6560,Z3073,Z3073⟩⟩,⟨⟨(R u79 Z557 79),Z4241,Z7200,(R u79 Z557 79)⟩,⟨Z1471,Z5285,(R (R (R Z7823 u44 44) u104 104) u110 110),Z1471⟩,⟨(R u49 Z2514 49),Z6102,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3237 63),(R Z6688 u44 44),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4549,Z7296,(R u79 Z752 79)⟩,⟨(R u36 Z1770 36),Z5506,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u36 Z2666 36),(R Z6220 u110 110),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3439,(R Z6803 u88 88),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3735,(R Z6956 u88 88),(R u65 Z70 65)⟩,⟨(R Z1070 u86 86),(R Z5031 u76 76),(R (R Z7526 u44 44) u88 88),(R Z1070 u86 86)⟩,⟨Z2122,Z5828,Z2122,Z2122⟩,⟨(R u113 Z2943 113),Z6408,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R u72 Z400 72) u88 88),(R Z4052 u76 76),(R Z7094 u88 88),(R (R u72 Z400 72) u88 88)⟩,⟨(R u90 Z1268 90),Z5171,(R (R Z7714 u104 104) u110 110),(R u90 Z1268 90)⟩,⟨Z2303,Z5999,Z2303,Z2303⟩,⟨Z3114,Z6591,Z3114,Z3114⟩⟩,⟨⟨(R u79 Z647 79),Z4343,(R Z7220 u104 104),(R u79 Z647 79)⟩,⟨(R u22 Z1509 22),Z5305,(R Z7846 u44 44),(R u22 Z1509 22)⟩,⟨(R u113 Z2537 113),Z6139,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3257 127),Z6714,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 (R u72 Z793 72) 79),Z4678,(R (R Z7378 u44 44) u104 104),(R u79 (R u72 Z793 72) 79)⟩,⟨(R u36 Z1831 36),Z5634,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2700,Z6256,Z2700,Z2700⟩,⟨Z3500,(R Z6841 u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z141,Z3763,(R Z6996 u44 44),Z141⟩,⟨(R u22 Z1088 22),(R Z5051 u76 76),(R (R Z7549 u88 88) u104 104),(R u22 Z1088 22)⟩,⟨Z2155,Z5846,Z2155,Z2155⟩,⟨(R Z2991 u26 26),Z6448,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4116 u76 76),(R Z7141 u110 110),(R u65 Z449 65)⟩,⟨(R u92 (R u90 Z1326 90) 92),Z5191,(R (R Z7749 u44 44) u104 104),(R u92 (R u90 Z1326 90) 92)⟩,⟨Z2354,Z6036,Z2354,Z2354⟩,⟨(R u127 Z3154 127),Z6627,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z693,Z4456,Z7247,Z693⟩,⟨Z1553,Z5447,Z1553,Z1553⟩,⟨(R u113 Z2569 113),Z6164,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3273 63),(R Z6750 u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z917,Z4722,(R Z7410 u88 88),Z917⟩,⟨(R u102 Z1901 102),Z5683,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R Z2774 u38 38),Z6311,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3572,(R Z6875 u44 44),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3637,(R Z6910 u104 104),(R u65 Z24 65)⟩,⟨Z973,(R Z4935 u76 76),(R (R Z7469 u44 44) u104 104),Z973⟩,⟨Z2002,Z5736,Z2002,Z2002⟩,⟨(R u127 Z2850 127),(R Z6358 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z244,Z3847,Z7042,Z244⟩,⟨Z1168,Z5098,(R Z7590 u104 104),Z1168⟩,⟨(R Z2211 u44 44),Z5870,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u63 Z3037 63),Z6540,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u90 Z505 90),Z4178,(R Z7183 u44 44),(R u90 Z505 90)⟩,⟨(R u92 (R u90 Z1422 90) 92),Z5253,(R Z7779 u104 104),(R u92 (R u90 Z1422 90) 92)⟩,⟨Z2469,(R Z6083 u44 44),Z2469,Z2469⟩,⟨Z3218,Z6671,Z3218,Z3218⟩⟩,⟨⟨(R u15 Z737 15),Z4531,Z7281,(R u15 Z737 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5493,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2632 113),Z6203,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3375,(R Z6786 u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3692,Z6943,(R u1 Z41 1)⟩,⟨(R u92 Z1010 92),(R Z4995 u76 76),(R Z7512 u88 88),(R u92 Z1010 92)⟩,⟨Z2104,Z5752,Z2104,Z2104⟩,⟨(R Z2906 u104 104),(R (R Z6384 u44 44) u88 88),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u15 Z320 15),Z3876,(R Z7078 u110 110),(R u15 Z320 15)⟩,⟨(R u22 Z1197 22),Z5141,Z7688,(R u22 Z1197 22)⟩,⟨Z2269,Z5960,Z2269,Z2269⟩,⟨(R (R Z3095 u28 28) u44 44),Z6566,(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4246,(R Z7205 u88 88),(R (R Z588 u28 28) u44 44)⟩,⟨Z1483,Z5290,(R (R Z7828 u104 104) u110 110),Z1483⟩,⟨(R u113 Z2525 113),Z6112,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3242 63),(R Z6696 u110 110),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4634,(R (R Z7315 u44 44) u88 88),(R u79 Z757 79)⟩,⟨(R Z1812 u100 100),Z5591,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2680,Z6226,Z2680,Z2680⟩,⟨Z3458,(R Z6811 u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3741,Z6968,(R u1 Z100 1)⟩,⟨Z1075,(R Z5035 u76 76),(R Z7530 u88 88),Z1075⟩,⟨Z2133,Z5832,Z2133,Z2133⟩,⟨(R u113 Z2953 113),Z6416,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u88 88) u104 104),(R Z4076 u76 76),Z7120,(R (R (R u72 Z404 72) u88 88) u104 104)⟩,⟨Z1280,Z5177,(R Z7719 u110 110),Z1280⟩,⟨Z2321,(R Z6011 u44 44),Z2321,Z2321⟩,⟨Z3118,Z6599,Z3118,Z3118⟩⟩,⟨⟨(R u79 Z658 79),Z4355,Z7224,(R u79 Z658 79)⟩,⟨Z1516,Z5309,Z7852,Z1516⟩,⟨Z2541,Z6147,Z2541,Z2541⟩,⟨(R u127 Z3261 127),(R Z6724 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4694,(R (R Z7388 u44 44) u110 110),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R u36 Z1842 36) u44 44),Z5647,(R (R u36 Z1842 36) u44 44),(R (R u36 Z1842 36) u44 44)⟩,⟨(R u113 Z2727 113),Z6272,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3528,Z6846,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3771,Z7007,(R u36 Z161 36)⟩,⟨(R u22 Z1092 22),Z5058,(R Z7555 u88 88),(R u22 Z1092 22)⟩,⟨Z2166,Z5850,Z2166,Z2166⟩,⟨(R u90 Z2998 90),Z6500,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z459,Z4124,(R Z7155 u104 104),Z459⟩,⟨(R u92 (R u90 Z1330 90) 92),Z5215,(R Z7753 u104 104),(R u92 (R u90 Z1330 90) 92)⟩,⟨Z2361,Z6043,Z2361,Z2361⟩,⟨(R u127 Z3165 127),(R (R Z6635 u44 44) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z697,Z4468,(R Z7252 u44 44),Z697⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5457,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2573 113),Z6170,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3293 127),(R Z6757 u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z935,Z4732,Z7436,Z935⟩,⟨(R u102 Z1956 102),Z5693,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2790,Z6320,Z2790,Z2790⟩,⟨Z3589,Z6881,Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3613,(R Z6896 u44 44),(R u1 Z5 1)⟩,⟨Z949,(R Z4916 u76 76),Z7441,Z949⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),Z5725,(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,⟨Z2806,(R Z6335 u110 110),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z201 1),Z3813,Z7024,(R u1 Z201 1)⟩,⟨(R u22 Z1097 22),Z5067,(R (R Z7560 u44 44) u88 88),(R u22 Z1097 22)⟩,⟨Z2177,Z5856,Z2177,Z2177⟩,⟨(R u90 Z3007 90),(R Z6516 u44 44),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R Z480 u26 26),Z4142,Z7161,(R Z480 u26 26)⟩,⟨(R u90 Z1339 90),Z5221,(R (R Z7759 u44 44) u110 110),(R u90 Z1339 90)⟩,⟨(R Z2374 u38 38),Z6058,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3195,(R Z6650 u104 104),Z3195,Z3195⟩⟩,⟨⟨(R Z721 u110 110),Z4498,(R Z7260 u44 44),(R Z721 u110 110)⟩,⟨Z1606,Z5462,Z1606,Z1606⟩,⟨Z2593,(R Z6180 u88 88),Z2593,Z2593⟩,⟨(R u127 Z3298 127),Z6762,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3660,Z6915,(R u65 Z29 65)⟩,⟨Z982,(R Z4958 u76 76),(R Z7484 u110 110),Z982⟩,⟨(R Z2025 u104 104),Z5741,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2872,(R Z6364 u88 88),Z2872,Z2872⟩⟩,⟨⟨(R u102 (R u72 Z277 72) 102),Z3859,(R Z7049 u110 110),(R u102 (R u72 Z277 72) 102)⟩,⟨(R Z1179 u88 88),Z5123,(R Z7612 u104 104),(R Z1179 u88 88)⟩,⟨Z2219,Z5915,Z2219,Z2219⟩,⟨(R u127 Z3056 127),(R Z6551 u44 44),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4188,Z7192,(R u15 Z518 15)⟩,⟨(R u92 Z1438 92),Z5261,Z7794,(R u92 Z1438 92)⟩,⟨(R Z2479 u44 44),Z6092,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R Z3227 u110 110),(R Z6679 u44 44),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R u79 Z745 79),Z4540,(R Z7286 u44 44),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5499,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2645,Z6211,Z2645,Z2645⟩,⟨Z3417,(R Z6795 u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3704,(R Z6949 u88 88),(R u65 Z62 65)⟩,⟨Z1023,(R Z5007 u76 76),(R (R Z7518 u88 88) u110 110),Z1023⟩,⟨Z2110,Z5821,Z2110,Z2110⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z6391 u88 88),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z340 79),Z3881,(R Z7087 u88 88),(R u79 Z340 79)⟩,⟨Z1248,Z5146,Z7696,Z1248⟩,⟨(R (R Z2290 u76 76) u100 100),Z5970,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R u92 Z3106 92),(R Z6576 u104 104),(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨(R u15 Z619 15),Z4320,(R (R Z7210 u44 44) u88 88),(R u15 Z619 15)⟩,⟨Z1497,Z5296,(R (R Z7833 u44 44) u110 110),Z1497⟩,⟨(R u113 Z2530 113),Z6125,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3250 127),Z6703,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z764 15),Z4644,(R Z7346 u104 104),(R u15 Z764 15)⟩,⟨(R u36 Z1819 36),Z5603,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2691,Z6232,Z2691,Z2691⟩,⟨Z3488,Z6829,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3747,(R Z6985 u104 104),(R u65 Z118 65)⟩,⟨(R u22 Z1081 22),(R Z5041 u76 76),(R Z7536 u88 88),(R u22 Z1081 22)⟩,⟨Z2142,Z5837,Z2142,Z2142⟩,⟨Z2965,(R Z6431 u44 44),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z426 1),(R Z4098 u76 76),Z7126,(R u1 Z426 1)⟩,⟨(R u92 (R u90 Z1318 90) 92),Z5184,Z7731,(R u92 (R u90 Z1318 90) 92)⟩,⟨(R Z2343 u110 110),Z6023,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u63 Z3128 63),(R Z6611 u44 44),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z678,Z4364,Z7240,Z678⟩,⟨(R u90 Z1533 90),Z5436,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2546 49),(R Z6154 u110 110),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3266 63),Z6738,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z864,Z4708,(R Z7402 u88 88),Z864⟩,⟨(R Z1892 u38 38),Z5657,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2739 113),Z6288,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3542,Z6854,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3617,Z6902,(R u1 Z16 1)⟩,⟨Z964,(R Z4922 u76 76),(R Z7446 u104 104),Z964⟩,⟨(R (R (R u102 Z1976 102) u104 104) u110 110),Z5729,(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R (R u102 Z1976 102) u104 104) u110 110)⟩,⟨(R u127 Z2834 127),Z6340,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z221 65),Z3828,(R Z7030 u44 44),(R u65 Z221 65)⟩,⟨Z1135,Z5071,(R Z7564 u88 88),Z1135⟩,⟨(R Z2184 u110 110),Z5860,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u90 Z3011 90),Z6526,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R Z485 u26 26),Z4160,Z7170,(R Z485 u26 26)⟩,⟨(R Z1364 u28 28),Z5243,(R Z7763 u110 110),(R Z1364 u28 28)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6067,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3199,(R Z6656 u44 44),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z727 15),Z4506,(R Z7272 u104 104),(R u15 Z727 15)⟩,⟨Z1630,Z5485,Z1630,Z1630⟩,⟨(R u49 Z2597 49),Z6194,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3317,(R Z6774 u44 44),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3666,Z6930,(R u65 Z34 65)⟩,⟨(R Z995 u28 28),(R Z4963 u76 76),(R Z7490 u88 88),(R Z995 u28 28)⟩,⟨(R u36 Z2035 36),Z5745,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2881,(R (R Z6374 u88 88) u104 104),Z2881,Z2881⟩⟩,⟨⟨(R u102 (R u72 Z288 72) 102),Z3863,(R Z7054 u88 88),(R u102 (R u72 Z288 72) 102)⟩,⟨(R u22 Z1184 22),Z5130,(R Z7616 u104 104),(R u22 Z1184 22)⟩,⟨Z2229,(R Z5939 u110 110),Z2229,Z2229⟩,⟨(R u127 Z3063 127),(R Z6555 u110 110),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4210,(R Z7197 u44 44),(R u79 Z551 79)⟩,⟨Z1454,Z5265,Z7817,Z1454⟩,⟨(R Z2505 u104 104),Z6098,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u63 Z3233 63),(R Z6684 u44 44),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4544,Z7291,(R u79 Z749 79)⟩,⟨(R u102 Z1756 102),Z5503,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u36 Z2661 36),(R Z6216 u44 44),(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3433,(R Z6800 u88 88),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3722,(R Z6953 u88 88),(R u65 Z66 65)⟩,⟨Z1063,(R Z5011 u76 76),(R Z7522 u88 88),Z1063⟩,⟨Z2116,Z5825,Z2116,Z2116⟩,⟨(R u49 Z2930 49),(R Z6398 u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3886,(R (R Z7091 u88 88) u110 110),(R u79 Z346 79)⟩,⟨(R u90 Z1262 90),Z5168,(R Z7708 u110 110),(R u90 Z1262 90)⟩,⟨(R (R Z2294 u76 76) u100 100),Z5992,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3111,(R Z6584 u44 44),Z3111,Z3111⟩⟩,⟨⟨(R u15 Z634 15),Z4328,(R Z7214 u88 88),(R u15 Z634 15)⟩,⟨Z1503,Z5302,Z7842,Z1503⟩,⟨(R u113 Z2534 113),Z6132,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3254 127),Z6708,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z787 79),Z4661,Z7356,(R u79 Z787 79)⟩,⟨(R u36 Z1825 36),Z5607,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R Z2697 u100 100),Z6244,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3495,Z6836,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3760,Z6989,(R u65 Z129 65)⟩,⟨(R u22 Z1085 22),(R Z5048 u76 76),(R (R Z7546 u88 88) u104 104),(R u22 Z1085 22)⟩,⟨Z2146,Z5843,Z2146,Z2146⟩,⟨(R Z2987 u26 26),Z6440,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4108 u76 76),(R Z7133 u110 110),(R u65 Z441 65)⟩,⟨(R u90 Z1323 90),Z5188,(R Z7737 u110 110),(R u90 Z1323 90)⟩,⟨Z2349,Z6032,Z2349,Z2349⟩,⟨(R u127 Z3151 127),Z6620,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z690,Z4428,(R Z7244 u110 110),Z690⟩,⟨Z1542,Z5442,Z1542,Z1542⟩,⟨(R u49 Z2550 49),Z6159,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3270 63),Z6746,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u90 Z904 90),Z4716,(R (R Z7407 u88 88) u110 110),(R u90 Z904 90)⟩,⟨Z1897,Z5662,Z1897,Z1897⟩,⟨Z2753,Z6298,Z2753,Z2753⟩,⟨Z3555,(R Z6868 u104 104),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3632,Z6907,(R u65 Z21 65)⟩,⟨Z969,(R Z4930 u76 76),(R Z7454 u104 104),Z969⟩,⟨Z1989,Z5733,Z1989,Z1989⟩,⟨(R u127 Z2846 127),Z6348,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3832,Z7038,(R u65 Z232 65)⟩,⟨Z1153,Z5091,(R Z7581 u104 104),Z1153⟩,⟨Z2189,Z5867,Z2189,Z2189⟩,⟨(R u63 Z3023 63),Z6535,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u90 Z502 90),Z4172,(R Z7174 u88 88),(R u90 Z502 90)⟩,⟨(R u92 Z1376 92),Z5247,Z7768,(R u92 Z1376 92)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6079,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3208,Z6664,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z732 15),Z4524,(R Z7276 u104 104),(R u15 Z732 15)⟩,⟨(R Z1656 u88 88),Z5490,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2622 113),Z6199,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3325,Z6782,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3684,Z6937,(R u1 Z38 1)⟩,⟨(R u92 Z1004 92),(R Z4984 u76 76),(R (R Z7497 u88 88) u110 110),(R u92 Z1004 92)⟩,⟨(R (R Z2054 u8 8) u38 38),Z5749,(R (R Z2054 u8 8) u38 38),(R (R Z2054 u8 8) u38 38)⟩,⟨Z2885,(R Z6379 u88 88),Z2885,Z2885⟩⟩,⟨⟨(R u15 Z315 15),Z3873,Z7067,(R u15 Z315 15)⟩,⟨Z1191,Z5136,(R Z7625 u44 44),Z1191⟩,⟨Z2238,Z5956,Z2238,Z2238⟩,⟨Z3082,Z6562,Z3082,Z3082⟩⟩,⟨⟨Z567,Z4242,Z7201,Z567⟩,⟨Z1478,Z5287,(R (R Z7824 u44 44) u104 104),Z1478⟩,⟨(R u49 Z2515 49),Z6103,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3238 63),(R Z6691 u110 110),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4550,(R Z7309 u88 88),(R u79 Z753 79)⟩,⟨Z1808,Z5507,Z1808,Z1808⟩,⟨(R u36 Z2667 36),Z6222,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3452,(R Z6804 u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3737,(R Z6957 u88 88),(R u65 Z71 65)⟩,⟨(R Z1071 u86 86),(R Z5032 u76 76),(R (R Z7527 u88 88) u110 110),(R Z1071 u86 86)⟩,⟨Z2125,Z5829,Z2125,Z2125⟩,⟨(R u113 Z2946 113),Z6410,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R u72 Z401 72) u104 104),(R Z4062 u76 76),Z7105,(R (R u72 Z401 72) u104 104)⟩,⟨(R u90 Z1271 90),Z5173,(R Z7715 u104 104),(R u90 Z1271 90)⟩,⟨Z2312,(R Z6004 u104 104),Z2312,Z2312⟩,⟨(R u92 Z3115 92),Z6592,(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨(R u79 Z648 79),Z4350,Z7221,(R u79 Z648 79)⟩,⟨Z1510,Z5306,(R Z7848 u44 44),Z1510⟩,⟨(R u113 Z2538 113),Z6140,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3258 127),Z6716,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z794 79),Z4680,(R Z7380 u104 104),(R u79 Z794 79)⟩,⟨(R u36 Z1834 36),Z5635,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u49 Z2706 49),Z6260,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3501,(R Z6843 u44 44),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z149,Z3764,Z6998,Z149⟩,⟨(R u22 Z1089 22),(R Z5053 u76 76),(R (R Z7550 u88 88) u104 104),(R u22 Z1089 22)⟩,⟨Z2156,Z5847,Z2156,Z2156⟩,⟨Z2992,Z6494,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z450 65),(R Z4118 u76 76),Z7143,(R u65 Z450 65)⟩,⟨(R u92 (R u90 Z1327 90) 92),Z5209,(R (R Z7750 u104 104) u110 110),(R u92 (R u90 Z1327 90) 92)⟩,⟨Z2355,Z6038,Z2355,Z2355⟩,⟨(R u127 Z3162 127),Z6628,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z694,Z4458,Z7248,Z694⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5450,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2570 113),Z6166,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3274 63),Z6753,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z922,Z4724,Z7421,Z922⟩,⟨(R u102 Z1905 102),Z5688,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2781,Z6312,Z2781,Z2781⟩,⟨Z3575,(R Z6876 u44 44),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3639,Z6911,(R u65 Z25 65)⟩,⟨Z974,(R Z4936 u76 76),(R Z7471 u104 104),Z974⟩,⟨Z2015,Z5737,Z2015,Z2015⟩,⟨(R u127 Z2852 127),(R Z6359 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z247,Z3848,Z7043,Z247⟩,⟨Z1171,Z5099,Z7591,Z1171⟩,⟨(R Z2212 u44 44),Z5872,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3045 127),(R Z6544 u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z507 u76 76),Z4180,Z7185,(R Z507 u76 76)⟩,⟨(R u92 (R u90 Z1424 90) 92),Z5254,(R Z7780 u104 104),(R u92 (R u90 Z1424 90) 92)⟩,⟨(R Z2475 u44 44),(R Z6084 u44 44),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3221,Z6672,Z3221,Z3221⟩⟩,⟨⟨(R u15 Z741 15),Z4532,Z7282,(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5494,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2633 113),Z6204,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3378,(R Z6788 u44 44),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3697,Z6944,(R u1 Z42 1)⟩,⟨(R u92 Z1011 92),(R Z4999 u76 76),(R Z7513 u88 88),(R u92 Z1011 92)⟩,⟨Z2105,Z5817,Z2105,Z2105⟩,⟨(R Z2907 u88 88),(R (R Z6386 u88 88) u110 110),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u79 (R u72 Z328 72) 79),Z3877,Z7080,(R u79 (R u72 Z328 72) 79)⟩,⟨Z1200,Z5142,(R Z7690 u104 104),Z1200⟩,⟨Z2271,Z5962,Z2271,Z2271⟩,⟨(R (R Z3096 u28 28) u44 44),Z6567,(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4248,(R Z7206 u88 88),(R (R Z589 u28 28) u44 44)⟩,⟨Z1490,Z5291,(R (R Z7829 u104 104) u110 110),Z1490⟩,⟨(R u113 Z2526 113),(R Z6114 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3244 63),(R Z6698 u110 110),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z758,Z4636,(R Z7317 u88 88),Z758⟩,⟨(R Z1813 u100 100),Z5595,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2682,Z6227,Z2682,Z2682⟩,⟨Z3460,Z6812,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3742,Z6969,(R u1 Z104 1)⟩,⟨(R u22 Z1077 22),(R Z5037 u76 76),(R (R Z7532 u88 88) u104 104),(R u22 Z1077 22)⟩,⟨Z2134,Z5833,Z2134,Z2134⟩,⟨(R u113 Z2955 113),Z6420,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R (R u72 Z405 72) u88 88) u104 104),(R Z4078 u76 76),(R Z7121 u104 104),(R (R (R u72 Z405 72) u88 88) u104 104)⟩,⟨Z1287,Z5178,Z7721,Z1287⟩,⟨Z2338,(R Z6012 u44 44),Z2338,Z2338⟩,⟨Z3124,Z6600,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z659 79),Z4356,Z7225,(R u79 Z659 79)⟩,⟨(R u22 Z1520 22),Z5310,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u49 Z2542 49),Z6148,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3262 127),Z6728,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4696,(R Z7389 u44 44),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R u36 Z1843 36) u44 44),Z5649,(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨(R u113 Z2731 113),(R Z6276 u44 44),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3536,Z6847,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3773,(R (R Z7017 u44 44) u104 104),(R u72 Z173 72)⟩,⟨(R u22 Z1093 22),Z5060,(R Z7556 u88 88),(R u22 Z1093 22)⟩,⟨Z2170,Z5851,Z2170,Z2170⟩,⟨(R u90 Z3001 90),Z6504,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z460,Z4130,(R Z7156 u104 104),Z460⟩,⟨(R u90 Z1331 90),Z5216,(R Z7754 u44 44),(R u90 Z1331 90)⟩,⟨Z2364,Z6044,Z2364,Z2364⟩,⟨(R u127 Z3166 127),(R (R Z6636 u44 44) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z705,Z4470,Z7254,Z705⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5458,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2574 113),Z6172,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u127 Z3294 127),Z6758,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z937,(R Z4904 u76 76),(R Z7437 u104 104),Z937⟩,⟨(R u102 Z1957 102),Z5694,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u102 Z2791 102),(R Z6322 u104 104),(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3591,Z6882,Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3614,Z6898,(R u1 Z7 1)⟩,⟨Z950,(R Z4917 u76 76),Z7442,Z950⟩,⟨(R (R u102 Z1973 102) u104 104),Z5726,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u63 Z2814 63),(R Z6336 u110 110),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z206 1),Z3814,(R (R Z7027 u44 44) u110 110),(R u1 Z206 1)⟩,⟨(R u22 Z1100 22),Z5068,(R (R Z7561 u88 88) u110 110),(R u22 Z1100 22)⟩,⟨Z2178,Z5857,Z2178,Z2178⟩,⟨Z3008,(R Z6520 u110 110),Z3008,Z3008⟩⟩,⟨⟨(R Z482 u26 26),Z4144,(R Z7165 u44 44),(R Z482 u26 26)⟩,⟨Z1341,Z5235,(R Z7760 u44 44),Z1341⟩,⟨Z2401,Z6062,Z2401,Z2401⟩,⟨Z3196,(R Z6652 u104 104),Z3196,Z3196⟩⟩,⟨⟨(R Z722 u110 110),Z4500,Z7262,(R Z722 u110 110)⟩,⟨(R Z1627 u28 28),Z5463,(R Z1627 u28 28),(R Z1627 u28 28)⟩,⟨Z2594,Z6182,Z2594,Z2594⟩,⟨(R u127 Z3299 127),Z6763,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3661,Z6916,(R u65 Z30 65)⟩,⟨Z983,(R Z4959 u76 76),(R Z7485 u110 110),Z983⟩,⟨(R Z2027 u104 104),Z5742,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2875,(R Z6366 u88 88),Z2875,Z2875⟩⟩,⟨⟨(R u102 Z282 102),Z3860,Z7050,(R u102 Z282 102)⟩,⟨(R Z1180 u88 88),Z5124,(R (R Z7613 u44 44) u104 104),(R Z1180 u88 88)⟩,⟨Z2223,Z5918,Z2223,Z2223⟩,⟨(R u127 Z3057 127),(R Z6552 u44 44),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4194,Z7193,(R u15 Z519 15)⟩,⟨(R u92 (R Z1445 u76 76) 92),Z5262,Z7796,(R u92 (R Z1445 u76 76) 92)⟩,⟨(R (R Z2501 u104 104) u110 110),Z6094,(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨(R Z3228 u110 110),(R Z6680 u44 44),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨(R u79 Z746 79),Z4541,(R Z7287 u110 110),(R u79 Z746 79)⟩,⟨Z1712,Z5500,Z1712,Z1712⟩,⟨Z2647,Z6212,Z2647,Z2647⟩,⟨Z3418,(R Z6796 u88 88),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3706,(R Z6950 u88 88),(R u65 Z63 65)⟩,⟨(R u22 Z1025 22),(R Z5008 u76 76),(R Z7519 u88 88),(R u22 Z1025 22)⟩,⟨Z2112,Z5822,Z2112,Z2112⟩,⟨Z2912,(R Z6394 u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z341 79),Z3882,(R (R Z7088 u88 88) u104 104),(R u79 Z341 79)⟩,⟨(R Z1257 u26 26),Z5147,(R Z7698 u104 104),(R Z1257 u26 26)⟩,⟨(R Z2291 u76 76),(R Z5974 u88 88),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R u92 Z3107 92),Z6579,(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨(R u15 Z621 15),Z4322,(R (R Z7211 u88 88) u110 110),(R u15 Z621 15)⟩,⟨Z1499,Z5297,(R Z7836 u44 44),Z1499⟩,⟨(R u113 Z2531 113),Z6128,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3251 127),Z6704,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z765 15),Z4648,(R Z7349 u110 110),(R u15 Z765 15)⟩,⟨(R u36 Z1821 36),Z5604,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R Z2694 u100 100),Z6234,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3489,Z6830,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3756,Z6986,(R u65 Z126 65)⟩,⟨(R u22 Z1082 22),(R Z5042 u76 76),(R Z7537 u88 88),(R u22 Z1082 22)⟩,⟨Z2143,Z5838,Z2143,Z2143⟩,⟨Z2976,(R Z6432 u44 44),Z2976,Z2976⟩⟩,⟨⟨(R u65 Z434 65),(R Z4100 u76 76),Z7128,(R u65 Z434 65)⟩,⟨(R u90 Z1319 90),Z5185,Z7732,(R u90 Z1319 90)⟩,⟨(R Z2344 u110 110),Z6026,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u63 Z3137 63),(R Z6612 u44 44),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z684,Z4366,(R Z7241 u104 104),Z684⟩,⟨Z1536,Z5439,Z1536,Z1536⟩,⟨(R u49 Z2547 49),(R Z6155 u110 110),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3267 63),Z6739,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u22 Z876 22),Z4710,(R Z7403 u88 88),(R u22 Z876 22)⟩,⟨(R Z1893 u38 38),Z5659,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2744 113),Z6292,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3543,(R (R Z6864 u44 44) u104 104),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3618,(R Z6903 u88 88),(R u1 Z18 1)⟩,⟨Z965,(R Z4925 u76 76),(R Z7448 u44 44),Z965⟩,⟨Z1977,Z5730,Z1977,Z1977⟩,⟨(R u127 Z2837 127),Z6342,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3829,Z7034,(R u65 Z225 65)⟩,⟨Z1142,Z5072,(R Z7565 u88 88),Z1142⟩,⟨(R Z2185 u110 110),Z5863,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3012,Z6527,Z3012,Z3012⟩⟩,⟨⟨(R u90 Z491 90),Z4164,Z7171,(R u90 Z491 90)⟩,⟨(R Z1366 u28 28),Z5244,(R Z7765 u110 110),(R Z1366 u28 28)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6068,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3200,(R Z6659 u110 110),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z728 15),Z4508,(R (R Z7273 u44 44) u104 104),(R u15 Z728 15)⟩,⟨(R Z1631 u28 28),Z5486,(R Z1631 u28 28),(R Z1631 u28 28)⟩,⟨(R u49 Z2598 49),Z6195,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3321,Z6776,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z35,Z3668,(R Z6932 u88 88),Z35⟩,⟨(R u92 Z998 92),(R Z4964 u76 76),(R Z7491 u88 88),(R u92 Z998 92)⟩,⟨(R u36 Z2036 36),Z5746,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2882,(R (R Z6375 u88 88) u104 104),Z2882,Z2882⟩⟩,⟨⟨(R u102 Z291 102),Z3864,Z7057,(R u102 Z291 102)⟩,⟨(R u22 Z1186 22),Z5131,Z7620,(R u22 Z1186 22)⟩,⟨Z2230,Z5942,Z2230,Z2230⟩,⟨Z3068,(R Z6556 u110 110),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z555 79),Z4212,(R Z7198 u110 110),(R u79 Z555 79)⟩,⟨Z1468,Z5266,(R (R Z7819 u104 104) u110 110),Z1468⟩,⟨(R u49 Z2509 49),Z6099,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3234 63),(R Z6686 u44 44),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4546,Z7292,(R u79 Z750 79)⟩,⟨(R Z1762 u100 100),Z5504,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u36 Z2664 36),(R Z6218 u110 110),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3434,(R (R Z6801 u44 44) u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3724,(R (R Z6954 u44 44) u88 88),(R u65 Z67 65)⟩,⟨Z1064,(R Z5029 u76 76),(R (R Z7524 u88 88) u104 104),Z1064⟩,⟨Z2119,Z5826,Z2119,Z2119⟩,⟨(R u49 Z2932 49),(R Z6399 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u72 Z380 72),Z3915,(R Z7092 u88 88),(R u72 Z380 72)⟩,⟨(R u90 Z1265 90),Z5169,Z7710,(R u90 Z1265 90)⟩,⟨Z2295,Z5995,Z2295,Z2295⟩,⟨(R u92 Z3112 92),(R Z6587 u110 110),(R u92 Z3112 92),(R u92 Z3112 92)⟩⟩,⟨⟨(R u79 Z645 79),Z4338,Z7217,(R u79 Z645 79)⟩,⟨Z1504,Z5303,(R (R Z7843 u44 44) u110 110),Z1504⟩,⟨(R u113 Z2535 113),Z6135,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3255 127),Z6711,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z788 79),Z4662,Z7361,(R u79 Z788 79)⟩,⟨(R u36 Z1828 36),Z5628,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R Z2698 u100 100),Z6250,(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3496,Z6837,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3761,Z6990,(R u65 Z130 65)⟩,⟨(R u22 Z1086 22),(R Z5049 u76 76),(R (R (R Z7547 u44 44) u88 88) u104 104),(R u22 Z1086 22)⟩,⟨Z2153,Z5844,Z2153,Z2153⟩,⟨(R Z2989 u26 26),Z6444,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4110 u76 76),Z7134,(R u65 Z446 65)⟩,⟨(R u90 Z1324 90),Z5189,Z7738,(R u90 Z1324 90)⟩,⟨Z2351,Z6034,Z2351,Z2351⟩,⟨(R u127 Z3152 127),Z6623,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z691,Z4452,Z7245,Z691⟩,⟨(R u90 Z1545 90),Z5443,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2551 49),Z6160,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3271 63),Z6748,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u90 Z905 90),Z4718,(R Z7408 u88 88),(R u90 Z905 90)⟩,⟨(R u102 Z1899 102),Z5680,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u22 Z2762 22),Z6306,(R u22 Z2762 22),(R u22 Z2762 22)⟩,⟨Z3560,Z6873,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3633,Z6908,(R u65 Z22 65)⟩,⟨Z970,(R Z4933 u76 76),Z7458,Z970⟩,⟨Z1990,Z5734,Z1990,Z1990⟩,⟨(R u127 Z2847 127),(R Z6350 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3842,(R Z7039 u88 88),(R u65 Z237 65)⟩,⟨Z1155,Z5094,(R Z7584 u110 110),Z1155⟩,⟨Z2203,Z5868,Z2203,Z2203⟩,⟨(R u63 Z3024 63),Z6536,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z503,Z4174,Z7177,Z503⟩,⟨Z1393,Z5250,(R (R Z7777 u44 44) u104 104),Z1393⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6080,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3212,Z6667,Z3212,Z3212⟩⟩,⟨⟨(R u15 Z734 15),Z4526,(R Z7277 u104 104),(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5491,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2623 113),Z6200,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3326,Z6783,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3686,(R Z6939 u104 104),(R u1 Z39 1)⟩,⟨(R u92 Z1005 92),(R Z4988 u76 76),(R Z7498 u88 88),(R u92 Z1005 92)⟩,⟨Z2083,Z5750,Z2083,Z2083⟩,⟨Z2886,(R (R Z6382 u44 44) u88 88),Z2886,Z2886⟩⟩,⟨⟨(R u15 Z317 15),Z3874,(R Z7068 u88 88),(R u15 Z317 15)⟩,⟨(R u22 Z1193 22),Z5137,Z7630,(R u22 Z1193 22)⟩,⟨Z2240,Z5958,Z2240,Z2240⟩,⟨(R Z3093 u28 28),Z6563,(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R Z586 u28 28),Z4243,(R Z7202 u88 88),(R Z586 u28 28)⟩,⟨Z1481,Z5288,(R (R Z7825 u44 44) u104 104),Z1481⟩,⟨(R u49 Z2518 49),Z6104,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3239 63),(R Z6692 u110 110),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4551,(R Z7311 u88 88),(R u79 Z754 79)⟩,⟨Z1809,Z5508,Z1809,Z1809⟩,⟨Z2669,Z6223,Z2669,Z2669⟩,⟨Z3454,(R Z6805 u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z88,Z3738,(R Z6958 u88 88),Z88⟩,⟨(R Z1072 u86 86),(R Z5033 u76 76),(R Z7528 u88 88),(R Z1072 u86 86)⟩,⟨Z2130,Z5830,Z2130,Z2130⟩,⟨(R u113 Z2947 113),Z6412,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R Z4064 u76 76),Z7118,(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1273,Z5174,(R Z7716 u104 104),Z1273⟩,⟨Z2318,Z6007,Z2318,Z2318⟩,⟨(R u92 Z3116 92),Z6595,(R u92 Z3116 92),(R u92 Z3116 92)⟩⟩,⟨⟨(R u79 Z656 79),Z4352,(R Z7222 u44 44),(R u79 Z656 79)⟩,⟨(R u22 Z1514 22),Z5307,(R Z7849 u110 110),(R u22 Z1514 22)⟩,⟨(R u113 Z2539 113),(R Z6142 u104 104),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3259 127),(R Z6717 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4691,(R Z7381 u104 104),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u36 Z1837 36),Z5640,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u49 Z2707 49),Z6264,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3503,(R Z6844 u110 110),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3765,Z6999,(R u36 Z150 36)⟩,⟨(R u22 Z1090 22),(R Z5054 u76 76),(R (R Z7551 u88 88) u104 104),(R u22 Z1090 22)⟩,⟨Z2164,Z5848,Z2164,Z2164⟩,⟨(R u90 Z2995 90),Z6495,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4120 u76 76),(R (R Z7153 u44 44) u104 104),(R u65 Z452 65)⟩,⟨(R u92 (R u90 Z1328 90) 92),Z5211,(R Z7751 u104 104),(R u92 (R u90 Z1328 90) 92)⟩,⟨Z2358,Z6040,Z2358,Z2358⟩,⟨(R u127 Z3163 127),(R Z6630 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z695,Z4460,(R Z7250 u104 104),Z695⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5452,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2571 113),Z6167,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3291 127),Z6754,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z925,Z4728,Z7434,Z925⟩,⟨(R u102 Z1906 102),Z5689,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u102 Z2782 102),Z6314,(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3577,(R Z6878 u110 110),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3641,(R Z6912 u44 44),(R u65 Z26 65)⟩,⟨Z976,(R Z4953 u76 76),(R Z7472 u104 104),Z976⟩,⟨Z2016,Z5738,Z2016,Z2016⟩,⟨Z2855,(R Z6360 u88 88),Z2855,Z2855⟩⟩,⟨⟨(R u22 Z264 22),Z3849,(R Z7046 u104 104),(R u22 Z264 22)⟩,⟨Z1174,Z5100,Z7594,Z1174⟩,⟨(R Z2214 u44 44),Z5890,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3049 127),Z6546,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z512,Z4182,Z7186,Z512⟩,⟨(R u92 (R u90 Z1431 90) 92),Z5255,Z7785,(R u92 (R u90 Z1431 90) 92)⟩,⟨(R Z2476 u44 44),(R Z6087 u110 110),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R Z3224 u110 110),(R (R Z6674 u44 44) u110 110),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u79 Z742 79),Z4534,(R (R Z7283 u44 44) u110 110),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5495,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2634 113),(R Z6206 u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3380,Z6790,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3699,Z6945,(R u1 Z43 1)⟩,⟨Z1012,(R Z5004 u76 76),(R (R Z7515 u88 88) u104 104),Z1012⟩,⟨Z2107,Z5818,Z2107,Z2107⟩,⟨(R (R Z2908 u88 88) u104 104),(R (R Z6387 u88 88) u110 110),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),Z3878,(R Z7082 u88 88),(R u79 (R u72 Z331 72) 79)⟩,⟨(R Z1207 u8 8),Z5143,(R Z7693 u110 110),(R Z1207 u8 8)⟩,⟨Z2274,Z5963,Z2274,Z2274⟩,⟨(R (R Z3097 u28 28) u44 44),Z6568,(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4250,(R Z7207 u88 88),(R (R Z590 u28 28) u44 44)⟩,⟨Z1494,Z5293,(R Z7830 u104 104),Z1494⟩,⟨(R u113 Z2527 113),(R Z6116 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3247 63),(R Z6699 u110 110),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z759 15),Z4638,(R Z7318 u88 88),(R u15 Z759 15)⟩,⟨(R Z1814 u100 100),Z5600,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2684,Z6228,Z2684,Z2684⟩,⟨Z3463,Z6815,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3743,Z6982,(R u65 Z115 65)⟩,⟨(R u22 Z1078 22),(R Z5038 u76 76),(R Z7533 u88 88),(R u22 Z1078 22)⟩,⟨Z2135,Z5834,Z2135,Z2135⟩,⟨(R u113 Z2956 113),(R Z6422 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z406,(R Z4080 u76 76),Z7122,Z406⟩,⟨(R u92 (R u90 Z1315 90) 92),Z5179,(R Z7725 u44 44),(R u92 (R u90 Z1315 90) 92)⟩,⟨Z2339,(R Z6015 u110 110),Z2339,Z2339⟩,⟨(R u63 Z3125 63),(R Z6604 u104 104),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4358,Z7226,(R u79 Z660 79)⟩,⟨(R u90 Z1527 90),Z5311,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2543 49),(R Z6150 u44 44),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3263 127),Z6729,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4698,Z7395,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1871,Z5650,Z1871,Z1871⟩,⟨(R u113 Z2732 113),(R Z6280 u110 110),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3538,(R Z6849 u104 104),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3774,(R Z7019 u104 104),(R u72 Z179 72)⟩,⟨(R u22 Z1094 22),Z5061,(R (R (R Z7557 u44 44) u88 88) u110 110),(R u22 Z1094 22)⟩,⟨Z2171,Z5853,Z2171,Z2171⟩,⟨Z3002,(R Z6508 u104 104),Z3002,Z3002⟩⟩,⟨⟨Z463,Z4132,(R Z7158 u44 44),Z463⟩,⟨(R u90 Z1332 90),Z5218,(R Z7755 u110 110),(R u90 Z1332 90)⟩,⟨Z2367,(R Z6046 u88 88),Z2367,Z2367⟩,⟨Z3175,(R (R Z6640 u104 104) u110 110),Z3175,Z3175⟩⟩,⟨⟨Z718,Z4472,Z7255,Z718⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5459,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2575 113),Z6174,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3295 127),(R Z6759 u44 44),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z940,(R Z4906 u76 76),Z7438,Z940⟩,⟨(R u102 Z1960 102),Z5698,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u102 Z2793 102),(R Z6330 u44 44),(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3593,Z6884,Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3615,Z6899,(R u1 Z12 1)⟩,⟨Z960,(R Z4918 u76 76),Z7443,Z960⟩,⟨(R (R (R u102 Z1974 102) u104 104) u110 110),Z5727,(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R (R u102 Z1974 102) u104 104) u110 110)⟩,⟨(R u63 Z2815 63),Z6338,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z207 1),Z3823,(R Z7028 u44 44),(R u1 Z207 1)⟩,⟨Z1129,Z5069,(R (R Z7562 u88 88) u110 110),Z1129⟩,⟨Z2182,Z5858,Z2182,Z2182⟩,⟨(R u90 Z3009 90),Z6523,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R Z483 u26 26),Z4146,(R Z7166 u44 44),(R Z483 u26 26)⟩,⟨Z1356,Z5236,(R Z7761 u44 44),Z1356⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6063,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3197,(R Z6654 u44 44),Z3197,Z3197⟩⟩,⟨⟨(R Z723 u110 110),Z4502,Z7263,(R Z723 u110 110)⟩,⟨(R Z1628 u28 28),Z5481,(R Z1628 u28 28),(R Z1628 u28 28)⟩,⟨(R u49 Z2595 49),Z6184,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3300 127),(R Z6765 u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3663,Z6921,(R u65 Z31 65)⟩,⟨Z986,(R Z4960 u76 76),Z7486,Z986⟩,⟨(R Z2028 u104 104),Z5743,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2878,(R Z6368 u88 88),Z2878,Z2878⟩⟩,⟨⟨(R u72 Z284 72),Z3861,Z7051,(R u72 Z284 72)⟩,⟨Z1181,Z5126,(R (R Z7614 u104 104) u110 110),Z1181⟩,⟨Z2224,Z5922,Z2224,Z2224⟩,⟨(R u127 Z3061 127),(R Z6553 u110 110),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4206,Z7194,(R u15 Z531 15)⟩,⟨Z1447,Z5263,(R (R Z7799 u104 104) u110 110),Z1447⟩,⟨(R (R Z2502 u104 104) u110 110),Z6095,(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,⟨(R Z3229 u110 110),(R Z6682 u44 44),(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨(R u79 Z747 79),Z4542,(R Z7288 u110 110),(R u79 Z747 79)⟩,⟨(R Z1737 u38 38),Z5501,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u36 Z2655 36),(R Z6214 u44 44),(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3420,(R Z6797 u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3716,(R Z6951 u88 88),(R u65 Z64 65)⟩,⟨(R u22 Z1031 22),(R Z5009 u76 76),(R Z7520 u88 88),(R u22 Z1031 22)⟩,⟨Z2113,Z5823,Z2113,Z2113⟩,⟨(R u49 Z2920 49),(R Z6395 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3883,(R Z7089 u88 88),(R u79 Z343 79)⟩,⟨(R Z1259 u26 26),Z5165,Z7702,(R Z1259 u26 26)⟩,⟨(R (R Z2292 u76 76) u100 100),Z5978,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3109,Z6580,Z3109,Z3109⟩⟩,⟨⟨(R u15 Z622 15),Z4324,(R Z7212 u88 88),(R u15 Z622 15)⟩,⟨Z1500,Z5298,(R Z7839 u110 110),Z1500⟩,⟨(R u113 Z2532 113),Z6130,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3252 127),Z6706,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4658,Z7351,(R u15 Z768 15)⟩,⟨(R u36 Z1822 36),Z5605,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2695,(R Z6238 u88 88),Z2695,Z2695⟩,⟨Z3491,(R Z6832 u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3758,(R Z6987 u44 44),(R u65 Z127 65)⟩,⟨(R u22 Z1083 22),(R Z5044 u76 76),(R (R Z7539 u88 88) u104 104),(R u22 Z1083 22)⟩,⟨Z2144,Z5839,Z2144,Z2144⟩,⟨Z2977,Z6438,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z437 65),(R Z4104 u76 76),(R Z7130 u104 104),(R u65 Z437 65)⟩,⟨(R u90 Z1320 90),Z5186,(R Z7734 u104 104),(R u90 Z1320 90)⟩,⟨(R Z2345 u110 110),Z6027,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u63 Z3139 63),(R Z6615 u110 110),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z688,Z4368,Z7242,Z688⟩,⟨(R u90 Z1538 90),Z5440,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2548 49),(R Z6156 u110 110),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3268 63),(R Z6741 u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u22 Z877 22),Z4712,(R (R Z7404 u88 88) u104 104),(R u22 Z877 22)⟩,⟨(R Z1894 u38 38),Z5660,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2745 113),(R Z6294 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3547,(R Z6866 u104 104),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3619,Z6904,(R u65 Z19 65)⟩,⟨Z966,(R Z4926 u76 76),Z7450,Z966⟩,⟨Z1978,Z5731,Z1978,Z1978⟩,⟨(R u127 Z2840 127),Z6344,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3830,Z7035,(R u65 Z226 65)⟩,⟨Z1150,Z5089,(R Z7566 u88 88),Z1150⟩,⟨(R Z2187 u110 110),Z5864,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3018,Z6528,Z3018,Z3018⟩⟩,⟨⟨Z492,Z4168,Z7172,Z492⟩,⟨(R u92 Z1369 92),Z5245,Z7766,(R u92 Z1369 92)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6071,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3201,Z6662,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z730 15),Z4510,(R (R Z7274 u104 104) u110 110),(R u15 Z730 15)⟩,⟨(R u92 Z1644 92),Z5487,(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R u49 Z2610 49),Z6196,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3323,Z6777,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3670,Z6935,(R u1 Z36 1)⟩,⟨Z999,(R Z4965 u76 76),(R (R Z7494 u88 88) u104 104),Z999⟩,⟨Z2038,Z5747,Z2038,Z2038⟩,⟨Z2883,(R (R Z6376 u88 88) u104 104),Z2883,Z2883⟩⟩,⟨⟨Z300,Z3866,Z7058,Z300⟩,⟨Z1187,Z5134,Z7621,Z1187⟩,⟨Z2236,Z5943,Z2236,Z2236⟩,⟨Z3071,Z6559,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z556 79),Z4236,Z7199,(R u79 Z556 79)⟩,⟨Z1470,Z5267,(R Z7820 u104 104),Z1470⟩,⟨(R u49 Z2510 49),Z6100,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3235 63),(R Z6687 u44 44),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4548,(R Z7293 u88 88),(R u79 Z751 79)⟩,⟨Z1765,Z5505,Z1765,Z1765⟩,⟨Z2665,(R Z6219 u110 110),Z2665,Z2665⟩,⟨Z3437,(R (R Z6802 u88 88) u110 110),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3733,(R (R Z6955 u88 88) u110 110),(R u65 Z68 65)⟩,⟨Z1069,(R Z5030 u76 76),(R Z7525 u88 88),Z1069⟩,⟨Z2121,Z5827,Z2121,Z2121⟩,⟨(R u113 Z2940 113),(R Z6400 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u72 Z390 72),(R Z4050 u76 76),(R Z7093 u88 88),(R u72 Z390 72)⟩,⟨(R u90 Z1267 90),Z5170,(R (R Z7713 u44 44) u104 104),(R u90 Z1267 90)⟩,⟨Z2300,Z5996,Z2300,Z2300⟩,⟨(R u92 Z3113 92),(R Z6588 u110 110),(R u92 Z3113 92),(R u92 Z3113 92)⟩⟩,⟨⟨(R u79 Z646 79),Z4342,Z7219,(R u79 Z646 79)⟩,⟨(R u22 Z1508 22),Z5304,(R (R Z7845 u44 44) u110 110),(R u22 Z1508 22)⟩,⟨(R u113 Z2536 113),Z6136,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3256 127),Z6712,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 (R u72 Z792 72) 79),Z4676,(R Z7363 u104 104),(R u79 (R u72 Z792 72) 79)⟩,⟨(R u36 Z1830 36),Z5629,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R Z2699 u100 100),Z6252,(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3498,Z6839,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z139,Z3762,Z6991,Z139⟩,⟨(R u22 Z1087 22),(R Z5050 u76 76),(R (R (R Z7548 u88 88) u104 104) u110 110),(R u22 Z1087 22)⟩,⟨Z2154,Z5845,Z2154,Z2154⟩,⟨(R Z2990 u26 26),Z6446,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4112 u76 76),(R Z7138 u104 104),(R u65 Z447 65)⟩,⟨(R u92 (R u90 Z1325 90) 92),Z5190,Z7739,(R u92 (R u90 Z1325 90) 92)⟩,⟨Z2352,Z6035,Z2352,Z2352⟩,⟨(R u127 Z3153 127),Z6624,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z692,Z4454,Z7246,Z692⟩,⟨(R Z1550 u86 86),Z5446,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2568 113),Z6163,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3272 63),Z6749,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z913 u86 86),Z4720,(R Z7409 u88 88),(R Z913 u86 86)⟩,⟨(R u102 Z1900 102),Z5681,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u22 Z2768 22),Z6310,(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3561,(R (R Z6874 u44 44) u110 110),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3635,Z6909,(R u65 Z23 65)⟩,⟨Z971,(R Z4934 u76 76),Z7459,Z971⟩,⟨Z2001,Z5735,Z2001,Z2001⟩,⟨(R u127 Z2849 127),(R Z6352 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3845,Z7040,(R u65 Z239 65)⟩,⟨Z1167,Z5095,Z7585,Z1167⟩,⟨Z2204,Z5869,Z2204,Z2204⟩,⟨(R u63 Z3025 63),Z6539,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u90 Z504 90),Z4176,(R Z7181 u104 104),(R u90 Z504 90)⟩,⟨(R u92 (R u90 Z1421 90) 92),Z5251,(R (R Z7778 u104 104) u110 110),(R u92 (R u90 Z1421 90) 92)⟩,⟨Z2454,(R Z6082 u44 44),Z2454,Z2454⟩,⟨Z3214,Z6668,Z3214,Z3214⟩⟩,⟨⟨(R u15 Z735 15),Z4528,(R Z7279 u110 110),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5492,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2624 113),Z6202,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3327,Z6784,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3690,(R Z6941 u44 44),(R u1 Z40 1)⟩,⟨Z1006,(R Z4991 u76 76),(R Z7499 u88 88),Z1006⟩,⟨Z2084,Z5751,Z2084,Z2084⟩,⟨Z2896,(R (R Z6383 u44 44) u88 88),Z2896,Z2896⟩⟩,⟨⟨(R u15 Z318 15),Z3875,(R Z7077 u44 44),(R u15 Z318 15)⟩,⟨(R u22 Z1195 22),Z5140,Z7632,(R u22 Z1195 22)⟩,⟨Z2241,Z5959,Z2241,Z2241⟩,⟨(R (R Z3094 u28 28) u44 44),Z6564,(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨(R Z587 u44 44),Z4244,(R Z7204 u88 88),(R Z587 u44 44)⟩,⟨Z1482,Z5289,(R (R Z7827 u104 104) u110 110),Z1482⟩,⟨(R u49 Z2524 49),Z6110,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3241 63),(R Z6695 u110 110),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4552,(R (R Z7313 u88 88) u104 104),(R u79 Z755 79)⟩,⟨Z1811,Z5587,Z1811,Z1811⟩,⟨Z2678,Z6224,Z2678,Z2678⟩,⟨Z3456,Z6808,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3739,(R Z6966 u44 44),(R u1 Z91 1)⟩,⟨(R Z1074 u86 86),(R Z5034 u76 76),(R Z7529 u88 88),(R Z1074 u86 86)⟩,⟨Z2131,Z5831,Z2131,Z2131⟩,⟨(R u113 Z2952 113),Z6414,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u88 88) u104 104),(R Z4072 u76 76),Z7119,(R (R (R u72 Z403 72) u88 88) u104 104)⟩,⟨Z1274,Z5175,(R Z7717 u104 104),Z1274⟩,⟨Z2319,Z6008,Z2319,Z2319⟩,⟨(R u92 Z3117 92),Z6596,(R u92 Z3117 92),(R u92 Z3117 92)⟩⟩,⟨⟨(R u79 Z657 79),Z4354,(R Z7223 u110 110),(R u79 Z657 79)⟩,⟨(R u22 Z1515 22),Z5308,(R Z7851 u110 110),(R u22 Z1515 22)⟩,⟨(R u113 Z2540 113),(R Z6144 u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3260 127),Z6720,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4692,Z7387,(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R u36 Z1840 36) u44 44),Z5643,(R (R u36 Z1840 36) u44 44),(R (R u36 Z1840 36) u44 44)⟩,⟨(R u49 Z2719 49),(R Z6268 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3510,Z6845,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3769,(R Z7004 u44 44),(R u36 Z156 36)⟩,⟨(R u22 Z1091 22),(R Z5055 u76 76),(R (R Z7553 u88 88) u110 110),(R u22 Z1091 22)⟩,⟨Z2165,Z5849,Z2165,Z2165⟩,⟨Z2997,Z6496,Z2997,Z2997⟩⟩,⟨⟨Z455,Z4122,(R (R Z7154 u104 104) u110 110),Z455⟩,⟨(R u92 (R u90 Z1329 90) 92),Z5214,(R Z7752 u104 104),(R u92 (R u90 Z1329 90) 92)⟩,⟨Z2360,Z6042,Z2360,Z2360⟩,⟨(R u127 Z3164 127),(R Z6632 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z696,Z4466,Z7251,Z696⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5456,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2572 113),Z6168,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3292 127),Z6755,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z926,Z4730,Z7435,Z926⟩,⟨Z1923,Z5690,Z1923,Z1923⟩,⟨(R u102 Z2787 102),Z6316,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3578,(R Z6879 u110 110),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3654,(R Z6913 u110 110),(R u65 Z27 65)⟩,⟨Z977,(R Z4954 u76 76),(R Z7481 u44 44),Z977⟩,⟨Z2022,Z5739,Z2022,Z2022⟩,⟨Z2859,(R Z6362 u88 88),Z2859,Z2859⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3854,Z7047,(R (R Z269 u8 8) u38 38)⟩,⟨(R Z1176 u88 88),Z5101,Z7595,(R Z1176 u88 88)⟩,⟨Z2217,(R Z5899 u88 88),Z2217,Z2217⟩,⟨(R u127 Z3050 127),Z6547,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4184,(R Z7188 u88 88),(R u15 Z513 15)⟩,⟨(R u92 (R u90 Z1433 90) 92),Z5256,(R (R Z7787 u44 44) u110 110),(R u92 (R u90 Z1433 90) 92)⟩,⟨(R Z2477 u44 44),(R Z6088 u110 110),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3225,(R (R Z6675 u44 44) u110 110),Z3225,Z3225⟩⟩,⟨⟨(R u79 Z743 79),Z4536,(R Z7284 u44 44),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5496,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2635 113),(R Z6208 u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3412,Z6791,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3701,(R Z6946 u88 88),(R u1 Z44 1)⟩,⟨(R u92 Z1016 92),(R Z5005 u76 76),(R Z7516 u88 88),(R u92 Z1016 92)⟩,⟨Z2108,Z5819,Z2108,Z2108⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R Z6388 u88 88) u110 110),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u79 (R u72 Z334 72) 79),Z3879,(R Z7084 u88 88),(R u79 (R u72 Z334 72) 79)⟩,⟨Z1235,Z5144,Z7694,Z1235⟩,⟨Z2280,Z5964,Z2280,Z2280⟩,⟨(R u92 Z3101 92),Z6571,(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4252,(R (R Z7208 u88 88) u104 104),(R (R Z591 u28 28) u44 44)⟩,⟨Z1495,Z5294,(R Z7831 u104 104),Z1495⟩,⟨(R u113 Z2528 113),Z6118,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3248 127),(R Z6700 u110 110),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4640,Z7321,(R u15 Z761 15)⟩,⟨(R Z1815 u100 100),Z5601,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2686,Z6230,Z2686,Z2686⟩,⟨Z3465,Z6816,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3745,Z6983,(R u65 Z116 65)⟩,⟨(R u22 Z1079 22),(R Z5039 u76 76),(R (R Z7534 u44 44) u88 88),(R u22 Z1079 22)⟩,⟨Z2136,Z5835,Z2136,Z2136⟩,⟨(R u113 Z2958 113),Z6426,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4090 u76 76),(R Z7124 u110 110),(R u1 Z414 1)⟩,⟨(R u92 (R u90 Z1316 90) 92),Z5182,(R Z7728 u110 110),(R u92 (R u90 Z1316 90) 92)⟩,⟨Z2340,(R Z6016 u110 110),Z2340,Z2340⟩,⟨(R u63 Z3126 63),Z6607,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z669,Z4360,Z7238,Z669⟩,⟨Z1530,Z5312,Z1530,Z1530⟩,⟨(R u49 Z2544 49),(R Z6151 u44 44),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3264,Z6731,Z3264,Z3264⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4702,(R Z7400 u88 88),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1885,Z5655,Z1885,Z1885⟩,⟨(R u113 Z2733 113),Z6284,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3539,(R Z6851 u44 44),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3793,(R Z7020 u104 104),(R (R Z191 u76 76) u100 100)⟩,⟨(R u22 Z1095 22),Z5062,(R (R Z7558 u44 44) u88 88),(R u22 Z1095 22)⟩,⟨Z2172,Z5854,Z2172,Z2172⟩,⟨(R u90 Z3004 90),Z6512,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z470,Z4138,(R Z7159 u110 110),Z470⟩,⟨(R u90 Z1333 90),Z5219,Z7756,(R u90 Z1333 90)⟩,⟨(R Z2369 u38 38),Z6050,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3177,(R Z6644 u104 104),Z3177,Z3177⟩⟩,⟨⟨(R Z719 u110 110),Z4492,Z7256,(R Z719 u110 110)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5460,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2576 113),Z6176,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u127 Z3296 127),(R Z6760 u110 110),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z941,(R Z4910 u76 76),(R Z7439 u44 44),Z941⟩,⟨(R u102 Z1969 102),Z5701,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u102 Z2796 102),(R Z6331 u44 44),(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3595,(R Z6887 u88 88),Z3595,Z3595⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37996 ok37996)
