import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
private def s26170 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178821) (lf 90117) (lf 90117)) (node (lf 100617059360903) (lf 7896134284241535614992) (lf 100617059360903) (lf 100617059360903)) (node (lf 120410416439435) (lf 8855446067257749012544) (lf 120410416439435) (lf 120410416439435)) (node (lf 15906726059) (lf 1062972120894373958) (lf 15906726059) (lf 15906726059))) (node (node (lf 5033271307) (lf 3506559) (lf 5033271307) (lf 5033271307)) (node (lf 7315267621) (lf 1116998268757737496) (lf 7315267621) (lf 7315267621)) (node (lf 64327135158293) (lf 105012487749640) (lf 64327135158293) (lf 64327135158293)) (node (lf 13724936103172250566740) (lf 8707529812508821061644) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 14161436819) (lf 819747502097350696) (lf 14161436819) (lf 14161436819)) (node (lf 16376070322) (lf 9298122869240100470812) (lf 16376070322) (lf 16376070322)) (node (lf 9224371956933029675210) (lf 1099000914557960212) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727329235005) (lf 8117513229723985657876) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 990878240020267148) (lf 1008922877850550356) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 516143) (lf 8855392014166615818286) (lf 516143) (lf 516143)) (node (lf 1990891) (lf 107764957872176) (lf 1990891) (lf 1990891)) (node (lf 3187075) (lf 882798990016872490) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597579) (lf 3162451) (lf 1597579) (lf 1597579)) (node (lf 57728185999399) (lf 864776894657298456) (lf 57728185999399) (lf 57728185999399)) (node (lf 14832672909) (lf 8855419053356566134862) (lf 14832672909) (lf 14832672909)) (node (lf 1135039063399416036) (lf 1062972122370768988) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 9731940491) (lf 1080953530431176720) (lf 9731940491) (lf 9731940491)) (node (lf 91277957943850287122137102) (lf 1080981565829988376) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 134704470319253) (lf 1098983321566609416) (lf 134704470319253) (lf 134704470319253)) (node (lf 8121147479) (lf 747674507178983436) (lf 8121147479) (lf 8121147479))) (node (node (lf 3691192343) (lf 864786796906020910) (lf 3691192343) (lf 3691192343)) (node (lf 9076653869361651925142) (lf 7822239234749645635624) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12839492374438441861204) (lf 107758515421220) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1139548161054703836) (lf 107756703318052) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1269911) (lf 1117015863829921888) (lf 1269911) (lf 1269911)) (node (lf 140750441922720) (lf 9298023804341949300790) (lf 140750441922720) (lf 140750441922720)) (node (lf 6778560549) (lf 134153237332016) (lf 6778560549) (lf 6778560549)) (node (lf 3277077) (lf 120952453562416) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221568645) (lf 3490145) (lf 13221568645) (lf 13221568645)) (node (lf 101166412513416) (lf 1116985074618007576) (lf 101166412513416) (lf 101166412513416)) (node (lf 16174932113) (lf 9298167936022699835476) (lf 16174932113) (lf 16174932113)) (node (lf 62129722695729) (lf 765686706262540296) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 11745222795) (lf 116561319460888) (lf 11745222795) (lf 11745222795)) (node (lf 35737416622097) (lf 8264898035527627112476) (lf 35737416622097) (lf 35737416622097)) (node (lf 999917328870719638) (lf 1004411577950584844) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 66528306077753) (lf 1062926485121531916) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3959660571) (lf 1135007172595253302) (lf 3959660571) (lf 3959660571)) (node (lf 16711622839) (lf 8265069178910537269288) (lf 16711622839) (lf 16711622839)) (node (lf 16980386013) (lf 129757338239012) (lf 16980386013) (lf 16980386013)) (node (lf 2056415) (lf 129749620326436) (lf 2056415) (lf 2056415))) (node (node (lf 6509830169) (lf 1008885487810838544) (lf 6509830169) (lf 6509830169)) (node (lf 5839118407) (lf 7822284280641524072506) (lf 5839118407) (lf 5839118407)) (node (lf 16040911015) (lf 111057050353724) (lf 16040911015) (lf 16040911015)) (node (lf 3309861) (lf 1098993765584617520) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13356032135) (lf 3178869) (lf 13356032135) (lf 13356032135)) (node (lf 1053944579064422562) (lf 1008906378532012056) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 133605361377491) (lf 9298276029010826690656) (lf 133605361377491) (lf 133605361377491)) (node (lf 8255332403) (lf 74770817613832) (lf 8255332403) (lf 8255332403))) (node (node (lf 9731940489) (lf 819744752848519196) (lf 9731940489) (lf 9731940489)) (node (lf 11289920813158002606098) (lf 7600923335263932383260) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 6510256153) (lf 81370236289044) (lf 6510256153) (lf 6510256153)) (node (lf 8389615731) (lf 81367081975828) (lf 8389615731) (lf 8389615731))) (node (node (lf 51131384569877) (lf 981891934036115520) (lf 51131384569877) (lf 51131384569877)) (node (lf 1126004372998078618) (lf 9150666016837537234984) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1843297) (lf 882798991828877354) (lf 1843297) (lf 1843297)) (node (lf 8658034753) (lf 1044926379994775590) (lf 8658034753) (lf 8658034753))) (node (node (lf 1466531) (lf 7084333429808762830864) (lf 1466531) (lf 1466531)) (node (lf 860229) (lf 9298167921729048674362) (lf 860229) (lf 860229)) (node (lf 136905372803241) (lf 1004423676336767044) (lf 136905372803241) (lf 136905372803241)) (node (lf 3473719) (lf 1062960569982206012) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342661) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486285992611741450374) (lf 8855391997673941401616) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1941707) (lf 9298239982621621616704) (lf 1941707) (lf 1941707)) (node (lf 16846250155) (lf 1044957722653294666) (lf 16846250155) (lf 16846250155))) (node (node (lf 10403029131) (lf 107212047581200) (lf 10403029131) (lf 10403029131)) (node (lf 4093943821) (lf 981897974504865816) (lf 4093943821) (lf 4093943821)) (node (lf 7852433477) (lf 1004410478170505224) (lf 7852433477) (lf 7852433477)) (node (lf 16980549875) (lf 801717702841630732) (lf 16980549875) (lf 16980549875))) (node (node (lf 10182981044251920580612) (lf 927848736896958504) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1499191) (lf 9150593952646429409308) (lf 1499191) (lf 1499191)) (node (lf 9224371956382669815962) (lf 105014769303588) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672121417788) (lf 91263491948580) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 778273) (lf 1008923977362178134) (lf 778273) (lf 778273)) (node (lf 1564847) (lf 8855446057362144362542) (lf 1564847) (lf 1564847)) (node (lf 1990819) (lf 108858027065392) (lf 1990819) (lf 1990819)) (node (lf 3318163) (lf 8707755008982864412714) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1089541) (lf 3391835) (lf 1089541) (lf 1089541)) (node (lf 57727649128485) (lf 981870486713761816) (lf 57727649128485) (lf 57727649128485)) (node (lf 12322920488879339946054) (lf 9298167932724164952142) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7449731119) (lf 1099005867393450088) (lf 7449731119) (lf 7449731119))) (node (node (lf 10537279629) (lf 1134996725959720976) (lf 10537279629) (lf 10537279629)) (node (lf 855780147877691534) (lf 1117012562409111576) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134704470204565) (lf 122604942032908) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712130775) (lf 6789167508031340363788) (lf 16712130775) (lf 16712130775))) (node (node (lf 12282159239) (lf 1080971124630487086) (lf 12282159239) (lf 12282159239)) (node (lf 35737953558569) (lf 9297978760649094119464) (lf 35737953558569) (lf 35737953558569)) (node (lf 123709890978005) (lf 122608834625572) (lf 123709890978005) (lf 123709890978005)) (node (lf 1056863) (lf 120952453464100) (lf 1056863) (lf 1056863))) (node (node (lf 1237135) (lf 1135030264486920288) (lf 1237135) (lf 1237135)) (node (lf 614467) (lf 9150512902146787754038) (lf 614467) (lf 614467)) (node (lf 16443613413) (lf 882803389875388466) (lf 16443613413) (lf 16443613413)) (node (lf 3375389) (lf 891820483057057840) (lf 3375389) (lf 3375389)))) (node (node (node (lf 882786900221427845) (lf 3260771) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1044936279962468488) (lf 954858784151683096) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 16175079569) (lf 9150566962934502342742) (lf 16175079569) (lf 16175079569)) (node (lf 13577380161132323209264) (lf 1044909887320260616) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 13892968591) (lf 123156241842200) (lf 13892968591) (lf 13892968591)) (node (lf 3288670225) (lf 8264925057125391384604) (lf 3288670225) (lf 3288670225)) (node (lf 6510272597) (lf 1004423672578670604) (lf 6510272597) (lf 6510272597)) (node (lf 136905775456441) (lf 8707691942095406694412) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10537361547) (lf 927843788759089210) (lf 10537361547) (lf 10537361547)) (node (lf 16711688377) (lf 8265096200508301541416) (lf 16711688377) (lf 16711688377)) (node (lf 14832803997) (lf 105014500917286) (lf 14832803997) (lf 14832803997)) (node (lf 2023615) (lf 945864778902454308) (lf 2023615) (lf 2023615))) (node (node (lf 10805813393) (lf 6198808649475800924176) (lf 10805813393) (lf 10805813393)) (node (lf 118211393151111) (lf 7896134307331279798330) (lf 118211393151111) (lf 118211393151111)) (node (lf 9076870068535266164902) (lf 122610311200828) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3309863) (lf 1062977062656868400) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2751602697) (lf 3449251) (lf 2751602697) (lf 2751602697)) (node (lf 3288686629) (lf 864793387331960856) (lf 3288686629) (lf 3288686629)) (node (lf 8929206032956583854226) (lf 1004379691844468744) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16443662547) (lf 1044909887320358920) (lf 16443662547) (lf 16443662547))) (node (node (lf 1204243) (lf 878307490923020316) (lf 1204243) (lf 1204243)) (node (lf 16308953267) (lf 9150449837458353291292) (lf 16308953267) (lf 16308953267)) (node (lf 991329) (lf 891794096455729172) (lf 991329) (lf 991329)) (node (lf 16980599027) (lf 81367887380500) (lf 16980599027) (lf 16980599027))) (node (node (lf 85837127663781805736280076) (lf 1080971125838446656) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 35738222026781) (lf 7822239238048180518958) (lf 35738222026781) (lf 35738222026781)) (node (lf 876645) (lf 1004411579963850794) (lf 876645) (lf 876645)) (node (lf 17249050873) (lf 1044926379994873894) (lf 17249050873) (lf 17249050873))) (node (node (lf 1368103) (lf 9150368766067990708240) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 8265069192104676802624) (lf 1663051) (lf 1663051)) (node (lf 1117020816129425576) (lf 1062972120760156228) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3440955) (lf 8707755023276515573828) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1335429) (lf 3195211) (lf 1335429) (lf 1335429)) (node (lf 26940786663461) (lf 8855446040869469945872) (lf 26940786663461) (lf 26940786663461)) (node (lf 15906463885) (lf 8265096221399022469198) (lf 15906463885) (lf 15906463885)) (node (lf 8389533805) (lf 1004423677276291154) (lf 8389533805) (lf 8389533805))) (node (node (lf 13624500363) (lf 783715955024183312) (lf 13624500363) (lf 13624500363)) (node (lf 11068532865974057386020) (lf 963886874261880856) (lf 11068532865974057386020) (lf 11068532865974057386020)) (node (lf 51132995510293) (lf 1004413776705437704) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980582645) (lf 891789696731217932) (lf 16980582645) (lf 16980582645))) (node (node (lf 117108525670547) (lf 1008913530189774888) (lf 117108525670547) (lf 117108525670547)) (node (lf 93696104730989123407855654) (lf 7084333443002902364200) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332555816989) (lf 14965669924) (lf 53332555816989) (lf 53332555816989)) (node (lf 139105067180253) (lf 828755793682972708) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 516111) (lf 1135024762163740739) (lf 516111) (lf 516111)) (node (lf 96718788228421268288241712) (lf 9298276001523035996206) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7852597349) (lf 120952655151152) (lf 7852597349) (lf 7852597349)) (node (lf 3244301) (lf 1062947375842476080) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1409392645) (lf 3178845) (lf 1409392645) (lf 1409392645)) (node (lf 31339370061833) (lf 1134992876326060056) (lf 31339370061833) (lf 31339370061833)) (node (lf 16040714439) (lf 8265105231896812109908) (lf 16040714439) (lf 16040714439)) (node (lf 16175194287) (lf 630578717843881992) (lf 16175194287) (lf 16175194287))) (node (node (lf 3154255887) (lf 95668450738200) (lf 3154255887) (lf 3154255887)) (node (lf 8781505959233624260750) (lf 1135030259721961496) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1098995421161226388) (lf 765688908842614796) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577781975) (lf 828739301008605196) (lf 16577781975) (lf 16577781975))) (node (node (lf 13745439023113) (lf 864791194952532022) (lf 13745439023113) (lf 13745439023113)) (node (lf 66524279136297) (lf 7896071247040891846696) (lf 66524279136297) (lf 66524279136297)) (node (lf 14832853205) (lf 115455096930340) (lf 14832853205) (lf 14832853205)) (node (lf 115457138689183988937637950) (lf 1062947375842476068) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1826959) (lf 1135043456478969976) (lf 1826959) (lf 1826959)) (node (lf 1663171) (lf 9150539923744552026166) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 1062972119552196658) (lf 1892455) (lf 1892455)) (node (lf 3522845) (lf 1062957271447273520) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9597689991) (lf 3260781) (lf 9597689991) (lf 9597689991)) (node (lf 7181033515) (lf 1116988373152940056) (lf 7181033515) (lf 7181033515)) (node (lf 63228026216531) (lf 9298167937122211463254) (lf 63228026216531) (lf 63228026216531)) (node (lf 16175194345) (lf 6567788562548890320904) (lf 16175194345) (lf 16175194345))) (node (node (lf 10035172900632860393480) (lf 136350381572120) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 7583703057) (lf 7822239228152575868956) (lf 7583703057) (lf 7583703057)) (node (lf 794711) (lf 1062972117002059788) (lf 794711) (lf 794711)) (node (lf 141303956185273) (lf 1062926485121630220) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14698111123) (lf 1080966176089964602) (lf 14698111123) (lf 14698111123)) (node (lf 1531963) (lf 8855401018067335692328) (lf 1531963) (lf 1531963)) (node (lf 794719) (lf 1044957720237375526) (lf 794719) (lf 794719)) (node (lf 9445859000902036996286) (lf 1062970465587003428) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 15101075617) (lf 7084306408210998558736) (lf 15101075617) (lf 15101075617)) (node (lf 1035945575395639430) (lf 8265096210403906191418) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584161833) (lf 134155384815676) (lf 7584161833) (lf 7584161833)) (node (lf 3408175) (lf 882806686598266936) (lf 3408175) (lf 3408175)))) (node (node (node (lf 92918464454789) (lf 3391869) (lf 92918464454789) (lf 92918464454789)) (node (lf 4093992997) (lf 1116994970222805016) (lf 4093992997) (lf 4093992997)) (node (lf 5704933445) (lf 105012487553032) (lf 5704933445) (lf 5704933445)) (node (lf 16846315731) (lf 8560117987306438590472) (lf 16846315731) (lf 16846315731))) (node (node (lf 10134659219) (lf 1008913529384468508) (lf 10134659219) (lf 10134659219)) (node (lf 133603213631667) (lf 8265069172313467502620) (lf 133603213631667) (lf 133603213631667)) (node (lf 1794139) (lf 945837291984273428) (lf 1794139) (lf 1794139)) (node (lf 16846315739) (lf 990873288056373268) (lf 16846315739) (lf 16846315739))) (node (node (lf 121506572230805) (lf 1135014321366990912) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723570860061) (lf 8264979110216524578862) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925349) (lf 1044940128319766570) (lf 1925349) (lf 1925349)) (node (lf 17249018097) (lf 93462515286058) (lf 17249018097) (lf 17249018097))) (node (node (lf 56628540203047) (lf 9150404794865009737744) (lf 56628540203047) (lf 56628540203047)) (node (lf 12175328513094792527882) (lf 8043735284817523802176) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7315742795) (lf 945864786217418822) (lf 7315742795) (lf 7315742795)) (node (lf 3350935) (lf 8707809067571555745862) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335431) (lf 3342667) (lf 1335431) (lf 1335431)) (node (lf 31339370061863) (lf 9298275985030361579536) (lf 31339370061863) (lf 31339370061863)) (node (lf 1941725) (lf 8855401038958056620110) (lf 1941725) (lf 1941725)) (node (lf 16980484331) (lf 1062972121699680338) (lf 16980484331) (lf 16980484331))) (node (node (lf 1946296333) (lf 864780748316999696) (lf 1946296333) (lf 1946296333)) (node (lf 1433647) (lf 1117009263874179096) (lf 1433647) (lf 1433647)) (node (lf 134705007206611) (lf 990896930509520904) (lf 134705007206611) (lf 134705007206611)) (node (lf 16980549861) (lf 1044912086343516172) (lf 16980549861) (lf 16980549861))) (node (node (lf 14295474325) (lf 1134999476013858856) (lf 14295474325) (lf 14295474325)) (node (lf 135802102669479) (lf 8855220874082240544808) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725987057749) (lf 12818284580) (lf 68725987057749) (lf 68725987057749)) (node (lf 9445872513900345131228) (lf 1044928579017981988) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1319063) (lf 1080987063388209187) (lf 1319063) (lf 1319063)) (node (lf 141300197695649) (lf 7822284278442500816950) (lf 141300197695649) (lf 141300197695649)) (node (lf 7315693637) (lf 127558314950704) (lf 7315693637) (lf 7315693637)) (node (lf 3490065) (lf 1044936275599491120) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4630683653) (lf 3375457) (lf 4630683653) (lf 4630683653)) (node (lf 101716168335497) (lf 954855485616750616) (lf 101716168335497) (lf 101716168335497)) (node (lf 1974479) (lf 8265123246295321624660) (lf 1974479) (lf 1974479)) (node (lf 16040911023) (lf 8707493781512778776584) (lf 16040911023) (lf 16040911023))) (node (node (lf 5301985295) (lf 107214866432024) (lf 5301985295) (lf 5301985295)) (node (lf 7583703087) (lf 6420223628153316507676) (lf 7583703087) (lf 7583703087)) (node (lf 5839151127) (lf 1004400582834143244) (lf 5839151127) (lf 5839151127)) (node (lf 2039929) (lf 909804095509233676) (lf 2039929) (lf 2039929))) (node (node (lf 3825410057) (lf 1080963977066709046) (lf 3825410057) (lf 3825410057)) (node (lf 66524816023577) (lf 9150449844055423057960) (lf 66524816023577) (lf 66524816023577)) (node (lf 139103053766813) (lf 127556167467044) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105567) (lf 107756703416356) (lf 2105567) (lf 2105567))) (node (node (lf 4362346525) (lf 819734300642705424) (lf 4362346525) (lf 4362346525)) (node (lf 15369674949) (lf 9298167919530025418806) (lf 15369674949) (lf 15369674949)) (node (lf 16577798375) (lf 107758515421244) (lf 16577798375) (lf 16577798375)) (node (lf 3522847) (lf 1044946171204288560) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208351879) (lf 3457393) (lf 11208351879) (lf 11208351879)) (node (lf 129205167055019) (lf 927841584031383576) (lf 129205167055019) (lf 129205167055019)) (node (lf 102158438020455122562727954) (lf 9150593986731289870426) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1153054011731837160) (lf 765686706665242632) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10035244966473436856328) (lf 138546787147800) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 62126769446929) (lf 7822257242551085383708) (lf 62126769446929) (lf 62126769446929)) (node (lf 712729) (lf 81370236092436) (lf 712729) (lf 712729)) (node (lf 1121531563521933496) (lf 8707809035685718540300) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 8043618171440365453450) (lf 954870336271843392) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 102816351084699) (lf 9298140890235679752232) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843423) (lf 1099000915765919782) (lf 1843423) (lf 1843423)) (node (lf 8658067553) (lf 765703200144965670) (lf 8658067553) (lf 8658067553))) (node (node (lf 319523) (lf 8264898028930557345808) (lf 319523) (lf 319523)) (node (lf 4765294601) (lf 8265123232001670463546) (lf 4765294601) (lf 4765294601)) (node (lf 136904835915945) (lf 1004413780731969604) (lf 136904835915945) (lf 136904835915945)) (node (lf 3326259) (lf 990893079265771576) (lf 3326259) (lf 3326259)))) (node (node (node (lf 92368171745412) (lf 3539325) (lf 92368171745412) (lf 92368171745412)) (node (lf 7315365931) (lf 963875879145439256) (lf 7315365931) (lf 7315365931)) (node (lf 64327672045651) (lf 765686709819359240) (lf 64327672045651) (lf 64327672045651)) (node (lf 112434676557187077582389332) (lf 8707754990291166740488) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 12013723795) (lf 1116999920441557020) (lf 12013723795) (lf 12013723795)) (node (lf 16443187379) (lf 8855392004271011168284) (lf 16443187379) (lf 16443187379)) (node (lf 104576584825608357357895706) (lf 1044916484390510612) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846119099) (lf 1062930883168141332) (lf 16846119099) (lf 16846119099))) (node (node (lf 720662262378037388) (lf 1080977173353726030) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8389107741) (lf 9150449847353957941294) (lf 8389107741) (lf 8389107741)) (node (lf 1925351) (lf 122607492284464) (lf 1925351) (lf 1925351)) (node (lf 17248952513) (lf 1062942977795948586) (lf 17248952513) (lf 17248952513))) (node (node (lf 96218610196615) (lf 8855301925681393827856) (lf 96218610196615) (lf 96218610196615)) (node (lf 15772278987) (lf 9298113881832055013440) (lf 15772278987) (lf 15772278987)) (node (lf 7181262891) (lf 990900776048754758) (lf 7181262891) (lf 7181262891)) (lf 3473729))))) (node (node (node (node (node (lf 155653) (lf 3227973) (lf 155653) (lf 155653)) (node (lf 127005875364007) (lf 8043708236831480463376) (lf 127005875364007) (lf 127005875364007)) (node (lf 8634058124478159274122) (lf 9150593972437638709312) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943819) (lf 1099000917913403462) (lf 16040943819) (lf 16040943819))) (node (node (lf 2885804043) (lf 3539327) (lf 2885804043) (lf 2885804043)) (node (lf 4094042125) (lf 1135012667535654936) (lf 4094042125) (lf 4094042125)) (node (lf 6241820741) (lf 74773166522376) (lf 6241820741) (lf 6241820741)) (node (lf 139104933028083) (lf 747674506507878412) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1220629) (lf 878301994170105896) (lf 1220629) (lf 1220629)) (node (lf 134152768077972) (lf 8265123215508996046876) (lf 134152768077972) (lf 134152768077972)) (node (lf 8191345281055680184474) (lf 105014500835364) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68726792364093) (lf 765703198936973348) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 990879889489035404) (lf 1080980469741125716) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1581247) (lf 9150539919346505515054) (lf 1581247) (lf 1581247)) (node (lf 1925315) (lf 107758515421232) (lf 1925315) (lf 1925315)) (node (lf 3219847) (lf 1044928579018129450) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1335443) (lf 3227987) (lf 1335443) (lf 1335443)) (node (lf 57727112241161) (lf 927827290380009496) (lf 57727112241161) (lf 57727112241161)) (node (lf 15906414733) (lf 9150566958536455831630) (lf 15906414733) (lf 15906414733)) (node (lf 1957999) (lf 1099000919389798492) (lf 1957999) (lf 1957999))) (node (node (lf 10537246859) (lf 1080971122617221136) (lf 10537246859) (lf 10537246859)) (node (lf 96218744414351) (lf 1117010363385823256) (lf 96218744414351) (lf 96218744414351)) (node (lf 134705007206597) (lf 1099000913752653832) (lf 134705007206597) (lf 134705007206597)) (node (lf 8121147447) (lf 747674507984289804) (lf 8121147447) (lf 8121147447))) (node (node (lf 5838675991) (lf 878307492130979886) (lf 5838675991) (lf 5838675991)) (node (lf 9076653869361651826838) (lf 8264961092519480180776) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12839366271999406669852) (lf 122608700391460) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1153060609204256988) (lf 108856349163556) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1269903) (lf 1117015865977405536) (lf 1269903) (lf 1269903)) (node (lf 1153027620231119008) (lf 7822347328837284118582) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15906709733) (lf 134148203995184) (lf 15906709733) (lf 15906709733)) (node (lf 3293461) (lf 127550328635440) (lf 3293461) (lf 3293461)))) (node (node (node (lf 10000375941) (lf 3514795) (lf 10000375941) (lf 10000375941)) (node (lf 127555698237606) (lf 1134999473395925016) (lf 127555698237606) (lf 127555698237606)) (node (lf 1974497) (lf 9150666041026793046100) (lf 1974497) (lf 1974497)) (node (lf 111225898279995991999184944) (lf 74770012209160) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 13892706443) (lf 117658683621400) (lf 13892706443) (lf 13892706443)) (node (lf 62126769446959) (lf 8855193845887406506012) (lf 62126769446959) (lf 62126769446959)) (node (lf 1108007568553951382) (lf 909804096918732812) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121131065) (lf 1098955282677366796) (lf 8121131065) (lf 8121131065))) (node (node (lf 6107144219) (lf 1135014320695902262) (lf 6107144219) (lf 6107144219)) (node (lf 106115288719529) (lf 8855364989270316662824) (lf 106115288719529) (lf 106115288719529)) (node (lf 15101304989) (lf 134153237332004) (lf 15101304989) (lf 15101304989)) (node (lf 2056383) (lf 134148203708452) (lf 2056383) (lf 2056383))) (node (node (lf 4362346513) (lf 1080943082922508304) (lf 4362346513) (lf 4362346513)) (node (lf 6912860231) (lf 8265006138411358617658) (lf 6912860231) (lf 6912860231)) (node (lf 16577781959) (lf 122609103093820) (lf 16577781959) (lf 16577781959)) (node (lf 3326245) (lf 1044956066809086000) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1122313) (lf 3277173) (lf 1122313) (lf 1122313)) (node (lf 1053937981793255562) (lf 1080963973643681816) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8929206034056162730178) (lf 9298276037806919712880) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7718199347) (lf 882780298319101960) (lf 7718199347) (lf 7718199347))) (node (node (lf 10805715085) (lf 878301993364799516) (lf 10805715085) (lf 10805715085)) (node (lf 11289920815357025861650) (lf 7822284264148849655836) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 991317) (lf 122605479100436) (lf 991317) (lf 991317)) (node (lf 8389615723) (lf 81367887282196) (lf 8389615723) (lf 8389615723))) (node (node (lf 51131384569869) (lf 1008911880586788928) (lf 51131384569869) (lf 51131384569869)) (node (lf 1126004372998013082) (lf 9298239969427482083368) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 12987084341976450695200) (lf 1004410480452206634) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8657969249) (lf 1062940778772693030) (lf 8657969249) (lf 8657969249))) (node (node (lf 2751766533) (lf 7822203192758487072784) (lf 2751766533) (lf 2751766533)) (node (lf 565257) (lf 7822347334334842257472) (lf 565257) (lf 565257)) (node (lf 1117024664621465828) (lf 1044942872669577284) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3506487) (lf 1062964968028782652) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1106053) (lf 3162439) (lf 1106053) (lf 1106053)) (node (lf 8486322021408760414342) (lf 9298113855443775946768) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1663117) (lf 9298276011418640646208) (lf 1663117) (lf 1663117)) (node (lf 15772246187) (lf 1062972121162809418) (lf 15772246187) (lf 15772246187))) (node (node (lf 11476770955) (lf 734172510832263184) (lf 11476770955) (lf 11476770955)) (node (lf 7315365925) (lf 1008919572671741976) (lf 7315365925) (lf 7315365925)) (node (lf 5704818709) (lf 891817738707189768) (lf 5704818709) (lf 5704818709)) (node (lf 16443662549) (lf 828739301008506892) (lf 16443662549) (lf 16443662549))) (node (node (lf 10182981046450943836164) (lf 963877533915988008) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 31339772796967) (lf 9298167905236374257692) (lf 31339772796967) (lf 31339772796967)) (node (lf 1810525) (lf 122606955348004) (lf 1810525) (lf 1810525)) (node (lf 114852565098911132447113276) (lf 1044926379994693668) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 221199) (lf 1080981571400237142) (lf 221199) (lf 221199)) (node (lf 1581121) (lf 9150593962542034059310) (lf 1581121) (lf 1581121)) (node (lf 1597603) (lf 122608834625584) (lf 1597603) (lf 1597603)) (node (lf 3326211) (lf 8707854088174666743850) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1409359877) (lf 3440987) (lf 1409359877) (lf 1409359877)) (node (lf 31338833158153) (lf 1008892084880637976) (lf 31338833158153) (lf 31338833158153)) (node (lf 12322920488879339945998) (lf 9298239990318203011150) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175194347) (lf 1099008066416705644) (lf 16175194347) (lf 16175194347))) (node (node (lf 10537246853) (lf 89620666875928) (lf 10537246853) (lf 10537246853)) (node (lf 1071961176664260774) (lf 1135026961187029016) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1098999269653364932) (lf 860278797688422412) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16712130743) (lf 765688906493804556) (lf 16712130743) (lf 16712130743))) (node (node (lf 14429642887) (lf 1116988376039227438) (lf 14429642887) (lf 14429642887)) (node (lf 35737953558553) (lf 8264979106917989695528) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101305051) (lf 111057050353700) (lf 15101305051) (lf 15101305051)) (node (lf 1007727) (lf 127550328537124) (lf 1007727) (lf 1007727))) (node (node (lf 1564823) (lf 1117024659922944112) (lf 1564823) (lf 1564823)) (node (lf 680003) (lf 9298086854736732602422) (lf 680003) (lf 680003)) (node (lf 15906676933) (lf 1004411580500721714) (lf 15906676933) (lf 15906676933)) (node (lf 3391773) (lf 945863679390810160) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1105927) (lf 3309923) (lf 1105927) (lf 1105927)) (node (lf 127555698237576) (lf 963865983540641816) (lf 127555698237576) (lf 127555698237576)) (node (lf 131956429406352) (lf 9298140915524447191126) (lf 131956429406352) (lf 131956429406352)) (node (lf 13577380161132188991536) (lf 1062924286098178056) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 1187857) (lf 123158389325848) (lf 1187857) (lf 1187857)) (node (lf 7583703081) (lf 8855220867485170778140) (lf 7583703081) (lf 7583703081)) (node (lf 712789) (lf 1044912086343999500) (lf 712789) (lf 712789)) (node (lf 141303956283625) (lf 882782497342455820) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12550643867) (lf 963872585778118714) (lf 12550643867) (lf 12550643867)) (node (lf 16711622825) (lf 8855392010868080934952) (lf 16711622825) (lf 16711622825)) (node (lf 16980353181) (lf 122606686961702) (lf 16980353181) (lf 16980353181)) (node (lf 1958111) (lf 1062958370958917668) (lf 1958111) (lf 1958111))) (node (node (lf 12953329821) (lf 7822122127965194256400) (lf 12953329821) (lf 12953329821)) (node (lf 1035945575865442498) (lf 8265069188806141919290) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1908841) (lf 127558314950716) (lf 1908841) (lf 1908841)) (node (lf 3391789) (lf 1099005860212703280) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2751668233) (lf 3187075) (lf 2751668233) (lf 2751668233)) (node (lf 4094042155) (lf 954865381221548056) (lf 4094042155) (lf 4094042155)) (node (lf 8929206034056095482002) (lf 860268901815189512) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16443662515) (lf 1062924286098276360) (lf 16443662515) (lf 16443662515))) (node (node (lf 3422724115) (lf 927848736091652124) (lf 3422724115) (lf 3422724115)) (node (lf 12550824083) (lf 9298023790048298139676) (lf 12550824083) (lf 12550824083)) (node (lf 794649) (lf 1004411578487455764) (lf 794649) (lf 794649)) (node (lf 16980599019) (lf 882786895388868628) (lf 16980599019) (lf 16980599019))) (node (node (lf 85837127663780156267462668) (lf 1116998271643877440) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 68723839311931) (lf 8264961095818015064110) (lf 68723839311931) (lf 68723839311931)) (node (lf 942181) (lf 909820589593149482) (lf 942181) (lf 942181)) (node (lf 17249050865) (lf 1062940778772791334) (lf 17249050865) (lf 17249050865))) (node (node (lf 30239724216359) (lf 7084369458605781860368) (lf 30239724216359) (lf 30239724216359)) (node (lf 58829979639883) (lf 9150512907644345892928) (lf 58829979639883) (lf 58829979639883)) (node (lf 1117024664621465768) (lf 1099000917779185732) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3473723) (lf 8117513256112264724548) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1597573) (lf 3244363) (lf 1597573) (lf 1597573)) (node (lf 31338833174565) (lf 9150593946049359642640) (lf 31338833174565) (lf 31338833174565)) (node (lf 1810629) (lf 8855392031758801862734) (lf 1810629) (lf 1810629)) (node (lf 13429788193594314408036) (lf 1044950569250971730) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 7453250302387237781643) (lf 878297594512916496) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11068532865974057385996) (lf 981901273039798296) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 64327672045589) (lf 945860934235734024) (lf 64327672045589) (lf 64327672045589)) (node (lf 136905641205973) (lf 909804095509135372) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14295408787) (lf 1080956280485314600) (lf 14295408787) (lf 14295408787)) (node (lf 93696104730989123407855638) (lf 7600842277067709333544) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725718605909) (lf 105015306240036) (lf 68725718605909) (lf 68725718605909)) (node (lf 141304224719085) (lf 93462515236900) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 778255) (lf 1135024766928781398) (lf 778255) (lf 778255)) (node (lf 96718788228421268288241696) (lf 7084387493895012302902) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047258181) (lf 122610311200816) (lf 7047258181) (lf 7047258181)) (node (lf 3326221) (lf 101159096746032) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2483134469) (lf 3244381) (lf 2483134469) (lf 2483134469)) (node (lf 57728186064937) (lf 783718697226534936) (lf 57728186064937) (lf 57728186064937)) (node (lf 13893165199) (lf 8855401042256591503444) (lf 13893165199) (lf 13893165199)) (node (lf 16040943823) (lf 630578718649188360) (lf 16040943823) (lf 16040943823))) (node (node (lf 5301739535) (lf 100066497314840) (lf 5301739535) (lf 5301739535)) (node (lf 3288719401) (lf 1117024657037197336) (lf 3288719401) (lf 3288719401)) (node (lf 9003002017000365523092) (lf 105012756086796) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577781943) (lf 76969840869388) (lf 16577781943) (lf 16577781943))) (node (node (lf 31337759285257) (lf 878307492667850806) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524279136281) (lf 8043645199630836695080) (lf 66524279136281) (lf 66524279136281)) (node (lf 121510733455517) (lf 122609640030244) (lf 121510733455517) (lf 121510733455517)) (node (lf 2105595) (lf 101159096746020) (lf 2105595) (lf 2105595))) (node (node (lf 8191210140627507527822) (lf 1135043458626453624) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1728707) (lf 9298113876334496874550) (lf 1728707) (lf 1728707)) (node (lf 7047274535) (lf 101161445589048) (lf 7047274535) (lf 7047274535)) (node (lf 3359007) (lf 1098986069003108400) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10134560903) (lf 3285391) (lf 10134560903) (lf 10134560903)) (node (lf 3959775243) (lf 1135002771930857496) (lf 3959775243) (lf 3959775243)) (node (lf 50033618214931) (lf 9298239994716249522262) (lf 50033618214931) (lf 50033618214931)) (node (lf 141303419347177) (lf 6789149491433807593480) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10035244958226898321416) (lf 136352529055768) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 35737416572945) (lf 9150404801462079504412) (lf 35737416572945) (lf 35737416572945)) (node (lf 8120967255) (lf 1098983321835044876) (lf 8120967255) (lf 8120967255)) (node (lf 1153058410315284712) (lf 8707745985290935238668) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 12550627467) (lf 1135009371618508858) (lf 12550627467) (lf 12550627467)) (node (lf 33539064487979) (lf 9298122875837170237480) (lf 33539064487979) (lf 33539064487979)) (node (lf 778331) (lf 1062954526560845862) (lf 778331) (lf 778331)) (node (lf 2105473) (lf 1062977062656868388) (lf 2105473) (lf 2105473))) (node (node (lf 1008911880453062800) (lf 7822176171160722800656) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 8486466157489704943750) (lf 8855392020763685584954) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8121032745) (lf 891820484734795844) (lf 8121032745) (lf 8121032745)) (node (lf 3457327) (lf 891813885987225656) (lf 3457327) (lf 3457327)))) (node (node (node (lf 756683911430455428) (lf 3416479) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 2885984269) (lf 1135009369000722456) (lf 2885984269) (lf 2885984269)) (node (lf 7852433491) (lf 74773166325768) (lf 7852433491) (lf 7852433491)) (node (lf 16846315699) (lf 1044909887320457224) (lf 16846315699) (lf 16846315699))) (node (node (lf 10403094675) (lf 1080953531236483100) (lf 10403094675) (lf 10403094675)) (node (lf 133602945163411) (lf 9298086840443081441308) (lf 133602945163411) (lf 133602945163411)) (node (lf 51133398278219) (lf 1004418175557320724) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315707) (lf 1044916484390125588) (lf 16846315707) (lf 16846315707))) (node (node (lf 88521223348365) (lf 963883583041880142) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362575901) (lf 7822284274044454305838) (lf 4362575901) (lf 4362575901)) (node (lf 1990885) (lf 1044957720505810986) (lf 1990885) (lf 1990885)) (node (lf 17249018081) (lf 882798990016774186) (lf 17249018081) (lf 17249018081))) (node (node (lf 88859811084653856798556166) (lf 8264979093723850162192) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12175328519691862294538) (lf 8265096213702441074752) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7315742763) (lf 945864779774967878) (lf 7315742763) (lf 7315742763)) (lf 3375425)))) (node (node (node (node (lf 1597575) (lf 3359055) (lf 1597575) (lf 1597575)) (node (lf 26940786663433) (lf 756690501989793816) (lf 26940786663433) (lf 26940786663433)) (node (lf 1810573) (lf 9150548944137946316878) (lf 1810573) (lf 1810573)) (node (lf 16175177957) (lf 1099000918718709842) (lf 16175177957) (lf 16175177957))) (node (node (lf 1946263557) (lf 878307490117713936) (lf 1946263557) (lf 1946263557)) (node (lf 26941189349415) (lf 1135023662652096536) (lf 26941189349415) (lf 26941189349415)) (node (lf 121510330785941) (lf 1044957718224109576) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980549845) (lf 1062926485121433612) (lf 16980549845) (lf 16980549845))) (node (node (lf 14295408773) (lf 1135014319756378152) (lf 14295408773) (lf 14295408773)) (node (lf 135801968418983) (lf 9150368779262130241576) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332555767837) (lf 6375833636) (lf 53332555767837) (lf 53332555767837)) (node (lf 1153060609606975724) (lf 1062942977795899428) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1319055) (lf 1080987066810892384) (lf 1319055) (lf 1319055)) (node (lf 106115624272032) (lf 8265006136212335362102) (lf 106115624272032) (lf 106115624272032)) (node (lf 7315693605) (lf 129755190755376) (lf 7315693605) (lf 7315693605)) (node (lf 3522833) (lf 1062950674377408560) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4630814725) (lf 3408225) (lf 4630814725) (lf 4630814725)) (node (lf 128105521160359) (lf 963862685005709336) (lf 128105521160359) (lf 128105521160359)) (node (lf 1695889) (lf 9298140914424935563348) (lf 1695889) (lf 1695889)) (node (lf 16040714415) (lf 666607514862911496) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731956875) (lf 105564055535640) (lf 9731956875) (lf 9731956875)) (node (lf 35737416622121) (lf 7084306414808068325404) (lf 35737416622121) (lf 35737416622121)) (node (lf 135804116164807) (lf 882782499154460684) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528440393785) (lf 945832893065068556) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 84626873552489231146975240) (lf 1080971125167358006) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 66524279021593) (lf 9298023796645367906344) (lf 66524279021593) (lf 66524279021593)) (node (lf 15101305045) (lf 127558314950692) (lf 15101305045) (lf 15101305045)) (node (lf 2105535) (lf 108856349261860) (lf 2105535) (lf 2105535))) (node (node (lf 6509830173) (lf 864770297587499024) (lf 6509830173) (lf 6509830173)) (node (lf 14295801989) (lf 9150666024534118629430) (lf 14295801989) (lf 14295801989)) (node (lf 15638257863) (lf 122608700391484) (lf 15638257863) (lf 15638257863)) (node (lf 3178789) (lf 1062960569982206000) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355835527) (lf 3482023) (lf 13355835527) (lf 13355835527)) (node (lf 129204361715851) (lf 954863182198259736) (lf 129204361715851) (lf 129204361715851)) (node (lf 102158438020456222074355730) (lf 9298167939321234718810) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1990771) (lf 765686707470549000) (lf 1990771) (lf 1990771))) (node (node (lf 9731956877) (lf 756694358065217564) (lf 9731956877) (lf 9731956877)) (node (lf 1466419) (lf 8264979100320919928860) (lf 1466419) (lf 1466419)) (node (lf 8120885273) (lf 122605478903828) (lf 8120885273) (lf 8120885273)) (node (lf 1153058410315186360) (lf 8707854071681992327180) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1286173) (lf 963875884313002048) (lf 1286173) (lf 1286173)) (node (lf 138001260109995) (lf 8855446054063609479208) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827035) (lf 105014769352746) (lf 1827035) (lf 1827035)) (node (lf 8658067521) (lf 801731996492890150) (lf 8658067521) (lf 8658067521))) (node (node (lf 417827) (lf 8855193839290336739344) (lf 417827) (lf 417827)) (node (lf 860231) (lf 8855419042361449857082) (lf 860231) (lf 860231)) (node (lf 136905372803301) (lf 945863680263340100) (lf 136905372803301) (lf 136905372803301)) (node (lf 3359031) (lf 1062950674377441336) (lf 3359031) (lf 3359031)))) (node (node (node (lf 92368641532038) (lf 3359103) (lf 92368641532038) (lf 92368641532038)) (node (lf 7315218445) (lf 981890277923356696) (lf 7315218445) (lf 7315218445)) (node (lf 51132995624981) (lf 105012487651336) (lf 51132995624981) (lf 51132995624981)) (node (lf 13724936103172250681428) (lf 8707908112678497615880) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 14161207443) (lf 1134996726765027356) (lf 14161207443) (lf 14161207443)) (node (lf 16443138197) (lf 9150539909450900865052) (lf 16443138197) (lf 16443138197)) (node (lf 138003542139091) (lf 1044957719029415956) (lf 138003542139091) (lf 138003542139091)) (node (lf 2072701) (lf 7748515297854340235284) (lf 2072701) (lf 2072701))) (node (node (lf 8117288054694580748428) (lf 1117005970372755534) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 532543) (lf 7822347324439237607470) (lf 532543) (lf 532543)) (node (lf 1990887) (lf 105015708942384) (lf 1990887) (lf 1990887)) (node (lf 17248821441) (lf 1098971775351783466) (lf 17248821441) (lf 17248821441))) (node (node (lf 127005338443943) (lf 9150449830861283524624) (lf 127005338443943) (lf 127005338443943)) (node (lf 15772377291) (lf 8265105220901695832128) (lf 15772377291) (lf 15772377291)) (node (lf 16040960235) (lf 1004423676470984774) (lf 16040960235) (lf 16040960235)) (lf 3506497))))) (node (node (node (node (node (lf 155659) (lf 3260741) (lf 155659) (lf 155659)) (node (lf 6715398561535624495238) (lf 8265069165716397735952) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1663173) (lf 9298167925027583557696) (lf 1663173) (lf 1663173)) (node (lf 16040943787) (lf 990902975072010314) (lf 16040943787) (lf 16040943787))) (node (node (lf 5033517067) (lf 95668450910254) (lf 5033517067) (lf 5033517067)) (node (lf 7315365937) (lf 954876376337989656) (lf 7315365937) (lf 7315365937)) (node (lf 7852499029) (lf 882810539452432392) (lf 7852499029) (lf 7852499029)) (node (lf 136905641320661) (lf 765688905285795852) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 46731190542357) (lf 837761900606865448) (lf 46731190542357) (lf 46731190542357)) (node (lf 16376021140) (lf 9298140883638609985564) (lf 16376021140) (lf 16376021140)) (node (lf 9224371956933029675162) (lf 91265840758820) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672658419772) (lf 91262686642212) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 270363) (lf 1117009268907638868) (lf 270363) (lf 270363)) (node (lf 1564859) (lf 9298113871936450363438) (lf 1564859) (lf 1564859)) (node (lf 1925283) (lf 122608700391472) (lf 1925283) (lf 1925283)) (node (lf 3285391) (lf 1062942977796046890) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597587) (lf 3277139) (lf 1597587) (lf 1597587)) (node (lf 31339370061861) (lf 954848888546885656) (lf 31339370061861) (lf 31339370061861)) (node (lf 1062970471896088716) (lf 8855446074954330406990) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 7584211023) (lf 1062977062656868447) (lf 7584211023) (lf 7584211023))) (node (node (lf 86321394720901) (lf 1116982327450206224) (lf 86321394720901) (lf 86321394720901)) (node (lf 131403384971431) (lf 1135024762163740696) (lf 131403384971431) (lf 131403384971431)) (node (lf 121510330671253) (lf 105012755988492) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712130803) (lf 8560036924712169029644) (lf 16712130803) (lf 16712130803))) (node (node (lf 12282159251) (lf 1008901984982138926) (lf 12282159251) (lf 12282159251)) (node (lf 9076653868811560468630) (lf 8855256902879259574312) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12839492372788973043740) (lf 108864469516324) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1056891) (lf 111055640854564) (lf 1056891) (lf 1056891))) (node (node (lf 1564827) (lf 1135030262339436640) (lf 1564827) (lf 1564827)) (node (lf 565315) (lf 8043708257722201391158) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 134155384815664) (lf 16443580645) (lf 16443580645)) (node (lf 3326229) (lf 129749620326448) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13221601413) (lf 3162467) (lf 13221601413) (lf 13221601413)) (node (lf 127554691580040) (lf 819750793317302296) (lf 127554691580040) (lf 127554691580040)) (node (lf 1843345) (lf 9298239993616737894484) (lf 1843345) (lf 1843345)) (node (lf 13577312605488510992432) (lf 828737101985251336) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 11745222791) (lf 117660831105048) (lf 11745222791) (lf 11745222791)) (node (lf 62125695688721) (lf 9150341751067296202780) (lf 62125695688721) (lf 62125695688721)) (node (lf 1108007568553853078) (lf 1004418175020449804) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905775554793) (lf 801717703512834060) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 6107389979) (lf 864793393975787578) (lf 6107389979) (lf 6107389979)) (node (lf 136901614297257) (lf 9150512894450206359592) (lf 136901614297257) (lf 136901614297257)) (node (lf 139103322218653) (lf 134155384815652) (lf 139103322218653) (lf 139103322218653)) (node (lf 2023663) (lf 1062957271447273508) (lf 2023663) (lf 2023663))) (node (node (lf 6509830161) (lf 1116971880478343184) (lf 6509830161) (lf 6509830161)) (node (lf 98531217821735768159698950) (lf 9150449853951027707962) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577781927) (lf 122609640030268) (lf 16577781927) (lf 16577781927)) (node (lf 3162407) (lf 1062970465587003440) (lf 3162407) (lf 3162407)))) (node (node (node (lf 22541666230281) (lf 3309941) (lf 22541666230281) (lf 22541666230281)) (node (lf 1053944578863022218) (lf 1116992771199516696) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8043744303020015894674) (lf 127558314950719) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577896691) (lf 891787497708060680) (lf 16577896691) (lf 16577896691))) (node (node (lf 10805715081) (lf 837759151358033948) (lf 10805715081) (lf 10805715081)) (node (lf 12550856883) (lf 8265006121918684200988) (lf 12550856883) (lf 12550856883)) (node (lf 696345) (lf 882786897200971796) (lf 696345) (lf 696345)) (node (lf 8389615707) (lf 1062930883167944724) (lf 8389615707) (lf 8389615707))) (node (node (lf 85835946946058649289785356) (lf 1008913531800387648) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 9224227823600260169882) (lf 9298275998224501112872) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101304993) (lf 891817740988891178) (lf 15101304993) (lf 15101304993)) (node (lf 8657969217) (lf 828753594928267302) (lf 8657969217) (lf 8657969217))) (node (node (lf 6778331173) (lf 8264925050528321617936) (lf 6778331173) (lf 6778331173)) (node (lf 7046995977) (lf 7896134310629814681664) (lf 7046995977) (lf 7046995977)) (node (lf 9150666052579048063144) (lf 1044957722250641476) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3359035) (lf 1062970465587003452) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138821) (lf 3211591) (lf 1138821) (lf 1138821)) (node (lf 8486322024707295297670) (lf 8265105194513416765456) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14832722117) (lf 7896161339924160348238) (lf 14832722117) (lf 14832722117)) (node (lf 9224444023324234301610) (lf 1099000918181838922) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476787339) (lf 756694357259911184) (lf 11476787339) (lf 11476787339)) (node (lf 7315169293) (lf 1117005965339246616) (lf 7315169293) (lf 7315169293)) (node (lf 7852433429) (lf 1004411577682149384) (lf 7852433429) (lf 7852433429)) (node (lf 139104933028069) (lf 76969840771084) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10182981046451145187332) (lf 981891932425502760) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 65424633258023) (lf 9150666010240467468316) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332555817045) (lf 12818186276) (lf 53332555817045) (lf 53332555817045)) (node (lf 114852675792886373586534460) (lf 1062940778772611108) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 778267) (lf 1117010366271782998) (lf 778267) (lf 778267)) (node (lf 35738222010417) (lf 9298167915131978907694) (lf 35738222010417) (lf 35738222010417)) (node (lf 8929278100447367282850) (lf 111057050353712) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260681) (lf 8707908131370195288106) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2483101701) (lf 3490139) (lf 2483101701) (lf 2483101701)) (node (lf 57728185999397) (lf 1080949679992307736) (lf 57728185999397) (lf 57728185999397)) (node (lf 12322920488879339913230) (lf 9298276019115222040654) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175194343) (lf 630578717038575624) (lf 16175194343) (lf 16175194343))) (node (node (lf 702640716170477700) (lf 107212852920344) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1071961176664260750) (lf 1080987063388209176) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 990909030104334484) (lf 1004393985764278284) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577880279) (lf 8560054939110678544396) (lf 16577880279) (lf 16577880279))) (node (node (lf 14429905047) (lf 1135002774548742190) (lf 14429905047) (lf 14429905047)) (node (lf 66524816023607) (lf 8855274917277769089064) (lf 66524816023607) (lf 66524816023607)) (node (lf 139103322218715) (lf 122609103093796) (lf 139103322218715) (lf 139103322218715)) (node (lf 1007711) (lf 129749620228132) (lf 1007711) (lf 1007711))) (node (node (lf 1826967) (lf 1117024662070427760) (lf 1826967) (lf 1826967)) (node (lf 1614019) (lf 8265096208204882935862) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 1004423675128807474) (lf 16443547845) (lf 16443547845)) (node (lf 3473693) (lf 990899676335603760) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2617368583) (lf 3342691) (lf 2617368583) (lf 2617368583)) (node (lf 1400875) (lf 1008901980485435416) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 8855446079352376918102) (lf 1728595) (lf 1728595)) (node (lf 132507192107241) (lf 6272640657369000624136) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 26939175837705) (lf 131952334995480) (lf 26939175837705) (lf 26939175837705)) (node (lf 4362477585) (lf 7084369465202851627036) (lf 4362477585) (lf 4362477585)) (node (lf 8120885333) (lf 1044957718492545036) (lf 8120885333) (lf 8120885333)) (node (lf 141303956283577) (lf 891789696731414540) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14698127515) (lf 981886984287633466) (lf 14698127515) (lf 14698127515)) (node (lf 136902151184553) (lf 9298113868637915480104) (lf 136902151184553) (lf 136902151184553)) (node (lf 9298167940976811344028) (lf 882796792805621798) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 1958079) (lf 1062960569982205988) (lf 1958079) (lf 1958079))) (node (node (lf 15100813469) (lf 8264843985735028801552) (lf 15100813469) (lf 15100813469)) (node (lf 963883583311200390) (lf 9298086856935755857978) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8121098345) (lf 129755190755388) (lf 8121098345) (lf 8121098345)) (node (lf 3457325) (lf 1099008059235991600) (lf 3457325) (lf 3457325)))) (node (node (node (lf 79790579942186610048679940) (lf 3219847) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3288686605) (lf 981886979388424216) (lf 3288686605) (lf 3288686605)) (node (lf 1744981) (lf 666607518017028104) (lf 1744981) (lf 1744981)) (node (lf 16577880275) (lf 1098953083654111240) (lf 16577880275) (lf 16577880275))) (node (node (lf 5570207763) (lf 963877533110681628) (lf 5570207763) (lf 5570207763)) (node (lf 16308986035) (lf 7822347314543632957468) (lf 16308986035) (lf 16308986035)) (node (lf 8120967193) (lf 909808494965243924) (lf 8120967193) (lf 8120967193)) (node (lf 16980599003) (lf 891794094777827348) (lf 16980599003) (lf 16980599003))) (node (node (lf 85837127663781805736230924) (lf 1116999922857476160) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4094124061) (lf 9150404811357684154414) (lf 4094124061) (lf 4094124061)) (node (lf 106994141370981130044981282) (lf 1004413778987139114) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050849) (lf 8707908129171172032550) (lf 17249050849) (lf 17249050849))) (node (node (lf 30239321546759) (lf 7822239221555506102288) (lf 30239321546759) (lf 30239321546759)) (node (lf 12175328519692063694914) (lf 9298086860234290741312) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1117024664621449384) (lf 909835982755938374) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3506491) (lf 9003074065242245660740) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1138823) (lf 3260747) (lf 1138823) (lf 1138823)) (node (lf 22542605918217) (lf 9298167898639304491024) (lf 22542605918217) (lf 22542605918217)) (node (lf 1941701) (lf 8043744299713359953998) (lf 1941701) (lf 1941701)) (node (lf 139104396091627) (lf 1044957723190165586) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1155085) (lf 819744752043212816) (lf 1155085) (lf 1155085)) (node (lf 11068532865973654683660) (lf 1008922871206674456) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 64327135043605) (lf 945830694914506760) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712114405) (lf 945832893064970252) (lf 16712114405) (lf 16712114405))) (node (node (lf 10537312389) (lf 1080971124227833896) (lf 10537312389) (lf 10537312389)) (node (lf 93696104730989123407757334) (lf 7822203205952626606120) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51133398294557) (lf 122607492284452) (lf 51133398294557) (lf 51133398294557)) (node (lf 141304224653533) (lf 882798990016725028) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 86441664369572614215221262) (lf 1008926176385433690) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 96718788228421268288176160) (lf 9150422830154240180278) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7047258149) (lf 127550328660016) (lf 7047258149) (lf 7047258149)) (node (lf 3375377) (lf 882806686598234160) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4630618117) (lf 3277149) (lf 4630618117) (lf 4630618117)) (node (lf 57727649128457) (lf 819747494782369816) (lf 57727649128457) (lf 57727649128457)) (node (lf 8781650092016033906830) (lf 9150548947436481200212) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943791) (lf 7231754255613330292744) (lf 16040943791) (lf 16040943791))) (node (node (lf 5301723147) (lf 107214597963800) (lf 5301723147) (lf 5301723147)) (node (lf 4362477615) (lf 1135039055815114776) (lf 4362477615) (lf 4362477615)) (node (lf 1098999269653250196) (lf 76972189679628) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577650871) (lf 882782497342357516) (lf 16577650871) (lf 16577650871))) (node (node (lf 1677893641) (lf 927848737836482614) (lf 1677893641) (lf 1677893641)) (node (lf 35737953443865) (lf 8265006128515753967656) (lf 35737953443865) (lf 35737953443865)) (node (lf 16980353243) (lf 120952655151140) (lf 16980353243) (lf 16980353243)) (node (lf 2105591) (lf 1044936275599491108) (lf 2105591) (lf 2105591))) (node (node (lf 2214830105) (lf 756683904919994384) (lf 2214830105) (lf 2214830105)) (node (lf 1613893) (lf 8855446061760190873654) (lf 1613893) (lf 1613893)) (node (lf 6912794663) (lf 891817741928415288) (lf 6912794663) (lf 6912794663)) (node (lf 3473695) (lf 1044943972181000240) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208302727) (lf 3375473) (lf 11208302727) (lf 11208302727)) (node (lf 7181131819) (lf 837769590141796376) (lf 7181131819) (lf 7181131819)) (node (lf 102158438020456222141603906) (lf 9298276023513268551766) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16175177961) (lf 747672308961034248) (lf 16175177961) (lf 16175177961))) (node (node (lf 10035244966473436872716) (lf 138546786885656) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 62126769446953) (lf 7084387479601361141788) (lf 62126769446953) (lf 62126769446953)) (node (lf 6510272537) (lf 1099000914021089292) (lf 6510272537) (lf 6510272537)) (node (lf 9445854497302812360888) (lf 8707754992490189996044) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14698111115) (lf 927848738507571264) (lf 14698111115) (lf 14698111115)) (node (lf 94905178124558541550665754) (lf 8265123222106065813544) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778327) (lf 1062940778773078054) (lf 778327) (lf 778327)) (node (lf 8658067577) (lf 1099008059235991588) (lf 8658067577) (lf 8658067577))) (node (node (lf 1335331) (lf 7895963147455695224848) (lf 1335331) (lf 1335331)) (node (lf 581701) (lf 9298113878533520130106) (lf 581701) (lf 581701)) (node (lf 136905372803303) (lf 1004411581708681284) (lf 136905372803303) (lf 136905372803303)) (node (lf 3522863) (lf 909828284765143096) (lf 3522863) (lf 3522863)))) (node (node (node (lf 79174032212100) (lf 3473789) (lf 79174032212100) (lf 79174032212100)) (node (lf 7315218469) (lf 927847081589604376) (lf 7315218469) (lf 7315218469)) (node (lf 5704933397) (lf 122604673597448) (lf 5704933397) (lf 5704933397)) (node (lf 16309182643) (lf 1062924286098374664) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013707411) (lf 1080971123422527516) (lf 12013707411) (lf 12013707411)) (node (lf 8929061901273685835922) (lf 8043735265026314502172) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 67626206978123) (lf 990873288258060308) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846250203) (lf 1062930883168043028) (lf 16846250203) (lf 16846250203))) (node (node (lf 121506840682645) (lf 1008919577168183374) (lf 121506840682645) (lf 121506840682645)) (node (lf 8389140541) (lf 8265006131814288850990) (lf 8389140541) (lf 8389140541)) (node (lf 1876163) (lf 1062954526829281322) (lf 1876163) (lf 1876163)) (node (lf 17249018049) (lf 891806189405732906) (lf 17249018049) (lf 17249018049))) (node (node (lf 88859811120682653817520134) (lf 7822284257551779889168) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99740291233317385788735498) (lf 8855392024062220468288) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449960523) (lf 1004418178912763974) (lf 7449960523) (lf 7449960523)) (lf 3408193)))) (node (node (node (node (lf 1204363) (lf 3457359) (lf 1204363) (lf 1204363)) (node (lf 57727649128487) (lf 819740897712504856) (lf 57727649128487) (lf 57727649128487)) (node (lf 1941645) (lf 9298122896727891165262) (lf 1941645) (lf 1941645)) (node (lf 16980517101) (lf 1044957723861254236) (lf 16980517101) (lf 16980517101))) (node (node (lf 9887580933094851559428) (lf 1008895936393117712) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 91277957943850287122169894) (lf 981902372551442456) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 134704470319301) (lf 1062924286098661384) (lf 134704470319301) (lf 134704470319301)) (node (lf 16443547861) (lf 1098955282677268492) (lf 16443547861) (lf 16443547861))) (node (node (lf 954848892909928580) (lf 819750800632234030) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 7010591510958326464662) (lf 9297942731852075089960) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725987057693) (lf 14965768228) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153060609606975708) (lf 101158828245028) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1564833) (lf 1080987063388209219) (lf 1564833) (lf 1564833)) (node (lf 140750441922744) (lf 8855301946572114755638) (lf 140750441922744) (lf 140750441922744)) (node (lf 7852564549) (lf 129749620613168) (lf 7852564549) (lf 7852564549)) (node (lf 3178773) (lf 107756703416368) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9463472261) (lf 3440993) (lf 9463472261) (lf 9463472261)) (node (lf 128104447402121) (lf 1008898681950502936) (lf 128104447402121) (lf 128104447402121)) (node (lf 16175079631) (lf 8855446078252865290324) (lf 16175079631) (lf 16175079631)) (node (lf 8855513644349823500462) (lf 666607515668217864) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9731956871) (lf 107215269134360) (lf 9731956871) (lf 9731956871)) (node (lf 26941189333009) (lf 7895963154052764991516) (lf 26941189333009) (lf 26941189333009)) (node (lf 118211661586583) (lf 1004410478438940684) (lf 118211661586583) (lf 118211661586583)) (node (lf 70926621122617) (lf 990868890009862156) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 1269787) (lf 1116992774085738550) (lf 1269787) (lf 1269787)) (node (lf 12953526455) (lf 7896134297435675148328) (lf 12953526455) (lf 12953526455)) (node (lf 139103322218709) (lf 129755190755364) (lf 139103322218709) (lf 139103322218709)) (node (lf 2056439) (lf 120952453562404) (lf 2056439) (lf 2056439))) (node (node (lf 2214797329) (lf 954842291477086224) (lf 2214797329) (lf 2214797329)) (node (lf 1026937276495052932) (lf 9298276005921082507318) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638257831) (lf 108864469516348) (lf 15638257831) (lf 15638257831)) (node (lf 3195173) (lf 990907372917112880) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208417415) (lf 3506545) (lf 11208417415) (lf 11208417415)) (node (lf 129205167022219) (lf 963870381587218456) (lf 129205167022219) (lf 129205167022219)) (node (lf 120410953392339) (lf 9150666047623862812768) (lf 120410953392339) (lf 120410953392339)) (node (lf 7852679251) (lf 8707628889501600137224) (lf 7852679251) (lf 7852679251))) (node (node (lf 9731956873) (lf 878294296783290396) (lf 9731956873) (lf 9731956873)) (node (lf 32439284424723) (lf 9150422815860589019164) (lf 32439284424723) (lf 32439284424723)) (node (lf 794709) (lf 81370236190740) (lf 794709) (lf 794709)) (node (lf 1153058410180968632) (lf 8707908114877520871436) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 33537050976269) (lf 963877535526600768) (lf 33537050976269) (lf 33537050976269)) (node (lf 855786745484361882) (lf 9150593959243499175976) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1827031) (lf 93464864096298) (lf 1827031) (lf 1827031)) (node (lf 8658034801) (lf 828753594659766310) (lf 8658034801) (lf 8658034801))) (node (node (lf 1368227) (lf 9150341744470226436112) (lf 1368227) (lf 1368227)) (node (lf 581641) (lf 8855446063959214129210) (lf 581641) (lf 581641)) (node (lf 132506789388457) (lf 1004418178778546244) (lf 132506789388457) (lf 132506789388457)) (node (lf 3408183) (lf 1062957271447273532) (lf 3408183) (lf 3408183)))) (node (node (node (lf 92368641532036) (lf 3383707) (lf 92368641532036) (lf 92368641532036)) (node (lf 4094042149) (lf 1008911876090232856) (lf 4094042149) (lf 4094042149)) (node (lf 64327135158341) (lf 74773166424072) (lf 64327135158341) (lf 64327135158341)) (node (lf 13724918087124272316500) (lf 666609713080860684) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 12013756563) (lf 1135014318951071772) (lf 12013756563) (lf 12013756563)) (node (lf 16443187349) (lf 9298113862040845713436) (lf 16443187349) (lf 16443187349)) (node (lf 121510733439131) (lf 1062930883168428052) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727329366109) (lf 8117450179329202356244) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 990879889489084564) (lf 1135020366734786638) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 516155) (lf 8265069182209072152622) (lf 516155) (lf 516155)) (node (lf 1892547) (lf 12818284592) (lf 1892547) (lf 1892547)) (node (lf 9482761497348356702400) (lf 801734196187250730) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 100616656707719) (lf 9298023783451228373008) (lf 100616656707719) (lf 100616656707719)) (node (lf 14698504331) (lf 9150548936441364922432) (lf 14698504331) (lf 14698504331)) (node (lf 16846266603) (lf 1044957722384859206) (lf 16846266603) (lf 16846266603)) (lf 3522881))))) (node (node (node (node (node (lf 286739) (lf 3293509) (lf 286739) (lf 286739)) (node (lf 8486322024707362447522) (lf 8265096187314162008080) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1810635) (lf 9150666030031676768320) (lf 1810635) (lf 1810635)) (node (lf 16846250187) (lf 1044946171204460618) (lf 16846250187) (lf 16846250187))) (node (node (lf 9597722763) (lf 89619861536784) (lf 9597722763) (lf 9597722763)) (node (lf 7315267597) (lf 963883575726948376) (lf 7315267597) (lf 7315267597)) (node (lf 6241820693) (lf 882780300131205128) (lf 6241820693) (lf 6241820693)) (node (lf 16712114419) (lf 76969035464716) (lf 16712114419) (lf 16712114419))) (node (node (lf 10182981046451145187346) (lf 864783498371137576) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 16376070292) (lf 8855446047466539712540) (lf 16376070292) (lf 16376070292)) (node (lf 9224371956933029609626) (lf 122606686879780) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792889672658288700) (lf 828753594659684388) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 270351) (lf 1008923975214694486) (lf 270351) (lf 270351)) (node (lf 1564855) (lf 8265105211006091182126) (lf 1564855) (lf 1564855)) (node (lf 1990851) (lf 108864469516336) (lf 1990851) (lf 1990851)) (node (lf 3293443) (lf 8707746001783609655338) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7158066364012550996100) (lf 3359067) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26940786647049) (lf 963856087935844376) (lf 26940786647049) (lf 26940786647049)) (node (lf 1695823) (lf 9150593980134220103758) (lf 1695823) (lf 1695823)) (node (lf 7584210991) (lf 1062977070374420584) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731940485) (lf 1116999919636250640) (lf 9731940485) (lf 9731940485)) (node (lf 131403384971407) (lf 1008926169741606936) (lf 131403384971407) (lf 131403384971407)) (node (lf 134705007206549) (lf 76972189581324) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712130791) (lf 765688905688498188) (lf 16712130791) (lf 16712130791))) (node (node (lf 14429642899) (lf 1008913530592428078) (lf 14429642899) (lf 14429642899)) (node (lf 1515577) (lf 9150404808059149271080) (lf 1515577) (lf 1515577)) (node (lf 12839492374438441811996) (lf 108858027065380) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 1056879) (lf 115454224236580) (lf 1056879) (lf 1056879))) (node (node (lf 1826971) (lf 1135030259721961539) (lf 1826971) (lf 1826971)) (node (lf 581699) (lf 8265069186607118663734) (lf 581699) (lf 581699)) (node (lf 15638241477) (lf 122607492366386) (lf 15638241477) (lf 15638241477)) (node (lf 3424537) (lf 134148203708464) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221666949) (lf 3228003) (lf 13221666949) (lf 13221666949)) (node (lf 1044936279962468488) (lf 864786790262095896) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1974417) (lf 8265123247394833252438) (lf 1974417) (lf 1974417)) (node (lf 13577380161132323242032) (lf 74770817515528) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 13892706439) (lf 119859854393368) (lf 13892706439) (lf 13892706439)) (node (lf 4362477609) (lf 7822203199355556839452) (lf 4362477609) (lf 4362477609)) (node (lf 9076798001593970114710) (lf 990868890211549196) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775554745) (lf 828739301277106188) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10537361555) (lf 878307492936286266) (lf 10537361555) (lf 10537361555)) (node (lf 12953526441) (lf 7896161319033439420456) (lf 12953526441) (lf 12953526441)) (node (lf 16980353237) (lf 860280998456541222) (lf 16980353237) (lf 16980353237)) (node (lf 2023647) (lf 1098986069003108388) (lf 2023647) (lf 2023647))) (node (node (lf 6510092321) (lf 1134986279256260624) (lf 6510092321) (lf 6510092321)) (node (lf 127008023109831) (lf 9298023806540972556346) (lf 127008023109831) (lf 127008023109831)) (node (lf 15503777959) (lf 120952655151164) (lf 15503777959) (lf 15503777959)) (node (lf 3211559) (lf 1098999263142838320) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1677860873) (lf 3252619) (lf 1677860873) (lf 1677860873)) (node (lf 8633913991695749628042) (lf 1135007169977434136) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8929188018558074372242) (lf 630578720997998600) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16846332147) (lf 990866690986606600) (lf 16846332147) (lf 16846332147))) (node (node (lf 720655664502898824) (lf 864780749122306076) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12282388627) (lf 8855301932278463594524) (lf 12282388627) (lf 12282388627)) (node (lf 8120868889) (lf 891817739512496148) (lf 8120868889) (lf 8120868889)) (node (lf 8389615675) (lf 828743699055116308) (lf 8389615675) (lf 8389615675))) (node (node (lf 85837127663781805736280084) (lf 1080969474624847936) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4362575931) (lf 7084369475098456277038) (lf 4362575931) (lf 4362575931)) (node (lf 1153045214564941984) (lf 891806191083634730) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8657838145) (lf 8560118003799113007142) (lf 8657838145) (lf 8657838145))) (node (node (lf 10773348921001831055364) (lf 8855220860888101011472) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 860169) (lf 8043708263219759530048) (lf 860169) (lf 860169)) (node (lf 1080992019110461608) (lf 1062957271447494724) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3391803) (lf 1062977062656868412) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204357) (lf 3162443) (lf 1204357) (lf 1204357)) (node (lf 1384489) (lf 8265123208911926280208) (lf 1384489) (lf 1384489)) (node (lf 13624713357) (lf 8043735292514105196622) (lf 13624713357) (lf 13624713357)) (node (lf 1941613) (lf 990907373118521426) (lf 1941613) (lf 1941613))) (node (node (lf 11476885643) (lf 878294295977984016) (lf 11476885643) (lf 11476885643)) (node (lf 7315365901) (lf 1135020364117164056) (lf 7315365901) (lf 7315365901)) (node (lf 64327672045637) (lf 909801897895477256) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104933028053) (lf 882782497342259212) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10537312403) (lf 1008898686447255592) (lf 10537312403) (lf 10537312403)) (node (lf 93694038668630720082395158) (lf 9298239962830412316700) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 68725987057755) (lf 6375735332) (lf 68725987057755) (lf 68725987057755)) (node (lf 139105067245805) (lf 93461709930532) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 188431) (lf 1117010368419266646) (lf 188431) (lf 188431)) (node (lf 96716463925156082222497824) (lf 9150666020136072118318) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1876069) (lf 122609640030256) (lf 1876069) (lf 1876069)) (node (lf 3293449) (lf 1044932977064558640) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630585349) (lf 3539291) (lf 4630585349) (lf 4630585349)) (node (lf 57727112224777) (lf 1116978477548142616) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893198023) (lf 8043744303011894837332) (lf 13893198023) (lf 13893198023)) (node (lf 16175194319) (lf 6272523563778688778248) (lf 16175194319) (lf 16175194319))) (node (node (lf 1171471) (lf 107213658325016) (lf 1171471) (lf 1171471)) (node (lf 1071961176664227982) (lf 1117015860944044056) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1098999269653364884) (lf 860280996711710732) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577880247) (lf 8707628891700623392780) (lf 16577880247) (lf 16577880247))) (node (node (lf 963870385950048390) (lf 837769597188259894) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 31339772715033) (lf 7822284270745919422504) (lf 31339772715033) (lf 31339772715033)) (node (lf 123709890977949) (lf 115461539381284) (lf 123709890977949) (lf 123709890977949)) (node (lf 909407) (lf 134148203610148) (lf 909407) (lf 909407))) (node (node (lf 1564815) (lf 1135039060579942512) (lf 1564815) (lf 1564815)) (node (lf 1630403) (lf 8855392018564662329398) (lf 1630403) (lf 1630403)) (node (lf 1099008067021611204) (lf 1044957721042681906) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3490077) (lf 1044942872669356080) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4765048839) (lf 3244397) (lf 4765048839) (lf 4765048839)) (node (lf 3959808043) (lf 1080959575597105176) (lf 3959808043) (lf 3959808043)) (node (lf 50033618231379) (lf 9150593984532266614870) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175194349) (lf 747672308155727880) (lf 16175194349) (lf 16175194349))) (node (node (lf 82208726765350394861289480) (lf 131954482479128) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 7583834161) (lf 7600878299267658596380) (lf 7583834161) (lf 7583834161)) (node (lf 5839167513) (lf 1062926485121916940) (lf 5839167513) (lf 5839167513)) (node (lf 136905641238713) (lf 1044912086343712780) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12550627475) (lf 1008908582051905594) (lf 12550627475) (lf 12550627475)) (node (lf 1116998273120780456) (lf 8265105207707556298792) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1826911) (lf 1004410480183771174) (lf 1826911) (lf 1826911)) (node (lf 1827007) (lf 1062964968028782628) (lf 1827007) (lf 1827007))) (node (node (lf 12953329809) (lf 6420223621556246741008) (lf 12953329809) (lf 12953329809)) (node (lf 1035941177349128326) (lf 8043735281518988918842) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66528037642281) (lf 129757338239036) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359023) (lf 828760191998033970) (lf 3359023) (lf 3359023)))) (node (node (node (lf 92918464454791) (lf 3375485) (lf 92918464454791) (lf 92918464454791)) (node (lf 7315267627) (lf 1008908577555300376) (lf 7315267627) (lf 7315267627)) (node (lf 6241820755) (lf 1004384089891045384) (lf 6241820755) (lf 6241820755)) (node (lf 16577880243) (lf 828737102253850632) (lf 16577880243) (lf 16577880243))) (node (node (lf 5570453523) (lf 1008895937198424092) (lf 5570453523) (lf 5570453523)) (node (lf 102816619585683) (lf 7896134290838605381660) (lf 102816619585683) (lf 102816619585683)) (node (lf 991257) (lf 1004413777510744084) (lf 991257) (lf 991257)) (node (lf 16980598971) (lf 945837291111579668) (lf 16980598971) (lf 16980598971))) (node (node (lf 86322065875085) (lf 1135012670153392192) (lf 86322065875085) (lf 86322065875085)) (node (lf 8389107771) (lf 7822257252446690033710) (lf 8389107771) (lf 8389107771)) (node (lf 1892581) (lf 990885382885965866) (lf 1892581) (lf 1892581)) (node (lf 17249050817) (lf 828755793683021866) (lf 17249050817) (lf 17249050817))) (node (node (lf 56628540153895) (lf 8264961079325340647440) (lf 56628540153895) (lf 56628540153895)) (node (lf 12175256455500754599946) (lf 7896161332227578953792) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1925227) (lf 1004413780866187334) (lf 1925227) (lf 1925227)) (node (lf 3522875) (lf 8117513257211776352326) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1204359) (lf 3293515) (lf 1204359) (lf 1204359)) (node (lf 57727112241189) (lf 9150666003643397701648) (lf 57727112241189) (lf 57727112241189)) (node (lf 1613965) (lf 8265105228598277226574) (lf 1613965) (lf 1613965)) (node (lf 16175177963) (lf 1062964968028889170) (lf 16175177963) (lf 16175177963))) (node (node (lf 1946263563) (lf 837759150552727568) (lf 1946263563) (lf 1946263563)) (node (lf 11068532865974057336844) (lf 1080980466318344216) (lf 11068532865974057336844) (lf 11068532865974057336844)) (node (lf 121510330785989) (lf 1004418174752014344) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712114389) (lf 990868890009763852) (lf 16712114389) (lf 16712114389))) (node (node (lf 117108525670533) (lf 1116999921246863400) (lf 117108525670533) (lf 117108525670533)) (node (lf 101717107957927) (lf 8264925063722461151272) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718605853) (lf 105015708942372) (lf 68725718605853) (lf 68725718605853)) (node (lf 139104664527069) (lf 990885382684229668) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1319067) (lf 1080983770423492698) (lf 1319067) (lf 1319067)) (node (lf 96718788228421268019740704) (lf 7600923349557583544374) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7852630117) (lf 127556167467056) (lf 7852630117) (lf 7852630117)) (node (lf 3457297) (lf 891813885987192880) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2483200005) (lf 3318163) (lf 2483200005) (lf 2483200005)) (node (lf 57728185999369) (lf 864783491727163416) (lf 57728185999369) (lf 57728185999369)) (node (lf 1843407) (lf 9298122900026426048596) (lf 1843407) (lf 1843407)) (node (lf 16040911055) (lf 7305541231908302716936) (lf 16040911055) (lf 16040911055))) (node (node (lf 5301723143) (lf 102265520603160) (lf 5301723143) (lf 5301723143)) (node (lf 3288719377) (lf 1135043453861691416) (lf 3288719377) (lf 3288719377)) (node (lf 5839151175) (lf 122604942131212) (lf 5839151175) (lf 5839151175)) (node (lf 9150697582724241866934) (lf 891789696731316236) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3825410069) (lf 1008906383028650038) (lf 3825410069) (lf 3825410069)) (node (lf 66524816023593) (lf 8855301938875533361192) (lf 66524816023593) (lf 66524816023593)) (node (lf 14832853149) (lf 122610311200804) (lf 14832853149) (lf 14832853149)) (node (lf 2105583) (lf 1062950674377408548) (lf 2105583) (lf 2105583))) (node (node (lf 2214830097) (lf 783705503086870544) (lf 2214830097) (lf 2214830097)) (node (lf 11953940565910645915652) (lf 9150593966940080570422) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040927463) (lf 1044957721445335096) (lf 16040927463) (lf 16040927463)) (node (lf 3490079) (lf 1062958370958917680) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355786375) (lf 3408241) (lf 13355786375) (lf 13355786375)) (node (lf 102816082649227) (lf 864791188308672536) (lf 102816082649227) (lf 102816082649227)) (node (lf 102157552558725185994768402) (lf 8855446081551400173658) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 17248952553) (lf 8560036922513145774088) (lf 17248952553) (lf 17248952553))) (node (node (lf 10035244966473436872712) (lf 138549404860440) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 62125695639569) (lf 7600896313666168111132) (lf 62125695639569) (lf 62125695639569)) (node (lf 991319) (lf 105013292859412) (lf 991319) (lf 991319)) (node (lf 1153058410315284664) (lf 8707773006888699510796) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14698373275) (lf 954868685058244672) (lf 14698373275) (lf 14698373275)) (node (lf 94905178124558541550600218) (lf 8855419032465845207080) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778319) (lf 1062972118746890278) (lf 778319) (lf 778319)) (node (lf 8658067569) (lf 765703199339659302) (lf 8658067569) (lf 8658067569))) (node (node (lf 303139) (lf 8043537100045640073232) (lf 303139) (lf 303139)) (node (lf 7047012421) (lf 8265105217603160948794) (lf 7047012421) (lf 7047012421)) (node (lf 132506789404841) (lf 909834883244310596) (lf 132506789404841) (lf 132506789404841)) (node (lf 3162419) (lf 945857082320977976) (lf 3162419) (lf 3162419)))) (node (node (node (lf 756683911430455428) (lf 3506557) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 4093992973) (lf 954868679756480536) (lf 4093992973) (lf 4093992973)) (node (lf 51132995625029) (lf 1004393985495842824) (lf 51132995625029) (lf 51132995625029)) (node (lf 2007157) (lf 8707745983091911983112) (lf 2007157) (lf 2007157))) (node (node (lf 14161191059) (lf 1116982328255512604) (lf 14161191059) (lf 14161191059)) (node (lf 12416606357) (lf 8265096193911231774748) (lf 12416606357) (lf 12416606357)) (node (lf 104576584825608357357961242) (lf 1004423673115541524) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846250171) (lf 1098959680723877908) (lf 16846250171) (lf 16846250171))) (node (node (lf 121506572181645) (lf 1008919579315667022) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723839311901) (lf 8855301942174068244526) (lf 68723839311901) (lf 68723839311901)) (node (lf 1876131) (lf 1099000916034355242) (lf 1876131) (lf 1876131)) (node (lf 17248952545) (lf 1044928579018031146) (lf 17248952545) (lf 17248952545))) (node (node (lf 100617059377319) (lf 8265006115321614434320) (lf 100617059377319) (lf 100617059377319)) (node (lf 14698537163) (lf 9150539929242110165056) (lf 14698537163) (lf 14698537163)) (node (lf 8255266891) (lf 990900782491205702) (lf 8255266891) (lf 8255266891)) (lf 3440961)))) (node (node (node (node (lf 1335435) (lf 3490127) (lf 1335435) (lf 1335435)) (node (lf 31338833174537) (lf 837755296490422296) (lf 31338833174537) (lf 31338833174537)) (node (lf 15906611397) (lf 8265123242996786741326) (lf 15906611397) (lf 15906611397)) (node (lf 16980484325) (lf 1062970465587028060) (lf 16980484325) (lf 16980484325))) (node (node (lf 86321394720907) (lf 1008913528579162128) (lf 86321394720907) (lf 86321394720907)) (node (lf 91277957943850287122169870) (lf 1008923970718318616) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 117112149942421) (lf 1062972116733624328) (lf 117112149942421) (lf 117112149942421)) (node (lf 9298276040563618513108) (lf 6272640659568023879692) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1237015) (lf 837765199141748782) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925158) (lf 7084369471799921393704) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718556701) (lf 107764957872164) (lf 68725718556701) (lf 68725718556701)) (node (lf 1153060609606910172) (lf 4026925092) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1826977) (lf 1080987068958376032) (lf 1826977) (lf 1826977)) (node (lf 1153027620231119008) (lf 9150449851752004452406) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7852564517) (lf 129757338239024) (lf 7852564517) (lf 7852564517)) (node (lf 3227925) (lf 108856349261872) (lf 3227925) (lf 3227925)))) (node (node (node (lf 10000343173) (lf 3473761) (lf 10000343173) (lf 10000343173)) (node (lf 128105521160329) (lf 1080956277062172696) (lf 128105521160329) (lf 128105521160329)) (node (lf 15101190289) (lf 9150593983432754987092) (lf 15101190289) (lf 15101190289)) (node (lf 1974385) (lf 747672307484622856) (lf 1974385) (lf 1974385))) (node (node (lf 11745239183) (lf 113262784528408) (lf 11745239183) (lf 11745239183)) (node (lf 62125695688745) (lf 8043537106642709839900) (lf 62125695688745) (lf 62125695688745)) (node (lf 1108007568553951430) (lf 891817738975625228) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121131113) (lf 1044912086343614476) (lf 8121131113) (lf 8121131113))) (node (node (lf 1946378251) (lf 1116999922186387510) (lf 1946378251) (lf 1946378251)) (node (lf 12416639145) (lf 8043708250025619996712) (lf 12416639145) (lf 12416639145)) (node (lf 123709890928797) (lf 129749620613156) (lf 123709890928797) (lf 123709890928797)) (node (lf 2056431) (lf 127550328635428) (lf 2056431) (lf 2056431))) (node (node (lf 4362346521) (lf 963849490866044944) (lf 4362346521) (lf 4362346521)) (node (lf 1630279) (lf 7600923351756606799930) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 108858027065404) (lf 16040911047) (lf 16040911047)) (node (lf 3260709) (lf 1062964968028782640) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13355901063) (lf 3539313) (lf 13355901063) (lf 13355901063)) (node (lf 837765199679471754) (lf 981884780365135896) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 133605092925651) (lf 9298240000213807661152) (lf 133605092925651) (lf 133605092925651)) (node (lf 7852679219) (lf 828737101985349640) (lf 7852679219) (lf 7852679219))) (node (node (lf 88520417976457) (lf 783715955829489692) (lf 88520417976457) (lf 88520417976457)) (node (lf 63225878470707) (lf 9297996768450533867548) (lf 63225878470707) (lf 63225878470707)) (node (lf 8120967253) (lf 122605479002132) (lf 8120967253) (lf 8120967253)) (node (lf 2056315) (lf 9003074034455920082956) (lf 2056315) (lf 2056315))) (node (node (lf 51129237020685) (lf 981890282822516800) (lf 51129237020685) (lf 51129237020685)) (node (lf 1126004372998078634) (lf 9298167911833444024360) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1827023) (lf 882810541734133802) (lf 1827023) (lf 1827023)) (node (lf 8658034785) (lf 91263492030502) (lf 8658034785) (lf 8658034785))) (node (node (lf 1400995) (lf 9297915697060171284496) (lf 1400995) (lf 1400995)) (node (lf 7047012361) (lf 9150593969139103825978) (lf 7047012361) (lf 7047012361)) (node (lf 136904835899561) (lf 990899676537126980) (lf 136904835899561) (lf 136904835899561)) (node (lf 3424567) (lf 1062958370958917692) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1138699) (lf 3408255) (lf 1138699) (lf 1138699)) (node (lf 3288637453) (lf 1080969471201902616) (lf 3288637453) (lf 3288637453)) (node (lf 46734814781461) (lf 860288693024784392) (lf 46734814781461) (lf 46734814781461)) (node (lf 13724936101522781798484) (lf 666609713886167052) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 14161240211) (lf 783718705078321192) (lf 14161240211) (lf 14161240211)) (node (lf 12349489300) (lf 8265105201110486532124) (lf 12349489300) (lf 12349489300)) (node (lf 138003407855771) (lf 1062972117538930708) (lf 138003407855771) (lf 138003407855771)) (node (lf 68727329366077) (lf 8117459186528457113620) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 990879889489084556) (lf 963886881576763476) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 516151) (lf 8265096203806836424750) (lf 516151) (lf 516151)) (node (lf 1892515) (lf 14965768240) (lf 1892515) (lf 1892515)) (node (lf 3162371) (lf 828755793951522858) (lf 3162371) (lf 3162371))) (node (node (lf 127005875314855) (lf 7822347307946563190800) (lf 127005875314855) (lf 127005875314855)) (node (lf 129207314800843) (lf 8265123235300205346880) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906726091) (lf 1062958370959122502) (lf 15906726091) (lf 15906726091)) (lf 3547567))))))
set_option maxRecDepth 524288 in
private def p26170 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdf41aa435786fa0d5a27bc55309ed10a62ab8428885b155c21643ef87520fba1f9c3a907e50fb61d483ec88b30eac22c4f0189163c0258fc385163d0ef61d683bc873f0e0c1cf50a983ba42a285ac1df216942861c290a0a12f02a484b50b1876642c2839c1c520e541563b39054a0d319d48345031874a40c2821c057208540961c4902485570e2415542b187120ac221ac55f0869097e0ef825e84c7077c131426183be0982280c55b0a01100e1d88402863f0e1c18f4323870e0c8a192c38706490d961c2836486bf0e141af435d870a0d72105c1dd0415081e0ee8206841b0774106426583be0992235c3b308d511961d98464840b077410243d1875e0f42263c55d098d13162ae84c489871574261431d870e0c72190c3870641403e1c2900e85eb078417a426783be099a1e9c3af07a50f3e1d783ce87970ebc1e543cd875e0f32234c3b308d112fe2ae84be89831574260439d87060e721cdc3830735159e2ac85668a13156c28445058ab61412281c55b0a05141e2ad8506a1670ebc86244638766118a848c1df2121162e2c590b2a1a3072c83b502f8aba40ba81dc3872075433e79784951e4121a6430867c8f4f21a43d342ad840a082c2e082ac8fbf21a43ef50cba19619f2866c6310cb1432e4038864a193072c1d050c780b2430c10450c580c2171c1e950c3818a030401350c19de23e840ae8ebca17f0b2416589f888cf0ecc23350bd83720da40a08166a177168c2f447b18ffe1ec285cc2cd059e276a58fc6ef06bd0ef602083bc89bf16f42f444cd89ce137c2668a9e94af18b4315858c946b295c58f8a37065a28d258fc33906662c7a52bc33b06620cdc52b50a78b7a1792593c7350e7a1c62233c67508cd29965938a6495bb429c574836715b942de7d98ef708fe3f02233c10108cd42d61d8860b0b1942ce2be801b04150d861c28360973f01540394b27973e0cd41958b26973f2ce41978b9e94cb2994520832915013fde7ff8ff7089e313a858c0f708d142be009801b00e542b62e290a8a1570bd4013825702a60d8a854c0550415118e2ad855d08c517162e285c10ea10b860ed82e0a14f0db41b98bc4a14b0a141478e86a1470ecc07b8466a1431bbc1b0439f8ede0e7a84fc3b308cd1e3e41b878ea13b00fc03c509b875e16ec1e7505b83ba16f4103501b81620dfc313876320b619243e7d01b0f9d426605882a0a12f07242a5909286c70e141b15095870a1bbc1b15093829605fa848c60b01220992157c389055d423e1c181cb073509e613c908f1d5609bc768508f9fea09ac75742799d4e3acc13c8ec0a11b0aac845c6390c6a1632773cee7026a397a844c73d0e661b6a843c035210b16641db4807906e201a3d1c8370f45420e1d2815f2062412c840c8090f4b1fc43d250118b8e404283fc5a30b7a417a83ec3830ef6413283dc77b03a20e8283cc62707020b14058829e90af21c44398856a0ef1dbc1d043958eb20dec0e38375072941d631386110c8d0e4e3ad8392a0e715443b18562a0e3073c1d0506fa0be1da43a8506d8d921b443a8506b826a123408447d790d61f5a7f6c2bf05aa27827a3cf470b3e166c7f64f479e8a165c7a35069820211aa189c37f062541561bd9054a0cf132426a8a9a85e7009c09282f30641415e1bd876320ae416c3f9906590fa1f3a831c83b0f5721cc3d550618c92406c40d505f8dd61ba42c6420983ba0822808c1dd20210e8e1c183a28a731bb429c871ea0bb189c15f8648a0b7189c0f582a0a0b31fec420c8431081415e1bf832920ab071c1cb505386fe07ac31382a1031e0c52828c04301e2009a827c3850dee18ac3a8504d83a20e8a0c1c0bf039e039a0c0c181032e060a825c495209303ac0855047829e009a36ec0e100ed1b6636e87350db141163b58718a08715d42b783cea0831bf4249867ea07f02b40b781730365213e433884ea07b1bfc33f47858f0a218c33f503b8d6a04b4190480f901e21ac4005039802a003403a5037901e21ac3dd5035802a0034819c0e100e940c62ce8039092a0eda817c6b5025a130a816c10b20571efc3d0c8530f4140a636286cb0ea1409e0cd8199055e1d1419150258c620aba811d023050209fc71c50239c5a0a1c725407d811602b203dc07d001601ea079c1390d862712078c0f301e206ca810c5a70b563d4a80fc38905593c5e2af863b08691c8e13c8f168e431c843998722a03b1cc4324887b203721f442a486d90c2202e435880e8f031e0440548258f0a2092406c6550bcd1e0e3c1880c902f204c43388228f8f21b43e342a987120aa23c4c789102d1f1643587c4a0330eb41de5017907e1e5e42d8796a02b049c0958026824b04a4092802687430e0c1d0501381620b0406b501180c2082a807c1cb074106460c8818b0dce0d5c38487e510fa21ba806c37b0729402e0378071004d40268038ea7051a3de2803c28104fe09a475750059d0e3cb413d8f0ea0073d5479782871d39400614682811d853ffe27084df09922a8a7fec199034205fa494c19b034605fa178c1dd0af60bc410648a38e761ccc0a583609127224c4b4889b058a248a449c89312520b04451489385860b644494ffb8e761ce47fcc05900ba06ca7fbcff709be13346234ff798b213246244f0188e2120c7804ff5851e0a1413c8ea69fe709e4142828b1e1d) (q (ReplayFast.packedGroup 6 0x468403c90a92022003401f91a50af215ec132811f08d604bc89e411f864e131408f81a106c20b6c17c830f104f13ac27484dd15310c3e22684b508ba142c275830f0ac606ec8da430f907a20e43ef8827061e297c50e8a670dca456a8dac4eb09d228ba8d4d071017e073c8d44151a122077c284808f02a209942c18026a35346a41cd51b389a228ea8d8c6110e1946be09684c6a3531cdc1578775067a40448d451ad8a1e28c28d4c735235146ae372908ca35312fc8d3c4eb09d2134455151a5807e00348479191067a42a407fc57904c903ee07f80fb0365468e55b84d3154946860208078a33f0a1c7a8509382fe424c0a48264a33b28bc1bc8ab6a337003400a807897b71b9c3728bdaa333407c15487370c720e8c1a3833d2151465e0e78379224e3174308841d1f49465673583d91f6d464e11d85e8a323052c0bc518f870a052c0d9518d82960d8a8c5c14d07f6141a8b9cab70a1e2aa2885c549221645cc013518984e634328c3cf1f1d6609cc7b851858116460e3008262a1cb071c87251358a8a07348494847838641e43b290650fe60e5a2f6c847226917ae2f5856f0bd9460688d917fa02e0352100c0c504020aba89bd13701a945f601e80aca2f7117426150a5a14a05928b4c63b22d145e63728708a2ef0b143235175807e01d28b9c147022205ea8b8c12d098945be3008fa48323093c0c8508d8eb242328b6d0c3055d45ae39f82aea2d3032415747d1849e41e43e88356a2cf0ff40aa8506a0d71d5c0db8611013241aa8b2c34307461cd439b9158a2c721e40b447d18fce1f428b0c04300f9457e43c8706a2bb010c056515b828613da8acc1f7055e06a4191515788ba40ba8aac5c700c20f4285fc0c9217d454e31d844aa2a3106c7d0512b870a44aa8a7c03f229b41d4013514b895240628a4c14d0a5e05fa82cc1c720b1451e07c8026a28b098c12f860b21e9450e80681690f5e1fea8a0c77920e144fe0a38149201544f60ab81b2a277051c0a48026a0ef073c83b5139829a05fa89bc7970f6544d642a8646a267174403490aaa12b052c84a5131849e3dc2897c6ad0ea144b6314842aa2571bcc1b0866f8cde1d42894c1cb224f1de41d051258c520a7a891c05700e94486376852d0e3d447e058862720d544761bb875b2019446e28e87590ac5446639f8362a22f05043738356a22b180413051138eb644468068709221f214c3fa510d80ce035a885c0ab022e05ea884c2a9055e18d4132510785a202c412780d520f244168328794a20704941915101817210b287fc51d20c543f637c8508a0c706ec168809920e6418c41f818b0f2e035287dc0b3085a0f7c32450f98c4e0b0c87590f7a1be191a87ac1570a0d21e63d88878a11b42342b150f38b7a0822878c6250855437603480d689f3050c28b86e509f1418e0dd906291031b9c4408627049e215483287e521ba0a7a0c8c6e70e1206444379065053d43be1fb90ed82ae1be4283464b820a059a322c64b0e4e1912875c1b921d31d9480650e78f321fea3e6c0bf203d0a5e80682970f9a1fe2872c7672019418e839906302d141663b3900d20b2158a871c8590c91438631283c10859437e3fe885ea1bb062c1ab50dba0ea01da86cc1430dca113c27b50d78c4a192286ac56321a7210442e50c78f36035a862c631203d42fe31d901ea15b18a415050ab81ae1e6c32450a581b21e5c3d65099904a2012434c82110d1215e42b8708a11b1c24429883aa10b405c06b508384463caa83fc1cb074541d6028805303651dfe3bf87b49093168c2f24195832a2122835c0d50c8e1e6e3cd885ea0af02cc06b50539e421674797504d88fa3baa825c63105550d563f28354a0830784855503f808640fa179c38705e50ab60ee82ac9fef13347fb50278712423280dc1dd2159404e15f90529fdb07748634a6585ae406a51ac02b20d5220e16a905691031d5c83a487f8b2e410243ec2c7217d21ee14590a490e70e0484c4871946a2992435c2d71fd9219e0ee907e87270dec1c94863874a421242dc0392105210e0ce9026906f1ddc826482d8072412a36ec03d0db90e5e1bd8396853f0e0414f43f587520fd23ffc1c32025158e2a88562862b0dfc18a41f583b207d20f9c1d903e50a861c082a087e30ea41f8431186fe0c42187c37f061d0a761c0829c83cf075c0f342e383b60b8a1c8c37b07210e3e1bd838e876f0e941db43c5874e0f1222ac3ab08a9116e1d5845a88af0eac22b44f98aa613e2215c55708551e2e3ff878a8ffb1ffc3fe47ef8ffe1fba3eac7ff0fa91e6e3ff879a832b210c0ca47af90861eba40fc843103d1fc6421882c8f33210c3cc40098fe200223e1c7f10f851e4e3f887928fb31fc43ec477f906e1dfa42cc85b10b1207642d881c8fa7216c3e947cd90b61f32429c87310e120a643988288fcf21cc3f347cb90e61f2a423c87d108d1e1e43e8786904f21f4413481b90fa206a3f2c87d0fc91f6e43e87da909b214c431483590a620d2419c8671065204e43388128f23219c3c847b990d61ee21bec86b06f9208643588208e63220c398484b90fe1cc2424c8810e61211e43d87308adb21242b64845908e15b23dcc8450ad91ede426856c8f6b212c2b641958f6e06523d9c7b503291e2e3dc81948f0f1ecc0ca40098f1600223bfc78700110df63bf800886ab) (ReplayFast.packedGroup 6 0x472669cda104fe334a13cc19d034a05fc20f900904e609e2640cc811b7b32ac68f8d2f9abe3602640ccab070e0e2482d823d1a5e32046978cab23b20f646de4d2f9a5e0f8c1c38cab0712416c11e827d18f534be1c38d2f195547d601d802f18e1357e13491d51abd47ce1c38d2f8712416c11e91d91a4a0f646384d1381d603b468991d11a5d47c668680cd194937c618091d107b237c28f7c06d07b247b66c380cd197d47ae32a85e2a3ab0e141c3838904c2475412f51e981ea0bd28f3c0e122e9479616c82c516e5478e426867ca3c319a407b84a1213d1d0e3a183850e9a0e1c1c491e10af21834106801504bd47861c28389050209d41308d5aa3bf218443f402b805a00ac66b51dd89da311a8edc4d518b103ce06680f2937326e419689baa3b30e1c1c491d78b8e018410651d58af2005410651d380ae0f426a3c807076d340e02b903296cf2d9c1998a469957340c6a38d03238a470c65551d1870a0e1c6a4c1010cea0bd26a3cd4704d235225cecc0706662e723eac627053a1f5439851c7883a19628e2c3850712465a8e1c385071244526a9c0471aa546ee2d39018a32f022c12f502b806e042481581e69aa716b48a54cab9aa60a346555177808e40628b7c5ad0779451e2d383bca25b19a485850a7870e0e24828c0550409411e3139176a01f077c0ee82aa8ce71dc42f086588cdf19cc3374ffb8dce1c2273dc627058a19225efc0b922592d5605481c902fd2cae0ab86f90a09286e3b4868f0dad1fb63b986d68fd302ec05e80268a7f14fc3f1c77305291f768738396852b07342b342938ee614ec2b34201839e04f61a691c6823f0abc8848737201d03fe1bc824f222d03ee0e780bf01f6414480f40fb839e02fc83b811f237e47248a08a1b088a0a4c05380a901f618448dd40fb8116470415281e9239202541c18c5d18be2c1c1bc8aad036a03ec1d0839b067a2ed407f91b7027a055c3f18c570f5e3fea07dc1b506f209341328bdd0c12445c0a087e90fda1f7c3d791b702d22ed428b820118ae156c07d42939656286c8a091bf088a2d6c83b811f039e47248a08a1b165602fc04591c103d246fc12680950706317462f8aad23960cf45da91b70fba1f2c5aa83a10bd61074149837923862c1a149c293052a08a47f34b558116093404a826517ba429c1b7829304520a52595c445238a472c19e8a1b039e02fc08f808b238246fc8e4838316562d7416583a1232e45bc58491c317bd2cae0e780bf023e022c8e091bf228e47148e5833d143607a404a8383074239ec59191b70fc61f743d787e716562d5405380fe96ab04f40a5815715822d540da83791ff7145c0b44b2b849a099459585790dce0dbc1058357027a3fea73dc1cf074246fc05f811f011647048e5833d0b1647248a081df0706173c85382651cf600f402a904701fd39ee08f81cf239246fc8a085eb083a39ea853c5790ae2180485351c59436073c8e49077237539ee2e78e7aa37711148dd8c60a28f286c83b914720f62ac28a3c1cf228e467619e839aa28f451c0e791c9228202fc08f808b238246fc8ce91c51436073c05f811f011647048df838320f60e8451591c3814a052c07f519da28e286c0e791c9228246fc2f5907b155e173c16583791f45451e50d91bf20f628f250dc1cf017e047c04591c1237e025483b84eb23960cf450d81bb228e290c3ac91c2a28f073c8df91c909d6450483b919d228e17ac3088ab70b9e0b2c7d1828b1e55473e7da83d91f5d451e08f80a71436472c0e791c9228213ac83b8ab506f21474559875f03760cf405f811f011647048df8095228d467650d81bb23960cf40e791c909d6450405f811f011647048df809520ee46745598ab50ebe470e28e91c2a33b286c0e7811f237e4724275914120ee17ac20e815b239e173c8ce82cb1f49473e1658fc8a14f42a48538e7aa38b09942bc85710c0242a485385d11cf5286e8e5833d039e13ac8a080bf023e47048df907714360e848e280a91461471604580bf039e0e0c0548a2d0c220b2c05380ff22de287c0ab8a290a1e47128b7c35106de45bc1324e7b9f9239ec1138f52943713ac08f91bf0152286a8e6c22b1e55472e0e7839aa3930d248e3c7750745471620e841b1f89470e1bc80a7228f073c1d080bf070603fc09e81690f5620ec2b14e719ce208cc1128f529ce33cb41168fc885cf0b9c7388f35044e3e62738c235045e3c72173ce5f1ce208a472240ff8b161ce43998ffb0366082c8a380fe824b049401382e70641470615790518e6e0e820a8c08b03be414207dc2650b06077c01380fb02a146fe0e791bc823f073c08f91bd868e0e6a8ddc4ef156146e62778aa6a36f0ccc09086a30629047e0e7811f073546a61878aaea34b469414682871e55469675f82811d3146668cc8eb105023a2a8ccc28d050e3c72764cec904fe3cda89ecf531f9209fc76e411f823e060c83887750ef202fc39b82af0ef6073c8cc90772279451e0ef8257228e0d828adc4db09ce30c289ec33d215215e42b785eb00aa01e4006803f04ca18848c8913d09de2d7462e8c6116120b2c30883791f4944f65158aaf15622ab42e683790c223f9a52fc30f155e20f626b8a9e861f13642778c4e823f060c8388775017e1cdc157805503d21ce439987350ea6073c8cc9077070646a407d839b067a))) (q (q (ReplayFast.packedGroup 6 0x1d1c3698559156215748d15033835a1ce42ac855d0e8e40cc2a384a715621b4c8d150339be203342ad84651c2a40cc555844f153540ce2328e151fee1a4484c4ff7819a15642ae855b1fee40ca84cc7410e721c6a81ece29019a1ce42ac87470da61234819ca9909a62a52811ca8b09a62a3253dc5590ab62a9c06687390e8e1b4c53d4df1883206b2231c8530e0906b66f88e1d0ab2156c2318a6d035a067c0d382fd02f937de88787049be337c467d8e291c3a15642ad846314da04642328dcb1c2a1c0423c8a9a9be338742ac855b08c629b40cf81a7020605f26dec55d0ab6351a6dac55d0ab6157c1e583cd0af200542014a7b89a62aa2231c1ad1c3a1d0439c819f034e1c7417e817d08c506b63a08739035a1c7453d4d0386420c8c17481ff0b1929ee70e85590e721d1c0d686d51c5236dc53d8d030d862aba681c5590ab629b40cf81a70a1e143454d811902f929ee2ad87390e8e06b436a8e291b6e1b0c55441ad9c3a15642ad81ad08c629b66818a6d154e14745554a6d8a22145c55844638ab2156c34d868908c638542378a93152a144451241ad9b6e38743a081ad0e72067c0d387470ab6372c1d1817f02fa046417d846506420d8470a8a6d0e3e1044704846f09e62a4a536c55b1b6a29ec536836b155536d62ac855b1b6a2ac453e8a610a260cb454a8697155d36d6287850d1506299c54d832d0d2e45ca066c55d0ab22a7c06687390e8e1b6c8d34da1817244924dfc763013a06ec14389bf0ac5366630e8658985f15742ad850f0a3230ba61bc55d0ab630dc2868c4a9b2f125423f8e291b0f357c70a4d8194960e5a550c76320e626fe8698648819b15740668a3b137e2a841658d98937f157451d844700f626fc0348c9a9497438c3fc40cd8e961ce46cc8d3b019a196420e827f1999033669d8d990aba1d2c0d88aa11b0233340668c9b04720abc52582c3068e29e26c0c281083a389a066c095036215740cf806301ce03344df4d758d7215642ae84ed061d35c602a80789acb03dc23544658aba156c2324d399a7233326afc66908c5119607b84649a8f0ecc8344cad998242cc6564d4380ae0f3269cc55d0abe0f5c66083e5079a015c63445458eda151414a4d2f8a1e2bd2692c6f902ae0d8a68fc37706e229a2689c75b0dca4442330c6610dce0b8a684c1dd0485340e51491ad1455339e24e83bc99af1dc436d435186a209920f9c04f03e5334e3768500997f478c2b64caf8d321c6a655c6b5235d1f1e84c83b68f7b1f1c3de4ca58f82201c650c03b0b420eda64cc4ef1611324e0ec81ed03de1dfa645c7870fe532160dc91428fb303bc33184588f6f00f468147a185c61f643db40838ec20e5a026c10b0f4220141db400983b2020c0268008990303dc08e4c7b8b021a7a635c4f308b1067601d819c948b01d4120478f8b4647aa3c6c4810cba40f23a1c32d067229120cec19d03cd06ae070807a833b351c3e0406d810213cc1f9402b80560ed40368cab0e8606ac0ce474399564754036827f04e6356a015c06d005632ac8ec91d51b7a1d0c13483d71ac91d0e0158cab23b20f5c6c3419d995647540368caf04ea06720d5c423081e1d0c0ce40f3807a40ca015c02b1956365c036826923aa35c2036c0f300da06aa181c2b7059a2dda079c0f3194a34f4181827b1a110c0e8ea8caa84f301548ba40f380da105468f406d805632ac8ec8d3907ae3492016c2c505b2291a015ccab23b20e1c1c4905b0b7a08f411d820f041a002c025802d01e634946388d1719ae00ac0998d1300da1e343d0810904f247cc68f427988da46ea036c06d07b247c40d5c4171a3d03ce07985a10b36067665591d5033a36046cd8d5b084609cc659419d9956475413f82691abe32bc2118d7481e70e1c655838920b608f4016819d041e03cc0f3419d806e00ac63540f381e600b46558387071216f4106800b20b608ec11e91d90f821e8c0ce8c8b18d600dc0d541af8cd2427a0d5cca10b4a31ac63f83d5190a4064236849d192604dc0d5419d8f82201c3c7802d19560e1c1c485bd041a012c82d820f23b200ac0ce81af076e0f646738133092247bc20d8df6835f32ac01687c1033a0e1c1c4905b005616f4106804b041e4764697878f02720f7420b91ed00d906ae0768108833b0e1c1c4905b047647641ee8db481e700b41c38cab0712416c10780f30056079c01680f30f82201c0ce8cab23b240c41ec8ce6833b06ac20985a70cee0e1c655838920b608ec01685bd041a002c18191d1095e4062079c02d19560e1c1c4905b041e08f4635803703ce1f044039031033a3212016c38719560e2482d820f047a09e4640859f01e600b46428c7b23ea079c3e08807076e123c64c84190836408a016c2791902167c1c38cab0712416c107802d03ce320401680f304f2167c33b8cab070e0e2482d823b23b21f0440381ab076e11f46f841ab9a5e32aa079c27901e6067639d8749070e32ac1c4905b047619dc36b81ab047a476426285a70b7a31fc36191a70bc6110c8d440f38e761d241c38cab0712416c11d82790cee1b5c0ce823d23b206bc20b80e707ba36d46c380f3197d320665583870712416c11e91d91a4a0f74638427999560e1c1c485bd041a002c64085a704f2452c6a14279870e32ac1c485bd041a002c640801723aa105c66984a904f2) (ReplayFast.packedGroup 6 0x3ffc2678c4e95eb189405987fb0ff21e6440f885921f6035a555c6330b1929ee16280b122fe41ca4dfc6110eae191a3bdc1d10ef6159a46cc08b04c9235639b873f0e31213e3b486d290731a5c36c482d828606ec0b4482b865a0cac55748238ffa415240ace0d084235da170c65f05c11fbe0768c6a8f43015403a479f85ae035a3c9c037205a079a3c8c3db06a1042e2ae855f02150d461a883e70f250d463bf8d2906a203843c8827f1b150d462ac855f08961dfc694874b0e72172c6c58659083a09fc3c842e38502352a0edc7d703b61ee417185ef06a1042601b81088f2715742af8c8d216631da3c8c55d0abe32b23c4c08b04c51c9e25b8c488d7f34e465e466180aa46822d9ce2b1c461c0c6e845939c1613cc70c448d883a3322216c0ef0cc61e82018c031081212342168031084209ec685454f8dfa19e2246c009006236d41ed8e00885b00c413f8009085a36d46c5442d880a0f5c6c24031885a09fc018842d0832114e1468d9e885b00c4004842d08a60f842098de888a71064018442d850e3442206c60104c9042e68390b31a5100c6018804b80120f9c1ed8c6f0efe33aa018c0310096042c206845300121ce43a386d3092e10b427983e707b611ce64b877f1be9114e02580310216103424b80090d7e15642ae855b1c3613cc27484d7188d103600483e707b60fae648877f1bdd001e27983a900da20543c488250f6a001c22c410b809600c400487390e8e1b4c1f58dd91bd61afc2068d4f021610b62ac855d0ab6312462c84d51551042e2d981d90d7e12142c883a909e6377405b810b0cb632fa206c55d0abe42cc1ed8dd487d70f8400441ad807e08e46b8410b8ab215742af83eb184e306c26a842c816f15742ad8d64813b015c84e404b9a6e09fc6c94031801202746af80b7021600c47088de108e2027400480b7021606b40188de1006a164c04083b7100210346af8e110752012c07782fb1b59012e004837d00960f5c6fd404b809615742af83cc881b075c69b4031806211bc6af84831bb900c60d68d5f006213cc20644118c021882206cd3304fe363a018c55b012a067c0d3803102fe2bd2018cd5f02c600c468e41ad9b860a24696410b8b5a45da05bcd5f012a067c0d3855b19ee33bc0bd8cf309e602dc2378af4816f33dc0b18ce2813b027466d827f19bd02d627987d8813b1284254846d001202746918d371a6634b42c98035076e13cc40088210fb20bec68a409d894212a42368009006300cc2ca82891b7637246e28dc309e60edc40088210fb20bec6d340098012114c6f24009882e00c4004849d1c2a02d42548cfb026a326c3bf8dfd096e128c70e85590aba067c0d38ccd02f6057c2758afe806300242298de50b5a1c9c00484531bca16b405a8135077a326a004c0310012105c6f24031801237940d68ccd016e208c01884051c1100c601884131c3900c6040877f1bfa0e9c02083ad016a15742ad84f31c2a41a424b8daf19f6076c075803102be04dc0858db70f3a1e7c1be87910096013c04e8d51019608e403940b7816e382400484051bc902de64d80091bca02dc70e80b5104604d42798cfb092e385205bc009016d06b671481ad091a33ea0d6ce29092e11cc70a40099c520024236840c8013002401d8d3a801338a4004865d104616741db8805109a02d42ac855d082219fc0d68e1d09b613b48ad85490f262bfa208ce29001219742ce90cb076d06b627986fd1c12389c21084111ae606b46664009904638a42ce83b7100a213440087d7101202d4632855d0a9e156c70a83b320d236bc32f800919f6119424d867d1c3a38a432f80b509b613b42ac855d0cfe145c08c8afe8013197c3d2859d074a20b4075867f0cfa06d40a1866105c60b8428b84f706e20484415882f0fbe1fbc3c591b70012445a411c0b50e7215642ae87470ab61b4c41191db1891208e2ac855d0ab6136c8ee481d8cbe19fa3d9c80f10c500062f88823104a204c40283f30002218a206c49508fa103467d4785893a357a3bfc55d0abe350a25cc7851009114e25c84528e4f45dc67d4497893e1192229c3d51bf911462ac855b15fa30ec2888c408843156c2af841f8122182c20141ad84e634ea066c015015902d6066841f1b0e02d406685590ab606b437d854d033e069c2108179083606b2210c7470e7203347fb86db05fa107e06687390e8e40f43698cfb1fee10362328e14819b06b4066855d0abe1c9c1d684a50946125c210841f081a33ec7148a7b1c2a33347138e0908a20eac22984b7006202042f885971bfa42cc1e583cd1aa216c402581d90efd1c9e06684d10e4d11462ae855b08a2197c70a90691b5d1c9e39387470e721b4c066855909ae2aba3c9c3791b951c9e6f281ad019a126470a84b71bfa12e62ae855f07c60f3402b8c9a885b15642af9022816b06b4216854b016a40cc67d8df11c4e142c2ac855f080e106c2098e09199a37942f88031010216646cb83b7152a28945428809100605743c9884f0c26418c31289be885b02d48198cfb035a2a6c6cb80b78826379205ad03319f637c471381ad0a16033463285590a9e156c2af846d0a8e152455588d511b22a3c5588a31028606ec84c84a30932379470a803910c603b425b84b9100202d43c387b31072207421687270ac502d605a80b706f942660d685470e72)) (q (ReplayFast.packedGroup 6 0x362c7b5821108562d6c561841b0e7e1cdc38f8fe50a3a2d8a215c2cf166a2aec20d873f0e6e1c7c7f2851d16750616054909e82db10ac81b83f282d705ac0c2816ca13f037c84f911184fa0a0413f8ed0a13f10b484f887d085a15bc39f8737067a4444005800d0416445c17c83a1032e066c1b09108a22f10b419e887d222201141a485eb0b5d44463a68737074243240cd807d015a0aa400a82aca1ff0f3c06282a89bcb39240308de4a1f740e4225863b04c543e616782d113f543d60a7900aa1c708cc10c8f0aa1b32e3c15b8a16a19727741688b60a1731cdc3a286d6a13f41f484cd15310f9274e16882cb13a50c0e18182cf05a20ae44f05087867629fa840c05d04152c9651f8b3706562c92819cf532066392a548c4d709c62a42816ce15058e0b2c6035021a04240b21dcc3b90b5d41a620d8566a093285c1668c06a0370f847474f55947e2d2c2708b5a90fb406c16882b90596273a216cf5510fa0b3c2164ff79fee0b3c15c82cb162140f65ad84eb147d3fde7fb8b37056a2c62724c061041138fe71f821d1c9140ce1f28f44a05b3c6c1368e9a98130304604502396960b245045021850e09bc742501ba036276c15989e6a0370adc1648b1886070c0c4fc82b513cd3fde16382b316ed3d567fb887d13b50c3e1878c3e832b1a8c0908194819b002c0664e119ea638447a54f43886201841e74e298e6e1d1434a85df0da9388e29d877a9813022c15449fd8352039a2c7c1cf07450a9e2a3871881bf15d42b8873f0e6e163c06f8c09050a09bc6e48f3f1e663c4c2d2808b0e36098c15282a713fa388c142826f1e2615c46e4808b04c60a9478482190b4a3d0c39f87370e3638a24fec39d059e0b443088f5513fa03841204c09981216941428f3e98130a14604417985ee05e2604c73f0e6e1c6c79f8f430b4e3ce46e48c09047e404e1f18e46981309bc78985710116098c1528f090e6e3d5460483a12192073c8be8e47043638a67148b6298131cdc7aa8e2916c60b1c6044e298dfa38a27ffc05721353fde16682c9166d3d5616782d10c220b2c4ef907116753cc61ec8f3a9c53106c79e4dcb817e27260e480a901cd037e2c785750ae23d046e580df139209ac6e48f1b0116098c15382a51c47090401e874d0e960c1c18080f52016009c029903e9393163c7a08dcb01be3cdc1c68737073a1cfc38d826b1e36362c786821913922cda6e5c5a51ea5037e2c780df20423d147a9823f1b5b0f8c7254d87817e0aa206fc73f0e6e1c6c7a085750ae209ac6e48f1b011623646c582631e1a27246e5835905d6361c6d782c701bd361e1358f1b1b92022c86480fb22fa392c10d8dac81bf1d343a58b3710fa086c725803d01be45324e4cdc90e6e0b2c6c389c88b1f15c439b85cb0b1e0e747118641050a09bc71485ad1e7237247998f13011608cc13182a504862cdc85c83e501c2391a714ce230b1e09bc14286410b9615c439b87450daa37247a18f331e26022c360823304c62d8415282429c4f2cdc5b08339147d388e39b858f073a172c2b88e230b5a3d147a08dc91e6e09ac119838d1e36022c13182a504862cdc16883e513a203847254e238e6e163c1ce85cb0e8a1b547a08f371eaa09ac119838d0d823c6c59c8c0704860a9470ec2cf05722de270acb61059e2ce2708c3d71e89382e152863c9c13065c0d180e69bfb07240bc4dfb87ae3b326f8c057079d372e39f873706c2065c0a583a11b5e0b1c604837915cd36be5b18375166d163e2e585710e7e36bc2c7828504de37247898417011623642d78263054a0914070917d02960be41b0458f8b96163c6e48f410836105c6e54de58c7631aa6f0c43b0c79372e2d78f511e8a0bf4772803909220edc84082fd05f23b94798849102c241226d7cdaf1b93372414282831d35372674682871e8136de21890429b1715c42b78d8a9b5f15c439f87370836102c38f8daf050a09ac78d808b04c60a94786821d1b0e27246d6cb6306f22b0a4e4c2cf05a236b41d081cf13be0de44e44daf8e7e1cdc38f8f3d1e8219041378f130116236413182a51e1208746c38b631586145c87a8b569b5b2cec1bc8aba9b2f072407342e181d60b826c5c2a5041200541314caf8e7e1cdc6574d87815242e48648b37085b0b444e843ab875610b26b9c2c5223d0bce2c382f28a9f165c2a74d658a1e46aa6afd1a5227935463ab91b099e71d9487c488186de2202646d0a72035309e15b8cf294f716dc64644cd899a309a416c1c514f51fbe288882c88f711ec3f74c37806a0eda617cc2f186d211e16c88469a970de487f41fd8a2a4362094c12903f9339e2d68ce69a7714dc8c54d398372447268ec1cd229120de0dd911a874b0e948434383870620da198c3310d46404a67dc4a1225933de3c88d5099e70acc4464cef8022004c52b4ce385ce08941198e4899bf1ad48b84ccd8b6e16e43a843138d460c4a664c14d0a0932fe020807499371bc464d4cbd80be0f32656c1a1033205ea64dc14d08c214dc2824c8d8bf6168c2c64c77847e01ea637c5490a6e11a2635c5bf079d31963a687450aba04ac2628c4f80b606ca0fec1fd064526861188237846e4732462c8c51882139455848c589ba13ac54d40bd839202f40d948c385ee05f241ec8c3118a1632187c6b9061e20f24c6c98d09aa2682613cfff155e) (ReplayFast.packedGroup 6 0x3ec1a38a16942703ec16884ef22a618c45098f871fd13a06140827f1d01454e31884eb22a613a455982cf1501454e07d86310ac2454a8ccc26f1e253b268cc8ec8a3f31a2438e488f911e0b4448a4a179fd2285a811c745025a408c65583af211607740f08324a04718d431c87450766469484581dd0649274e4e99022a3ef0d2483e4f438b7e3d0a8fac5b70bcd47ce0ee8240a3e315ec2c0863c91ab152c30e88d4a3df054c13151ed88be130a8f5c73723d6065c1d051eb8c561cfc1b0836303c20bb4131802114ad395e28f8e56a3c7160c31e51dd8bf618828edc14b05ca0d828ecc1dd03c20c7a8e8c6050f11473639f87370a8e1c728ddc5b70bc52aae34b86d68c6f18dc55551b185da0d828d7c1d1027946b6021811ca357130c25f812b079d46a61d983af097d0ba617482e52116008488451a583c20ecc33a858ca2cb0d0c8b2884383ee210a8d1c2e90641463e0ef81dd1b0d45fe80a84c499c7338c11882e6a2e337c4708502d8a6a141a810d02105920acc4f4502196360adc4ee4127898a049c25f5007811a098a72bc70710f321e40b342c7858e0acc72b42c796ea0b1c58b4f0b83d2090a72bc2b5166938a671482c705662de2714cb1b056a2ce206fc2290422395a068c0d1088e037a0cac141032908d611a821b044e3c2a068c0df0886034255dd0072041034655d80df0c62034471480df0c622aec06884eb195d38a64fb82b513c932be4db82b51375034655d80df01a218c416682b7148e2dd465784ed16f132be1a58e289577034455cc73722e5034606f863101a2278655c8abb058e0acc4f04abb9572273c15a89d095730b2416682b71621034606f863101a22ae415989b701be18c455d89e9162713b422189e4957303444da80df1576277422184ed13b1277e172903a81a3037c894862f0c620adc1648a3316262ae40de8067016602640688797107e18c48948ab90c3632bc4ef883708862c5a58ec12d06492aee2ed86952059277e58e82b713bd037e8b880df15761cdc8bf858f01f60d1c8c5ca4f056628fa8bfc73713860b248b98a3ea2e3037c55d873722e2432c8b9c347073945c62c780fb068e450e16582b91465432e16582d1136930266049108a05b1cdc3a283490da93fa616590ca81bf2aec7f481d101be1cdc8a14a1796c20b2450b4fe981be168c55d902d1fd216a48b891489d5345cc74582691d5145ce13f826d1e21426650882b7171140b655d80df0e6e40b40e89142a05b40b47f4d0991fd22aea816cabb01be168c2d4902d09de45c47c3915322c545c639b8745069a1b528b1c2b905a227a288dc2d105722792816c7371b162aee8b1911b205a2aec1638a3ea2c740b455d8a7ea05b446c06f85a30b521d1439b86d309de40b28a6c1970a09446e06f85a30b521cdc3a2911b229a2aec8b8916314fd45c655d914d088a456a8b1c2cd1385456e55984e91559453606f914d0b4616a43a287372235453655d9149088a41262779048a29713bc2728c42a29313ac71c4bbb86720cac5dd51438832159a55dc2cf157544b629e84b495772aec21682cb146e0b2c275844516692aee16780df0b4616a439b87450da62aec87c82d1137543e627790f89577111455d4127824e11a255dc0df0b4616a43a28737059e2aec88d912ca27b3cec1eb8f38a25b29f4892c4ef18052aee06f85a30b521cdc3a2911b1575447e0fb833f04852aee16784eb09d22a02215cabb0855446e1a586d4a1f70b94850503783420c92189c12106253b762758c029da713bc2748a7c95770ae416784eb16e9037e06f85772235037e06f857701c22aea6c5c3470b1d06160c2842b85720b3c523418594fe0ad452740df9b1615dc06f818508560914140827d0b4e39d434ec3e31fb910ae14082690d3a08ec2154e5d80760eda215c2a5085538e62778c5c9b1715dc06f827f04d20a040c285710ade362c122842b0f123d0c76e442b8ade10ac72e4d8b8ae215bc31e857701be09fc13482810b4e15c46c587891c7243ec769469d849609042d382a50ade40da215cf4308550ee634e83b8878b16d41e2511182ae053c2344abb81be2aec888511d825a0c8a87dc43107b23b527c6c03b03cd3e2600b80749dbb3b7471c83df1da92aee0c280df157615c42b790fb050209a47c6863d0f1239742188f88a1f71cdc81c90c922f9362e2188d8a9f1b18ec2258f87868e41f255dc18501be09f414082690606447487d83030c7609a41408f8d049609042d382a503f239747c38c6b15753e3613482810606105c7c682450bbe412488f82cd09de270a88fc4ef14fd447618180df04d20a0413e8185059e0b4489290fba23e15c411c874b223a43ec7c251258ade105c8928241054a40da892c4171f1a09142ef89fb09de26ea7c6c23b054a3e3472e83e51f0d405e80b80d083e716d40f9511f807a1d343a58075207201440fc8053048640fc2d28306a23b00f403a903900a2014c8be9109039a463a414c8290fe906160c2911ba222037a81ec4452079427e2758b5a830b061484f8fe98ae215bc07d8de09f133e241ef83d91f1a169c7c34e798286458c8bc4185a13e11140c24e779fd239e41ea8e769fd30f8c1ee8fe888573e241ef8f8c830b037c0c2842aa22f28dc26a8b30a06f3d0c6c5ce5d1f0e2aee1ec8f88885709a4140827d1f0a)))) (q (q (q (ReplayFast.packedGroup 6 0x9cc7b94f4785f21c6a33ace8f07b23a42080c675020116662cc8f46a1a70f947ee4aa395462b92153c73f0e6e1a6c153500b9f2a3e5c1ec8e5e9fe746547d84b95972a3ed41ea8fae972b0f6c1f08fa896e32e545b845af8d3216ba7bace6907c63eba70ecf2b1eee09d47e44bb79ee609d47904b979e4609d47ba4b959fe63de41388f2c899b2edc2664b719ee23e9413a8f1e95a71cfc39b871e94971d9452590ea95470db45e14a1d86662e5a3f5ca1d15a51f4e3f587d31b41133655184cc96273b447c282731e81287619c8a1c93f7173432449f38e8a16fc8d58b8e9057071c0df88c88ec320ac5ca833914c1051e39f8737088a051c31c863b231e10644f980711be21d844fd86910e3927ee010874513f51d8620c861f028e463c3b0908a93e7051c05f841d081210648c7861d088a1cdc3a28e0913e62c4c55cc34b2195291e152824093e718ec30f8745148e09141528b7101261d84845801313f51d8639f873723f1051e3b0861d0152152c5aa843b0292051c7048ab91c3a402a3b0c61d088a1cdc6c585fb0c1e1d3439f874b087647c455c8e1d0c7a29ec2e28a470486065419f8761142d209e41389f3152a138c55750718eca0e5a826c4c514bd405e3b286469ddf41347774edda1a61912769cbb506562ab2584c0f50239291e39b8745069643d250bced3148d0c5618a8a170539291e76e8a808ec32edc3b086230e8a291c58487f90ece216432390708ec3405c274862316121d841cb87f910b2191c8a48aaca2372164321510986e60d9c56d50f98e6e1d1487ac6910da9432e34886d6a133437c8744b0996120dcc5c58c5d19e62c22681c33f23b2340a80bc339065a405a586cb1f23de4282523cbb7161a0c9c84c8a4715ba43948748c5ca1332b4c5ca837321c941c68a48ab2961b0e3c1cb87651619405e2748a60961b0dcc5864bb7954606fc0dc8a2a90f321e41b5837715b521e65f0836916151c2637381410e1113de37281430a2e13da384c8790e112b4e569832b145d2e564158bb683eb29c41958b94809f013c0fa464b8a3e192a527c1990acd285e3e987e093f72c6c52f49f7858a2dfa4f8d1e517ea0b045c049eb93ea282416189e28d170bfc180868b02391e8601e87a093cb405c2b14101820211a24e2c2e5142e0d821e2c04f0789270e01e80749373270c4dc8339066627aa4e1c9fb138a0cac4f849bb8c9a2c4a4dbc9bb136e0b644fb49bb93ca28424dbcc0105822e22016c9c3005a26ec16189b693ef0b145ba49c394fe270c1608a4e93cb279416189f693e713bc4f9504981ee12aa50eca21065a287252aca69065a29520bcc14b02f20d82810c15321e93fa64d5896b058624aa70ec57f0b0a18f261acae517860dc46024bcd86d22f325ddc69b0e39298e531832d14fd2e765dd8b9c9547071c0dd81c114412a4654884d909de139461a4a9195222a642658aa299df337c52f4caf8b4a46ea61fc5a723752e3e2df83ca93fb06644fe4b7180c231aa52fd1a714bd0bce09482f2963746a48bf44cd94fa06d4572430f899a209c1874b138b4646ea565c74d0e7e1d2c39b8ccd237615c431e4ab98afa478a509c089010e06ca4ecc045015926d602d83ce8fcf1814131442b85023e120caca13032a26d42159143231510ae5098195136a1cdc3f38d8b030906563f38a130856276415989b515723fdc0ca8b60957326d44ec82b50e6e1f9c6c5842b180e11142768c00948f0b948508a1783420c824f9c4eb09ca30fa4f7c01d023927a6298850093b326d42158a13171e1f9c2228a16832b11140ca49b5888e1f9e50987370fce249c4ec82b7056645cc4da49d994261f9c4db82c914662ae4493ccaf056e0b3452347e794261f9c181884b124e0adc15a84ed088627da493c30310962c4c18182cd124e110c5ba492789da212e42589e9059a2de2425c2b7056a27ea3f3c7370fce45cc81047e7a0f606521a1c34710f906561a19077032a0adc159873709da45cc4ec4343832a284c2768343228218bc15b82b30702034439b86230e8a285444f889d140a27643aa8a570aae43241a391eb139a0e8c4f9819901fe1b9c8d187e713de1a8c425434389da0654159842b14261cdc84c8d8b16b506565098737032a41dc1ce834709da38720cac73720e210ac5098195064e0ccc39b83a30332034450b834309da2daa1a1c74523b2468c52b84ed124d06562158a130e6e06541a184ed22522b221a1d0c9159506561a180d10c4606d450b862f23d613b44f28b8d16fa2dac5b887550dce155c059837f03290d0e39b8cef16360d0a70ec9e505922c5a58dd129163533be0ad8a171637034439b874523d60cf47c383a323b206648d18cef14ae00840568ea8942f13b45c44343959621f40e58343074510ae5098a1705720b2c39b842b1636362c70e4f878c0a0982215c42b1426111450b442b942610ac39b8a170b1e0ae416584e9068e2c5a50bc63f10fa0c0c8b184ed1f0e446a509c63122a6284c50b8fe914fe2ab4166844513853fa650b8a1322a60b3c1688a7d088a26ea71cc015018a442250bce39088a18c450b8a13209138e650b91530c6238e250bca17088a0b3c50991532249285e87c8a1381f6284c8a98631142e2ab44e1907d05920d1c51f4a179426454c16890cb1f0e2702509c63122a613bc5098c5d20fa) (ReplayFast.packedGroup 6 0x49260088023023927be00689eea03316e4356858c808f011c24f9018a47f48fc6905247807e448a2fcc04520310fd62ff858c810b155c2a980850bf20fd2922c5550aa22f5c1b78c50a48709fc6ce523187da48c491c520b8ee2482a920c017023948fe13f8d82a46f155c2a99236a47b05dc8ae523b892a000a858c49b216148e62a985510dfa14821f6c5570aa617c41f6523781020fba91ac15f0a4548ce1f79231901620c2917c0f7004d48b63b7839ca45717c41f95217870e1aac3a842cd859a485a913c061244d48a62ed85d50b193fe67fc820ca44f171c1e752258d621312911c3d51cc9488610590248ce319c43368750a43f426c2dd89b500c2409290ec6670cca1d4290dc23b09bd48660db8379013205a290bc1c3242b0dd480650dd85a6070c86e50ad817242b2909c5a30bc5484635386a50b19483e3b287ff0f3639ea382c72b0e0948363ba834920fd1f760e187dca4171aa436947dd8fba035a904c2d920e13dd63ba858e8803100421a4b198ed21c62292c6a90989124e24990310c9e1492055c115015606024e7c9cf1632276c1608b3693e33f1c2418fb293d727c44f5498d9eea08b61f383e11cc5088e4c68223045a0884782520787962e3c902c5c30ea10a8605c82a0a40733342f14b11a32a17aa4e8c5bd0481273e4e882d90586273a4e8cb11058a2742900d155055e18ec5c750c3a01e009c8618055055d3d9e10882251ecd47e60ee82b0a3db004400c8076a3c70ec41d68424a347070c3b28af520190a8631386470f9e0a824fdc75d13f531ee2d48c7b0c41465612085bd0bc545fe2bd85e29de315ec4da4237846e3eb47e384951de144962b785790c4126367cc898d1e3939e60db8379013239e286bc5fd0c410b5616a90d6a23b0d241ce51018e7e1ccc32c50f78a8e1c821c8c5d70bba417a086c7910011041e3b290f70721000e0868003020d43e62dd85e6a107057c0b18ee894c30cd41948a60986b2b845df837117d921e643c8c34857f0afc8ca50238ba219123c6c5970f19220615c888085d31814174500582ee420a2ccc60f0b313fd635691ec9ec31dbc8b94e498d5e468a189c3330625379631491009a771ad488e4b138b8e3922438c6f51a751f561c087d484133e645898f94828f0824892814722fd17067648f9b1e3a0a3475842239ec2084c7954147888a08240a38223046a10547bc90f9032a1d147fa85c110e2447452f45c18b8237945ca4ff58e7e1d2c39b8f1d1f32297c8c582171eba32342e08de519bd3de632691e296270f5c7cb498d842e3d724c3c335066e2a62104c447041123464c3898d11a1261e58988c909b6261a589c4ed09a620f2548c28f162508267fa82231ef2051c83b86910d362a4434886890d320d3c0969023041240128d3c5b70b4e179a874c73f0e6e1c6a7fac73f0e6e3de438d428f9fea0a3c74682751d550a3e146828ea16f004400c80789ef310ec0a391e304463e0c30f90e9077a3de27c1c05718d53de63a28ab9032a2e527a3c5b70c793bde79f8ecf04e63e0a777c4e11199082602a82089067068428248038a42193e41988028c5b2dbc5b98369158d120674182771e050a9e2408eef216d08de11b8ef7091e3baa11bc49309223eca111c1470e8a0a9c11b8651157211248a089fd0c9e18b41918871032a3e6472f8f5d0446462a316c745157218c43168de519de4352327c2370c620a9c3278f4715772aec7c38f78a00b0d0439f87370e8a1c6c802834ea1ab170410342bf857e0aec16a8b889ed31d8c86a864681bf037c7b45195a32a2cd2519ca3f146e0b0c5194e9f9d3e41c2804c2e5163d382e2678b4e95a7469c59b42e98b82382a11bc44505d22b4c89282e9028e17ac0ca823695a70ba48928147231516be71883e31d690ba617486910e7e1cdc8fc871a85d341dc15389fd032a051c2f5900923f22b4c3a28f870826077c7a382a50b5e02fc1a782e90649402639f873723f24024348871aa3ff0f8c7d85009a3f22b4c0a385eb032a4022757c2891d5d40267358fc908260f947d8500585f20c927c3d00504ea40227bccec11e5a09cc7bc4f478e7e1cdc7a3428f84f60a3c7894f478c0a3e1c7a38b0ca3f31d140a391e31572065420a83df0bf61cfc39b83af0b7e10c463580190c3e10648fc858ca2132b742748aa3a2122a8a8fec4190e3947ee56283731671473625a8826a1d31a6c8e650df9d3e43a280bcf991f2a0f9472f4e9fa1be405a71fc28904e23a7a717c2711c5d08d60e7839e81bf08d406f8e3e9c9f08ac7274b09860e2c241804317860e0c5c18251f1843e3c12104c5c10411414e829859f0b423eca841c043093632027b4c22f1cd23da4721422f845e420c782422f845e08547b0423785ce08dc8f7ce69045a390a240d0b7090212547d54f69845e085c7274e559ed239cc72382171ca93da67b48f3f04463c227b4c215045e3da28f5ce6b23cb390c13a8e58854f107439f8737088a0a9c20d87190d22209a8f1c5b7239f168c2f342bf98020afc5ba51a7965a0da4561519596b60b0c58b43df87be39a473283d71cc50f7e8e783df07ca3ea28c5d18b231f13a42758a40a31728f42778b5c95731a444274147828e2ae48bfc2a722a711144134a59865a296255cc7370e8a2ae2892c7370e8a432a875cf23051a3ada7b9cf211d6a)) (q (ReplayFast.packedGroup 6 0xeb41d9869709551eb60db87ad0f561e5c41d8837122225dc4cf80b305ae035236fc01b0aea160c1d68013075e20bc8f1928d0dbe23743108655059201dc1ef46dfa51a478c41781b72522246c30785750b060ec41d9862108860de44888d6510d6243436f8500a523478c417801b00264a4432a807705920eb41d783dea5234a348f185750b061882947c733074138be7198e2f1c59223e164888ea51b478c30e8f5320f6112a945c0210b061cfc3778265203d45ce1d883b319a520be1d683b1084a20bc3bc9172905f15d42c187b19ec21882325c82f0f62192a350c3af07661a8c3508933195625727c5cf8b2513110c943c965250b13ac45e51d380d20b247184f8b913625a41688f8a8c97192c45e4f8b91363e2c03388bc9f17226c7c58968a11b43844ae4f8b9ea6255431280b31f16035c3ca87991036217487089fb12ba3d444b64f8b837a22f27a9c63b1ea51b964a386e521fa25827a9c3af0762032421a4f518d5246a278bc4dd09ca232a391cf170e463d4278bc27105163e2a3bbc777052931ae85086ef05f61c725c5c0c91e2d2c5e2b7857b0baa420a519c439244d277e1a089de8e2313ac52146dd80ae10fc2e9d16918d60aba2b0c7150e221d4221fc43b244d087610e9227087601ea192c6950db1087610e805722d231ac15780bf00f5087610e807a857f19c4234422985ca0c9210ec43f0ac20afc8c5805723361b745198b13043a08a2220c56f1e05087613f826d050e08747a9443f80ae466c36e8a33057e2c4c21f822908760f3c2bc8263088a0acc13f826d1716174c78c443fa11a10fc2208b16a11b42342238b16a11b466c02b83cf0af2098c2b782bf0dba2c4c224928120ee188455d4b1796b60ae458b4ffb86d63fea519c2bf0bd611047ff42bf857e10ec7ff42bf81ca472415f486b8a3a06ec84642bf90d6111c2228a33057d438e21d8d429e6b4494781c43b1be13a962e186a923a521ae0708b1310d608a253bca7721c63cd2435c27f04da0a1c7a9919b043b460c781821d1e3108a6114821110d508a675282291d0528ce2758a32a50717ec2fe8750a5034a047fb49f993f20e828e0c19903524702940c42d032a49ea31ad08b0b1a180480f425b84b618d43e6527f8502372293ec66908d13db63a287370db51a36341868d0b190f4e2e186a907a53d4e7a9821d04523c327a9cf5304223db27b3c54709692dde35484c293cf0abc81280d123b90236300808c90d7087474c42bb90d60aec4f349f983360aba15dc2bd057627e24f3c9e705a62dda79aca771e0e087479a4a7784523d9a0bcc17914ed02362068261011a0aba93dc0bf055d49e693c827d1b9149e643d8f2d05123b0258ec6b5163949de37b83648a7b14f43b68566a4eb10bc91352738bb64842938c57b0ae6178a937c42f079d439e87380d2a45f05041b88168a363123c61b512f8aba44ba8a1c57b0ae617a2559cab30c222ada89ac2d921bd44763088f68a23708f44dd82ae830f2e7455940d9807e48ba069c0d3030e0362839c37f02421e2a76ec1a106c139e63ad81430a2e32124e9c6ef0eda44d438fc41d0e3d05e60bc8a990fc31dd488e479b8d221bbc38e84190e3505e60bc86b9104d0a763088e7882f30a744de87e1152e0b440bc8a25013206dc21b8a850166189406a879b13f51f8635c839f8886209a188c77907390b2e37991b0853b03ec3ea8a99053a09340bc8a251492093c53591411a4a2a5c549875d0c4e0ae41888a9b05960de430891bf22f228e443a85cf22350c468a08a970c4e1f5454c875d053a09340e7876f20121bbc58f839f1b16296c16d82f9064e28e40f586a30e36173c188860f22361f823eac1cf2391190e3bc858e853b0a740e7919c853b0a7483b8a9a853b450454b829d057203ec52442cb82f20b2c512429d94b6450454b91bf147218443ab81cf239203ec54c8a490b9e07ac313829d0f9e190a165c51d088a2a520bcc179241a2a620bcc2cb01f6434454d817914d60dbc35c81cb073644a41a38a9713a628e43088fa50b9e44944248fa28597434454d817914d61b9c3aa81cb1492093c1cd912920f60cf41a38a97152a296c51c91430aa21a8c0f587d482f3072c1cd9129068e28e40a590d11536072c54b86110b9e0b2c864907b0e66228c54a81791186142c76e80a913793b7676e9072a4db152c3904f5d8426085472f4e4f9c9e3d72935c6ab0db549a62ec85df0b19499e2bf85770bc5421e0808cfb06010cde19b9086a4cb2acc19a8c06a4c715f42ba85e4a4c315fc2bb85e4a4bf15e42b885e2a3f3077c8fc525d99be2c4c69d525b8bc21dc41a286daa107295c32c4e21885e3ffa4e0c1bf0386270269bd0831cfe0584759448d891a34da6c9c55d0abe4942330c23d0cc112367108d9304fe1232710ce210502364a382c74b0e72105432c41078eb60b3c3088705020d4966347884e88b3197422c52578ef2196292ac1990745494e35484be8d271a4c342858ca4a316ec1e54ce19b8e36e42488ce087eb492c1fa850687ff492c2c683ff0a0d493e19e907ca2bf055c37c83609c2f385c23f8de688c30ddc2304ed39da63002356c5770b121a7a230c51f22be192a1fac3b10b520fd21fdd24b08c216341fd850088c3118435691aa93d30fec4f4524d8a76303a87ec15721f9492e37886f50b19) (ReplayFast.packedGroup 6 0x1f1c05a445b8b423e321bfc6ab063d013e3e2804e8633052c1ae43098aaa154c22d42c985ca0c7c18e873d1db9088e355925a83fb129c21241918e7a1ccc36b415b8ed2432a027c5b5009d048e39e871a823f183c7c3402194ee088a00dd287088a048c4b8811f12460e0444d80b1251225a4449801b012a07f48b989610aa600844b2815b11d206dc0a1843701aa44dc4aa879506fe206c846415b804225940fe801b012a4a244b4889b024625c408f892313a6056c88389468043048c4b881fd22e6258400d8095023e4a2444989691246226c05880210b06071441680d50a221e54474906520f2098c127819083fb006c04a928912d2226c08f89230a1607f441689648037048c4b8928512ca1504164928512ca047c94488931136048c4b88923003600842c1801304c6026447488bd00ea274c0338947049e3962164c12312e24a144b2830912c2047c944889307620ecc1648eb909e63aea164d28512ca07f408f928911263af20fec1230a8225c20c8d095128d048e091928682d30dbc0c84123823e248c0ad8169088622f44b487570246183c222889b1126411c42e87992219048e09188e9088625a43ab854302b6047c49191e3088a025444d86111ae5056e45e81bd0591048e9428965024606dc1644123898e056c4b68755063207f408f892307021a84942896509a61cc40a0812289a7155c21b8954898f134c18c83b30762251c87e89610286056c4b687550d42047c491838103fa154c398812382d21e2c1bf812312b90dfe1d783b3195624cc09088bc86330ec41d986e70dc907f608f89230c4e18a44b4843912a9056e0ad92868247048c45e4169823e248c05880b9113610ec4aa415b9ea225740fe89590a3e056c4b081690593111444d415b82b607f44ac8f5112ba009400983af086e14ac4aa88bd023a04141e08efe83fb14ec4174169828606dc0fe83790c95047e18c811f02d203ec4b884c7128e1b9c1bf82c912d223a4308886b088a2592269c1b51179131e18c811f02d203ec4b882c912d21d5c1d983b121fa2584474851706fe18448bc88771082111441b896486ff047c0b4831901f625c41bc88e88633047c83b811f088a4a1a184c52d22e50b26223811e82d3047c2238169023e00842c1909704ca0a760a387cc82d3047c07d89690aea160c4b88621023e184414e81691e8209fc0548ed0853b3e940b4c0a924f1047e7c5811f02d20c6414e8443225223c427588ac853b0c2414e87e11ea60dfc16488eb11fa23d43ab84c70f3e2372263c34720fa23c427688f90eea0e72164c7e10a1648340de8309003615f41d783b320f6423c864875f068e1cd439b820b23820abc26380af121a158c41f8797059213b44d642c98592242c2698916859306f4164437f8fc2142c7a988ad241a22fc46788d30c4a41ec84788cb068e22bc16b858a853b0dfc868829d11590dfe3b7801b0afa0e847b0819b24410a763f0850b1ea61dbc1d08f6105390c660b48f8b023e1f84285837f09b61dbc18c91651ea60cf436f829d0745136e1d783b30b5e32ac8b2833d0dbe1e1c47a898b241a136c4d647879ea61e1c4758973241a136c4bd47878f0e1e7c84788dc8f3f06f43ac47878ea61d5c83f88fc8eb30b5c059862522650a760de81cb03a223ac46e88f111ea02cc0328763053a158a36fc33d062116be0de8f5311c624d44a181cb241a24fc3aa908f068e240c03285af224e24ea2d7c0b30c4a0b5c2e790aa86ff0dfc45a458b8b9e2a821bfc169115a1b7c7c54319a1a2238a0b4cf8b023e0c640b442c980ca1e7a14ec2d7210905a60ad8021002602b43f08f53013205a4221829d06fe26a4488837905923aca1bfc09902b6008400980ad036e142c00d807706fe02cc2c5806900ce22ba2c5ce3113ca0b243ac891a86ff474c484429d82d2110c3f0809902b6008400980ad1ea60dfc14e84eb117d0dfe465801b075a004c1d7807500ce38d41ea8e36853b06dc14e83790166026428583b107661d6441b89e510761eac91787ef00ce231c87e88b8853b110c4d484190c6219cc27489b282d31f8404c815b0042004c056850b1ea6006c1d6829d22ca05a416880750b5d05a62ba85830c4202641d883b312f226bc49d837902d2265c87e888882d30dfc0598557036e050c0b487a90f0e0484467429d8fc2056c0108013015a3d4c2ba85830c4200841d883b324f22aec13290fd20f60264285829d20c6265c4d787ad0fdd0a764cf89a9132a1d5c14e431982b63e2c08f87e10042004c2a080ad063202647b090af0b16267c465891105a20194718458b8fc2056c18c8021002602b4285922d1ec21dbc0db801b0afa42bc1a4833d0742162c931820b033621ec15780df0c46223c7b489148b1702648318e33119e019448a431986223d843b783a10c620e240cd819f251640943a883190b151f863f0907b113d2226010858304ca2aea3f0c8890fc2229a4bbc19707451b7e0e5919c823f3e2c08f8977114e1b7c221889f111313b4444497786920c4436fcf530ef6112a08fcf8b023e1b7a3afc75f13461d8c4d6475f8eba1d7c4cf490d9346232c26d898891870eb41d981190959047e48681cb003615f408f919d0415047e0e5839b0042047c0d181cb0b064324461873711460994155490d839646f236fcf8b0042004c05686de905f))) (q (q (ReplayFast.packedGroup 6 0x22ac47b832711b623840f581210d460c52128c1e302ae23cc15c81df1ee1055e0f081df00d22c7c0f1914102ae239a0f8c1df00d2078c00f8011015a0a3c0f888ef1116094447982530c3a077c7578f1a84a701a40ef861d15210946313876320f21f3c26d41f186da09520eac1e103be01a458f81e302af0ad43f78f70823b107412a406983be01a40ee811d083a1f8403481df02ae3c4c7c2828116e1055e0f181df05362dc208ec25500d3047403481e103be0dd41bc87c70632239a08ec06903c2077c4b7811d06ce0dcc4a9831911f504760f1806912de0ad40ef811d1232055c0f5894106be44c44a9415783c601a44b782b504a5047608e834b0aed04760f081df03c60c2c127895306ba052c128802300220bfc18081570d2e04720abc1e106020bfc4a9815719f60d7c4a0806912de078c0ea81dd13621ab419684a91f9e3ccc7b28fd71fa207c42d083aa861701a44b781e103ba077c7ac8f7d1efe0c2c4a082bd13620ce446b458583c607740ef8f1f1e260a6c784457791ae13bc4d842bd83c207741a2837e856707840ee81df1eae0d4c7ad41c19056258c0e088ba80d30acc2bb858500d2450431082bc85671d7c2bb858500d2450431081e303be244c1598b7086bf07840ee81df06be0d7439e90368fc33d6478482751ed51d7e8df8068857b078c0ef82b916e101a615e8069003207740088a44857b0d1c0344077839644e2034c1e30aee16140ef8c2700d218845b840698ebe01dc15e80691122223a15ec7e1111901de83d82bd0ebe004400c807703c2007c0ef8893113602b4717889f06ba065c893489f91ca026444b489b83c2077c18c8011003201dc44984eb116d224e0f181df06de093c72d475f8022006403b81e3184e41ec15e81e103be22a43af81c50dce1e5483288930632254c1278da1087225f2449c8a9003e077c00880ad11f60264717489183c2077c1bc836f120a0c6446d42bd934a0af40f081df06f20dbc4a7831911dd10ae10a8e60857b243c0f1889d057a2694215899b111f007c0089129111302b412a442b8aee161431f86110c423e920f1c1e303ba077c6c3842a90e748340f0834905fe0c0434b92488ecf16240f085770b0a07742bf8b1d0ece0d04468476783c2077458e85890aee16142bf837f11a110ae0f18767085621cc22548858a1a255a43dc34b117613b44b5487383ba077c82542cd8eb60b32420c963117613544ad483f81661f7241ec899112e0da4445482f8a3a4162416c1bf066a1d52398c1c30eca1cc240dc5cd14951fbe1b3837311c91f86034806b110d1f1e4b7836f12891f164b3836712a1006e0e1801a8ecf032431d91f88857078c80781dd03be0aa40cd87370856159a392c01f002202b2215c41b03be106455d4365847e179a0f1c1e3069b077c12a841d16e20d34134842a869b077c8cc8f4084ab077c12a82dd05bf3a341368f1285bb09a413f8eaa84ab077c8c341e383c624841b38375123e1c9449642018f561fd41c741e58dda1c720f1c8b103c623fc0f2892b068e13b483e892483cb078c47f81e5123a1f140f0801f03ba00443ba834d0402224483f88df015a02647518ec706163b120f1c8b103ca24743e28365123e221419781e306921d9a129c1dd1ebd078e0f081dd03be3ccc7e78f7f03c63d920f2c33d03c2077418f831d0e6a49520f1c25504a60b7c16e81e503c6324a3e2c365123e0dbc1b6892d21a2237a3b3c8b109de24aa1b2c1e103be0d740cb928f06bd055e0ab83648e4b07840ef8b1e8e1b1d9c16987dc8e171c34392870a8f7b1cf439a897706c11eb62de823d21511ea61b0835d0f3f18243c4478ba3ce038481a805300a240fa2e4c6a70b911e1e00986f30dee48a23afc91900d222a228dc5150a3e146c62d46f99a6e43021b2c1e103be1be41b242bb8576273a3aac7651b011cc657a92088dcf02c415b80d68d4308f42f3464b886a112a314c76921e916be7ae8e4e8b171ef422d45878ffe441443945838e7e1c722bec6ab064515d640090308ac71cf438e451185b23a7a240ce3f0901136e168864689a7051c93d447587ae3baa1d8cea907610ece7b78f1d04ea3e6a1d8cf6f1e3a09cc75842d785ae44ca1d7c77920fd0eb60f490ac80270ebc1d984d3002646a426087350332159c32540b58ee6159a012c4751fd5006e31291348027134c2c385750b0615f426d8511107a262400987e31186263c273897e8027134c26d851113121dec00d85830afa15d42c3883d075a0ec41d988ed002611b425584ad105e263c34d82fd05f60ce44c983771fa23f547e78fd91e6602d47eb40138a2223b42c1857d0aea161c41e84d3004a0eb400983b312fe04740828f011dfa11be2378efa8a23134c288882f0c51144626c84d711a5136e2c385750b0615f4268856289a7136c26884db09a6162a26dc4db0a76134c288898889b71b9c35085870aea160c2be84db1ea216bc4bf44db89b6138c269898e8dcf3c5c4c046e58782379236fc263157519263b282c30c911a8629d862989b2132c46044d38c96134c29d86291181134e7a8853b0c52134a325cf510c9613ac27789a28c973d4446584e911a518a62728f5109c6234a2d7c4e51079162e2c385750b0615f42b1c4eb1079144626c88ca89b7261427788c089a713bc4c244c7834e1d4205ac03b0b42) (ReplayFast.packedGroup 6 0x102c20e8dbb1b86373c23b84f3000230ec3ec86fd1b4e0bec6e8444f834e142c0cf817f0ab2156c44b844f082e102c6dd88951b85113e38f8897089e142c0cf81a702fa1d042ac837506de2284279851311322f44210918c91431d0439c8559034e156c5ff8bd9113f41fc17b8360912f1c7c285819f034e05f4232817f1b8a225c205841d0b260a2c69948978e7215642ad8c5b06ea1c045ff88971c35227637e889b8e02373a44cc559034e142c0cf817d0e72370c38083751c1a2fcc44bc2fd20fd113e2ac855d0ab6314462d844f18811c7e285819f034e05fc3a087390e3d225627984771871224e16190de91231d0439c8bba911f351c6c7488d9a5a13cc69942cf838e0b3a05bc4b5016e12aa393c55d0ab613cc39345918b2216546a2488b870a15643b686ef0b7d22262a187e2910f21ec36b48859a3e287c1b58a208f7b0cf43de89c506421ccc92a461b8c2e186c15d48838c32187c29c487b8d2a1a1c15d4873848601ea433c59d091e1bf425c8862908f02648c048418d521b5a41ec1dd048a1b3c120482b9e023bf23ffc45d09811eae3d592188fa7093c3e980fe8fdf195455d47eb8b46188202fc05f189d0b3e16790de8fd3072405485490fc315dc0bd40918122182c13147cf886e2cf23e3c1e90b8a16f408647c5818e009a3afc37320b102960528dfc8e63288457284ed15d11c9632c87238e8a1cdc36a470d8a52159c0cc917a8e1306f403390c713f51a862de81dd0b4a1b2c814921d0c120aea31ac5bd0d4116fe2df92048027004c31a468d80261a32356c013162d1a8e009916c8d27004c93940d980260362324c01324d118de009869287eb004c1fa43fb80260fea1ffc01307fd17b6009924a8b1b004c80c45898026420a2c2c013218515de009913a8723004c1c845398026484227ac0132205136e0098d02898f004c8104481802644fa1d5c0130c6d0e060098a7a86ff004c3f44125802604921afc01322150546009815086bb004c84543538026453a1a6c0131fd90c660098a56862b004c82043138026409a186c01310cd0c2e009906e85ff004c82f42f380264052013c013004d0aee009858c856f443c38542b5a2c64362159d00304fe0a0476f429b83c207741a0837e834b0694263428f85b21cc212ac2d92345094e3ad8ffa845f189c324422186ee39e20f8c2111eb907ae05990dc805b162401641d58dda40b20e0c59d2361055e0e389c0823b070c904407386e21c22034c38b0fd500b635782f2803f16bc7828f1d043e390a008c34d00d2078c127802d0572004400f81df015201cc1448ea680e7077c787406983c600b415c86270022007c0f081df00d22c7c1c081dd015211142a58b55051e12044a7814d087615443b1894d1292191c05c885d10aa207c8328bdf21c236844a5827104ee2c747448e97125e13d418685ec805b00440f081df00d22c7c01690770f8900b6223801180e60d9c016806900221dac00f811d12be187429c411d805a00442218963003e01a40ef861d0a961c84391869b110901ce0f081df00d22c7c44b8073128a078c16080110c3a2dc2065cea704e23a1a039c0112252007a008c01f00d24344008402d80d2434400f4011803e01a40f182990a8a00444db82bb00e600b42768fe880e701a40f0869106960c02008c11d0196007c034854502ae00640ee80110382258c0ea890700e6037a0eac87b1a11070600f80690a8a07840ef8b1f03c607740ea8d09048a0c9c1a5833f00c6070483887f70ff61f7c3cc81eb03e208844a7889d1192211c1a983128443078c27687ff110d07c60f187ff114907ae459893d09da24da0eac01f00d215140f081df163e07ac3b381d483d707840ef8069163e078c1b3894f112e2414058888283ab078c0ee8937125e225448082b301620884117870c823b007c034854503c2077c58f81e312a2047448982b303d61d9c49c411d933601a40f081d506021a6c08e41d5919a0d2c27689aa819701a40ab81e103be2c7c0f180cb12a2259c45082c103c2077c7c783531eed032e00f80690a8a055c0f181d50586032a0eac963117613b4420896b0d522ae2065c01f00d215140e081e103be2c7c7c78f7706a61d9c4a2892f116e0cac0654157803e078403481e30532172c9338691060a0c0408c832706960d0415d85450382047406589631132241c5328930823b266c77789828197078c3138754803f047422281f1023a11140f081df00d22c7c00f80cb0fde239a065c01f111607840ef8069163e239408e81e303ba41f4927834723da2384455815711b5007e06581e103be01a458f801f00220754129883d1111094e222811c83e3007c00888888197032c39281f104a909463b6912083e30db40f081df00d22c7c0ea87ef1289075683d811c82af07ac032815706a639420abc1e303ba077c0f580651c9904760ea815703c2077c0348b1f03c6093c472801f002204741b9827104ee251483b80ad1d0d04760ef811d16e107560ab826b04d216120abc1e103be01a458f815703e207544a241f183c2077c0348b1f03c6007c0088251015a225c44f82b71d4d055e03481f120ee077c0ab836d1e2601a40f18253056a0ae414089670c3a3e12129c1df02ae0db47b84251a0ee01a20abc1f100d2078c0ab88f30c4e0ae4128836711ce21cc11a8347067a)) (q (ReplayFast.packedGroup 6 0x7a41a880090b7a08ec08585e70c7e012c2cf8613084217c46f740b780fe15742af8003216638040188e03009600042858dd5016e00ec32d886682170004285857302150436001823b0062000428584df2286042e2d380b680ff01fc001873900021a5c3a386d30b7a0d2c086850b02fa02dc2b9880d021505f608680010d2e000c39c87470da60d043d6841507ba328c37e8c9e826b16f42f3410d8a16000444881ee8217142c44e85b2809704340858d231a8a10546a086fd021a042c69180030096336c000850b095e36f468a80eb1a8a07b41dd87410e721c646a081db10fe0d2c4328d710f4628d463a410b800607a41ea810a821b000c018c1e90e9e1d0439c80308097000c0f4810b035a0f7463a40318f8e04342d286cf2325000e01881350efe34a400183d51a45000e01881350efe34a400187851a660f6c00484050d9e012c69641358062000c2ac855d18ea297c36783e7001100c6018800900061b3c03fc5590aba297a025c5590aba156c25b84f30e4e13a462340318006012c018878507b60f9c03f8473026a10141f54135882a105c27981350efe38041468cc0826b142c0d38103033e05ec2ad8c6902be28a203fc5590aba156c27584d9188e01fc6fa84f3080a37ba03fc77f1b6a04d40be40318f22085c2ca800108da0674018404b8b96000c000804b09520f84018c3db0aba157c6ea83e71a863222001c031000601fc17085a30002142c05b857b083a06c40cf844706ca039a170c2e10ab2157c22542e180061954018417d992e13cc648407f882a000e018855d0abe0b8400192511c05000e170807f00061ce43a0850b0e3200c4000846d0b3e0e9c1e08d9319d6380424b86fd1bea19740be867910c2202c41084211bde13cc228d22b000a1162210c421081e35a413d8cc0878315742af92511ba90e9e17080310aba157c1d386fd24a238021d3c07f0b3e00042368e5d100a21341da82e10062142c1be84ab0aba157c6de92511b550df62cf881c85c301fc00182e106fa0f041d380010a1602dc32d84510b6a355c6a7803b10cd11462cf81d7000211b42288e5d1bd219fc43087b90be217cc6ec84211ac511462cf84b88783000c03f82e1074e075c000846d0a1635647158deb0b6a166472e8801016e196c1e0437d800601fc17083a703ae0004236850b016e196c1be85990dfa35646f585b51cba20041e0c7b90be217cc40a437d913638aa170c2e119fe125c70c84b706fa10142c942e18e721d04285871905c2340424b8e1b096e0df427984051c190df62ac855d0ab60b8e62384eb15390b8637e81ef8ab215740f78c5109d62a920f7c5590abe13441e08c2883b705f42ac855d18aa1344630417d89d215642ae84d718a101fe00187390e82142c38c80310aba156c6a28d4119b61bf403f8d931a520f5469184971a66223425b8c4a80ff35042108d0b04de3442001c0031a8a341c6a0859703b201fc0f6817d1a5a10846858db51a520e9c2da87b5100e09ec8188ca9081e348a0becd4503da07646a081db02f907b632e865f0d7e34ca0edc55d0abe16c42da83cb1a5105f61d4807f1a8a165c3dc91de80ff17c42f98d2d0842342a001c0030b36167c7154003800638ac1408da48007040c000850b00061134257400380060b8c6ab40038206000428584b50e721d042858719000608446cf807f10fe197c1468417198a36f465c407f8422040c000850b00fe12bc6de8d7880ff00dc13a88650f4621843eb86fd03ae000423680eb0cbe0b8408481ef03da076c1be807f02f9076e2ac855d132213544d3417d8ab6157c3dc81db0bde17c42018d6c8007000401b846d03ce1f043df87a3109a000c0be86fd08a203ac32f902b1aea19f20bec00108da19fc32f8451050235fa001c103000211b4285855d033e069c0b0870102fa2c0426c800288a315742ad8db11a8e3862018c0090b2233dc000850b0e9606c4157850d0a26114428d86411a4632a4018810310b612cc35fcdbd1a29190613f86be8a370024000846d0c81114667b81b10e960abc286851300121644000846d0a361144320cd111b0a085c0ce445b8f86116a28dc74b0e72471a228ccf7001206c43a582af0a1a144c22883e11a45114667b81b10e960abc2868513001210742ac855f089603841408451193d144e20b80090b220004236855d0ab6144c6888cb7042e00c40af879301d603b44478d788a271c14004850b033e069c289803102be040c0bd827f082a142c3a087390e32350432086fd161d144e285874103621ce42ac855d033e157c20a844b0e32334407386410dfa1dfc6298c2b07823302286cda51a8a09fc1348cd51aee0a048c28e2a88a30f946f4444f994a116a000c45100021a44227446580164902228c7390e82142c00084650e310006000850d0e3e1142286c5590ab6146c3ec850d0a262c2a3ecc55b0ab2146c5828519160511963ec8899112a11942428d010922225a44cc47908ee225e20a8dea912b386c24784151bb91f66000850b0e821ce438f871d08a11c7e00085590ab61c7c6978af68e3f15642ad851d0a2e30e2227c5590aba0c3a1bdc37b01660b340e18c8a80031c7c2278c2f0992069c285819f02fe05f438f844f185e00043ec850f20cd1f663a08739034e156c61d837506de2fc444f8bce800311942ad8dc5082e) (ReplayFast.packedGroup 6 0x9f469e819903360b847728133124d086693c808b04be1e242bc908f073601f48be8197001609043d482e5041901fe10c82311ce23c3403f8e4a863f2784188887c83b3076413e826b050a0a0c7888f37230a3a2a18ec0f5004d09768e58ff708920b1c2748e28846707641128219046208cc7848e4700fe3cfa0eccf3304d20a0413f8f7f1fb64614763402d8dfa1c0c7d34007a28e00b434b81d9064e001c081830681271894525402d882e198404984470082164400381030cc2076400c84150126111c00885d7064e3ffc8a385a70082101432b8651207201d4029802d0dbe2aec2c0825f03661adc183849d098100b60298129063a00b439e82bb0c1a0b9412f41d785de097401340ed83ae3cba049c5a70bc615fc8a38041000e040c00c84b700de1fa461f866124f6105c24f85b90af210540ec83270826101406e844501da0c7c19184f50342024c172826081db0c9c2289279060e1be493f80ec896f105c2d385e30af2105400c90390dbe164c225449f83b20c9c83e91cb089511567ba86430bd50a1e143805300e911460348730830f2e74531818687532fac1958ba8850f15f419185b90bc50766019811f847e0062036cb971f6d00ce20b84150b81001e0198007003208fc20b84151d9100ce20a914708a212a40038033082e0aca019c415050e01b48a38451093e12940038019041e11b47ff803304fe167c14084171db2047c361865d10d1047e08f8ed909e60762019c033082e0a0476a40338b3e00cc0f387bf109a1b0c33e86810cba3fbc37e8ff0850f01b40038405082a09fc20b82811dad076632e84b708a9047e13f8eda80db01b420b8007082a101474982871e9901b620b914708a2127c2528019047a11b47ff855f00da3a5c7418e951d2207642da83a9082a3a6a036c4510abe451c24f84a5000e11b47ff8415233e047c7a58f490d8617c432e854f10da01b208fc11f050e3d3a08fc65d09e61b0c25b811f10d211522afd1470952001c20a82b288a3001c20b84151d0239f41438ee485c70c2c03a411f89e615a42b5806d102e1152003c019000e08f411f8fff228e105c2098415080a111422385990b2e11b42d3849f023e17640c885010b2a11442af8fbf1f6e3eec7e284b709e60b8a2afc55f051a3b0a2cdc7490e761b5a228cf231e0a16d4228455f851a3ae475b8ea11d7a16d42af45958d5246aa08fc5e314be16e425f4007823e110c003411fa28e3ffc00c8405082a104c20b823d089617842cb84a908da047c7828ee1093e11442da8f22823f01042ca849f023d075e761828d1f99047e03a8a5f00a61302003c0191ffe010403a80532072164c8a38011047a08fc08f8415080a105c2d3859b0bb214942d885ef0b021a5c29d8567032e005c23681910a0e11ac00381d721d616d4782828d1d41075e7b185b51f6d001e22881d71f7e3f347dd8fc51d8219742cf800683af075c14690011d723aec1d48ebc8b6318dc085459b8b4e178c2bc86de823f010403a80532072164c11f91470a76169c39a87330ee613142f18579082e105420285990b2e127c280811f1f7e3f347db8fbb1f363f1425b86c309e6312208fc263023d166625485979dc2165673f828d1de9164e008823d047e451c02080752072005c028858505521d142db8c3f0c0a18dc3f64591a04a014403a44ff89b231420d2c4ff0349006600c807a8adb17b42834561870a1e1c0d84019a342010422391a70b4e179c20a84170032015400b86a30af2005436f455f83ae0ea41468eba88a33cbc7928f2d1e0a3ca479381d90753165c2f883a909e61974422856d10262094228455d818602ec225455b9a4a04022acc58d1635128e17287bc84af11744f4415384ae054c88c901e88f7168c87c440f8eda15042b3410980ba01640d340eda28e12a477c8ce71fc603b42518fe508da1a5c2ad8fdb026e15641078fa51e820424815879d0ad6208423d8fe104fe103c76845598ab201ea2adc23f18ee156622385ea8a3705bc0d345138dde1c72186c5a3061a435a286c69f00be199433386510cae06c202fd17f0d3d0006000805e8973000435044b3800216fa257c0010f15125e0009282857f000415f448d80021582239c001240511660008a1288a700043384421800248721f5c001240d0f060008ff88777000486d43a78002485a05ec00101790df60008ccc86cb00043374151800205421a9c00106a50d46000912a8617000483a42e1800240fa10bc001191907be000906c83db000418541db800240a20d9c001209d03c600080f0836300043a841a7800206ca0cfc3271342338c8f7417d94fa132453c410d821a05f45a484d5168d05f62708e0a821b28e451d84c91479042e29c86d6816f000402f83ce809f00040ee870f0e2618642e282ba8003000402780b7021633441408ca8821702dc027827f050e350205bc04f000234442298cb680ff015411e90f28003000420d848c809f000420c848c8097128c8b7403190020ccc0274003888e01ea000c739000600042ac855d0e8e2aac52f40098bc2297a001c00303d201fc1a88009047616f4018810b0bce1954025807f0aba157c00190b30062380c2cf81e906a2002408686b9000211b42ad8e010dfa02dc428884d0cf20df432e8dab1a8e37d205bc0b700fe15742af8003216600c47018e010dfa))))) (q (q (q (ReplayFast.packedGroup 6 0x97c1208fff1d9a162c0f9425f84fe09f411f83e31c6508767bc842d0ede27e2099c27f04fa076413e827f1d9e00c412e9169029e180410e824508960f5c0998ecd081a410c6f8888b0c4109760a7860104fe09f4018838900220a9412e8ecf0b460c342de86210bc607bc29c84b90ed21b5a12ec27f04fa0ad210ec27f04fa0f5c1f28ecd043a38ca0e5c7130841053e13e841d05b900c612e828504be053c0e580311b9209ac78d87890af215c48e88d3d0c1207bc2f4823f1c9609b61f184171e8909760a781cb0062097c6e48f4104de3c4c3c485790ae2474468c860903de17a411f825c84bf097c32a81ca84bf072c0a7803104da168c12f82e3083a09a2171c34320ee1042136c1cb029e00c46e482e304d60a1478d8d3d04d90b8e0a78dc9039600c468c8f4104de3c4c136d1d10f1215e42b8860903de178a12fc1cb00623fdc11f814f04be09ac1719185084609b472042e384be0a0c0e580311fee08fc181814f04d238b48c18015082a10ec84d867484bf072c0188ff7047e053c723825f230a108c136c3e3063d097e0a781cb00623fdc11f8e47060609a48c18015082a10ec79c909b1e61075e21082ba8397053c0eb8dc90396097c14284172065097e0a781d71b923cfc0e58e47082e0f9479c41cb829e075c6e4826d04d60a1478d8d3d0116097c0e580e10f1215e41818439082e45c2136c14f03ae372468c8f4104de3c4c045825f04da072e070803d22fa072c0a582e284db053c0eb8dc901c2053c0eb8dc91e8209bc78987890af23cfc1818439082e37c489e41d783ae053c136918508460c7c177826b1e320f9472042ef83ae053c136918508460d8418f41d784da03840eb426d829e0b1c0a7826d05060b7e20a901a84db053c178426985be09ac1418e8483af10740a782c703ae09a41418e2d07ca10547474269829e391c1f282ee83af053c134814f1d1a09b40eb8f12863f3ce41358f14858f3cfc1418e9884d309ac14181d71d0906160209122829f00c413e8269050209fc0a78185058e3e146e68ed123a21e242bc85710c1207bc22385e2858f06140a780310b460b1c0e7914120ee0e8489286d10bc50b1e0c2814f04d209f4018831f230a108c7c082c7047e0f8c72d438d8b761e3a163c2c7029d0c7e13f827d05ba460c00a82c7047e38cc20a843b1d96426c1ec8ecc858f19547fb4185829e09fc140826904fa00c40c28f851b9a3b448e887890af215c430481ef0bd208fc0ce4185829e00c40c28655068506160c2814f850209f40a782c701c20c7c7f38e75082e434a18fc41d029d0b1e0a7828104d209f4018841d1f0a3f9c8e887890af2105c7ee82c724ae0d0a163c30307ca39d421c84171be23f741eb8fde829f09f413f8ecf04fa09fc14082b51da104ce1f290391c6501163878713036100c601882c7008a0c7c12e4031863e0b1c01891cb026601146e484151e72053c1638045063e0d8672383e51e7d0c7e01880e1008a0b1c0188dc9063e10ec20a8fff1e720d461ea8f3a863f0b1c6e480451e7e0bc620a83e11e710bbe20a8f38858f04cc022828105de0b1c8c2819d833a39d2163c2ef04fe0a0401891cb0266011476882c7029f053c32a82411fed0bbe01880e100620a04022827f1da20b1c20a843b1d963ffc1ea8ecc858f0a04022827f1da2011415ccecf056b10541f08eca83b31054765403182660114018831f049609040ec814f1b9209767238233882e08661f18f3883b3053c140827f1da239d40a7819d882e1a720a7c5bd0022460c30085a3002a023c13082bb05e21bcc1b04031863e04cc022823303b2067468c8219060609748c291d10f12053c7a086730af23c244258417083610e479c8f3d1be23cec2578ee3007212444318031124d09760ce813303ae372210cc19d0266423c81c918322fa37220cec133008a08cc1408219238a461420b841b1fba3f942d084af1df212440ce414f807a01540a74219808a04cc140827f1da2075e81c9182829f1e240458579029e097a099c133008a3c4c1368e8d04de10747a041858caa0c0a099c04504d20b74140841d1f0901fe02b89c2808b0a0c135827d008a3a14142841d1e35011603f844700fe472c022860104c2460c00a91c3230a00447fb8133030a1bbc3b481d70a72051c0d841d78ade177c0688243074e08320c2cff7050609f431085df0b56092c74c8e8f07ae1104748413380fe472c0c281d9071a13bc5bc82b9180d01fe0229183063e01fc09985e103ad04ce18f807f008a18041309183011e065409981d7a072092a099c0110bae168c3298351057501fe0228601230a0a0c13e81d906060e7491687750c420ad42d185a91d321b0474e4045850a07641c6827d24f234f403f91d10f121824022831f239609747fb8771089206c416386a9222d011693c808b04be1e242bc827d050a04cc0eb82411c960864022823187c63d1210cc28504fa392c93c814f00c23d2c20b83d91e89053e0088027041a053c17787a883af022c12f8011007a01bc26381d70f5104ce93c808b04be0a1413e8d3d03b20864099917d007a052c3d4823102e6249c09b8ee48463097c0a580110616075e17580268267086493c808b04be1e242bc828504fa34f40ec80110482392c118892702663b948ae804302de1ea408481d7078108c693c808b050a) (q (ReplayFast.packedGroup 6 0x41aa083c375020d0b06160858685ab174416a4125a3b2049234fcf211f620a3475a4533896212d4299846a84df1d84137469d95620cac5dc469386562eb233fcbf915360cac5d9467d8d1a1b5a07ec0fd034d0b9e1738a388cf317543b88693110d19d619a832914b50dfe008837e817b02f454142ff85fe290a133c4c704cd19ce6208bd106d62fca1c9c75b1bee0e4a338ce6d07c63eca337ca7d09b22fea333ca2b09b22bfa133c08f04cd16be55e837716a50b7e16f81b088571dc4356421b83e23c74722821b1e0d089e78f842b1ebd08968f88e4283e316bc0f88227044a394a332c6690609085e8cd82170dde1032228c10f022a009a10fc73d08a108560158215043e084c6384215805631fc10a8d168cc300ac3e3465f802205fc0c0803f0aed19762d4869e817b2cec1978ba0817702f405d465b95262a542878a9a8ca70f9c7324643947a2cd41958b2285cf2cbc1958b20829f0c2c0a7419f833e0b9a320c6b5025a476472482ba8c7f3b0c79782731ef518e60188f728c6f0044346871a8c5715bc2bd869e8afb00c42be45998c1209822cac5950b322b541b78aea8c2718240d846079f263c741458f9a8be73e741f18e608be318ac43d43eb8ee21b4c3a487710da6482c1f545ef806232cc6cd828d1a190fae39e83ea8b8b0f9473545bf9f4639841f28f9c8afb15f47d845b5806247aa036c03100da3fcc2be83d923c916ce09686b5045109d60188d5b1b3609d4686459986ce0dd456f4597910a28c22cac37306f20db45e345939c863c8c1ec8f208b233cac79183d71e4116360188d5b04e23432065c0310b1a032c14482771e1d032e01880ca8ad3470c2b4458d8062461a2c5c0311f263ac41448f1c8b0b00c493c8f1f1d660a347d244759de611d4776457d80622eda1d9c031076515a60188d5b231232ca2afc0391dc1153e8d98a3c89eb1ad452f44b7897606c224fc5a308811276210845309610d7e354815a817702ec1af43858de61bdc32442e38b7648920d9c385036206cc17144518c1a1632089c113004d11262688a788883125c3104423a292456a1dec6a704190e862d48410873b187c30c82b4873740ec8aa43898ee21c921b2c1c902f50d8607180db034d0d461a0887b0da9082e02c820a84d30054134434380ce276a18fc6ab068218a218dc769074d0c3620c877a85ff0cac59442f18f8e082a177c9f5137a0cac4f642e38de60aea134c00b04d10b7e89786b1057505f60be817917de13545f9417d82fa13842678bfa84df2e6c1378c0285bb13bc0bc42c78d1a1c8a15ccbf5152e0cac5d742b58d661abc15d42ab8b5a1a5c1de42998c0e06c2142c41b23990a0e36386cd03610a0604682aa84ff180415d427d811e1032137c33314f909b61bc8a8284d739bc7e883d91fa5097e0a391dc84bb2db41958a50846714e436a42319c1237f2044c089015908660f4802b06ca0c6c24b82ba832b1a44068c7690e3500c601880d1032a086420b823122d209741428f3904be08cc7238fff06a108ce068819504ba0a14119425fa2d23cfc1b083d704be3cec7c182ae84bb00c41189169032a097410c841701a23d14135826d1c963ffc1ea8f4a84db03440ca825d04d909ae8198e1104be015c2e94231832a086420b80d104623ce4135826f202509ae06881950432105c1188f390f420d82118c25d032a086420b80d1050a3d14118826f1b5908c6068825d032a086420b87a1206508660ca80d101c2105c11882850432391a118c195082e038412e80d10462392a134c0170b09097620e8194843b1cf439986d483e707cc1ba837315f907ce5fc837915c50676045825d22b906560f9844701a237241348601082a06747478011006207cc05f819502660f84163419d81a237241348601002200c40f980bf032a04cc0ce82c6832b00444f382af0e6e1cfc0ca86390d1a47f20cec0d1050606720f9c0d11b9209a4018801103e60a0c10e8655082a3a3c099916907c60f547168fff1d21087606881f305063a6416f8dc8842300fc18341f381a23724134860100620044108916903e6168c32a86210896105420c821d0eda3ce41ea8f3b0b763ffc17f878f04821b3c38e421181a209a46e48031002207cc32a81338b46180409941f381a23cfc068819d85e23722068c19d050209f4068827f1da20ad40708298833b09ac140827d01a209fc7688031033a3dac10882b51ed645a40f9829987c639d20f9c38905323ffc7ef81f30f92201c20d84af19423f942488ef8833b0674137c03d047a2e7a135c28104fa034413f8ed11fce09bc018826b22d209f406882811fce09fc76884171fba0f5c1f28fdf1cea3e0c12f82ae84d709f406882811fce09fc768826b04df09bc15ac4171fb909be1f280e11ce909ae140827d01a23f9c13f8ed1082e3f741eb83e51fbe39d403089c284bb022c170817300ba05420a7c12f034d034620e80d10caa09f413f82b88267097431040d1883a00c409980bf029e180400880d10b46188412e8147055d09761c482a50b7a0972068c031026602fc008826b13ce0abc39b873f01a206541ae868323f909ae13e827f1d9e04cc13f827d082a3b2c21d92271bf5097e06289c284bb178c0ecc53903d904ce20e814f0c0209fc13e803104ba04cc2d18621043a076413e827f1d46084401891690532) (ReplayFast.packedGroup 6 0xb84188cd5f07ce179217ac2e102f90436913810c85e3007c1788275806209d2178c4430bd50b862f582b78886007a0fec4a903f909d620b898c843716ec21a4215889e390a0f8d0b90b4a47d20cfc37d057505f6018898c821b34ec1e58cbd0b860c8a07ac63b01920ac200fc01f01ea1b4a02ec0310ad5007e00f805d0b4a03d426f401f81ea00c400f918a80bb017408680f50062462c0f885bd217616120a2c1390bc9017608680f500ba00c452f8447231608540f885bd0daa18c40a282a3033a0c1a0a2d01f217e06a402c89b50b91043607a918b043611bc2d184de81eb03d434b805d021a017400880f50d2a1a5c33c81450bf219540be91c504e905f616d85b507c615f20a2c6c50ee2051455d85ef05b505162b4849681eb01743b886d70d5242e40c883a701ea0514188817c828b017436c87710dae1aa415b86a5217206441d384470baa166c07a8031028a07c41789081002a005c02c80cd05c2105c299414580ba1b643b886d70d4a175430d858481eb017407a8697028a043666b86a9033e04320a2c05d002203d40188d7b0ee21b1433c849705b60eca07ac05d0ee200442cd86d9032242e436b85d50cf20e9c35286a9056e0c1c18080f505ea086c103814504b2463215bc54f09d613645a74145888e0bc410380cd04b20ec203cc37506ce29ca02ec2b70bd6051403c803103e2017434385a50992004403c82150b7a0aec16d866080bb051403c803103e2190c180830701ea010c00884c900f208542de834d0cc2022c0ce802700ba022c24a826506b20d82321c4c90b09089609c81371c7507c60f882248c531a7c1f185e59cd6390c1468e308993168c2644145856e051423744c9802217ac24a84c90fd515ae72f851987c63e5226ac5a50bc90b6e302860903b5051616d81450b46056c35385e6872b4204262435581e246b216dc6d100f10ade0cf8078828b12543f541078d0215ac33d4079a316041c321814505b61b6433b86970d22043431486a90c221b6c3ba8079147228dc28c839506ea0ada03cc6910d2e18a42708139026e01e437c8b2e85b7041c32181450b96134416d8a3b09ba1aa451c815b0d2e290c36b86bf0eea217c3638a3685b713ac32141459eaa28fc34b84d5032242e42cd8b510d52056c0d88b630eea2c9459b8daf13be455c81d8395165a2f6c5ab82db0fe605141aa4643820e28f409c81370de61b6434b8691021a2d7c35486db0eea190c59a86f9a0760dd417d8e3c8de7041c51e813916b6125427284d916922d3c34b86a902b61b5c5af87eb0eea184459a83751ce91b7e0189214820f1b7c36c86770d2e1a440868f550d521b6c3ba86f30c52041c51b84e1165d1bce51e84e516911b7e01885cb0dbe13442758a3f147613743548a3902b61a5c52186d70d7e1dd442f8823146d1b7e2e58031147a2d6c27284d916922d3c34b86a90dae056c3ba8b5f166a06fc838811b8ff2216435f41138236044a36ad25d20b51b46368884888c71cac2314107806241543fa8853020d1b4e0cf918a8da316f410d46c78ffa0e5235fc0310c22191235cc0bf200d181e188844a88df00c430340259e020094243846e804b3c04012882a89eb160427a40218d7200845fc837117811ae6010837706d22f52359c611180906ae1bb8bcc800706ac00140fd8bda141207cc0f901f91abe3b9926a8c7f16a424b870f0c4118a65a684e114850a6630182988b93413467787350e7a0bc2141c6090c0a0a0a1c3c3870d56125a2b0c72b222508ce3b48232899314e40ad4329866a0ca4533448d828e123217fc2ff01790496355812482fb05f403c43379c4e0cdc93244958af215c42f3439d87aa3e5a0bec17d021a298419a832909922972001c0030b090b9e39e87330da508de85a8424842f3e9c77484951f3906b60488aba813b1474512407985ce19d45cc832f02f101167ce83d51f3d00a64f88489090a3eb2010cad915fa0dac57140038062000c01085a300f618d412f919b24f606b2010c02100f642dc8cd8029073a0c7c3b48629008a1a9c2b080ca805301ec8cd841500421ae41a0839d0df61a443b4814720a6011493d91831ee6085c2e480570832027403c823700520edc402884d0d0218fa10bc415172a3c0c03d404580f6085c022439d80f61054001839c8ac318048c1887b0e4649ea27ac5730c41008600185eb0062000c010807b20ee10541cecf3517290c5e1ae82ae84533afc79582891f4501ce28f8072835b460c0654021800617ac20a8020808b429c02a9051017e0ab2010c07b008a06b41148021088a462a114c003214e42a42bd8d71088a00fc4138419096a013c89241ad80f6011400181ad1a764a048718b94835b01ec018843f17290116022844500f501161a783870ece01ec27a839d028e011452f834f025a032c1a78229035a0c5a114c229011913d60018561069e13d452f834f19be015c84e8cdf025a000c1c3877d092e188418b82291b6e1ab604680ca8ac316a420880ca833b47540ce42b38ee21582076c2b301d9013e30f804e86f7155c1bd40138022004a351c0311c39097e223825e8d43403c35142d58eca0b52330c03116e10c4e01889be85230044189425780620a420a9c6f504ad030606081528a271dbc289461b8022186a1cac0310729161e0f4866088c31d6c23042d185a2))) (q (q (ReplayFast.packedGroup 6 0x5fe0bf8e09022b12040014049822a012230ac24b003d067e3b585a50e1e185432681cb033d1a968b4921e85370e1414d431b86361ba43758649063d19f6001801e858b02c431382c50e110e0e193838281bb0374093422f8586426411742678ed2220c30c867c81bb0384065800301ba177c2ec823f088e09fc30086a502b61faa11ac4471da5037606e812781c2161206ec43b1ffe001c07280dd01c2111c933927124be1114001823f041e484c88d8419081216e43f582350d5a099c38e918304c2470c00e90970dde049c41380310df211b43864127938a000c107814f00d2049c01886f908da285c1ea844f06e63cea386c44f1e391ab607080ca80bf169402f468180f6007a309c5a303b2484a2e2c5bb24dd10b6294845d0e1a159c39e914c833b0a8c0ce4229883a10ac20e82290caa31dc216844b081210542e2847b0bd62e2c1a483030d4d17162d186810696497c4dd921322d216ec21a9007019510b620a82290caa31dc2e2847b0bd60d2421686a68b8b08a432a85a30d020d2c92f89bb24261fac2dc876d03621bbc3564229883a105401886f907c208a20bac41d086e110c2e284150e4a171403d82390832110c30f840f033605d418b82af0d121c0a0bac17505f21c6a0bac5c5082a0c3422183030c3e102420c8011081e065c35b81990c321db40078437172a015c6a1917502ea44b43094725a24a37c438fc03117291c0621c86fe8d9b0f1c26245c5882a05f22cbcf291f8a0a3475e421586961b3411d8215088e497c2cb841d13761fac93d82f70e35165e366844724be17142cb85848b8b1b341a384450476172c1938447017e49ec4e48623028e00c461f84cd142e1d548a482e784da17ca05dc9fd1c12072405d8d9685c717147d842858c12098a0b8c1c902fe043c08a8170842b0d2c3668215083a27f4223925f05ce1faa10ac6cd050a11144fe820f088e209c52f846d05c600c42f185a706a20f8c10a42e7888a111c4138a5f1ece0b8c2d385e2850b105c222828481a3004442782e711060342366c6cd0876105412286ffa44e00c41ef46cd848a10fc01887250b09194e38f83db0ca50d9e3668ad706ce2b82366c36d06e62efa35bc1d5224a15b2336c41b0e4100b6380802d1f990dfe7e286ff1f8d0a0e25d85c30cda1ada0b8c37f02e1075e2d686cd0506075a13ec58504fa032a392c41707bd144e28e8ad08307060c28991148d1f1a3c87b42b18a5a104207ad155056203d45c7463f8e7a1ccc31f47238ea6159a38fce6907ba3ed2132cb2b2122099437a85008e3714b4065458d8b1a35f236fc1f722d1186e24b861a88ef123c23b8fc08d3f296453a45ef8aa215542ab8c168aff161c106447d9f7a11f47e3435180621a7a14dc29b06a10ea638d83a8838b00c40e241258682049218bc011062d11263b984488ad31d6c36f442b8ad217ba18ec57f085507860f0831c84ff077c13f421f8e8a087a1a8c6ab06a108660f082188a1b1694286429780620a5a1fac5a907e905a6018816888c306fc23046378ed218da37cc6f91e411c7687686ed22ce103238dc3391439097612e8b788e2b18945be470586ce2b62381c56323b91bf615782810346428237ccf9d05123ad2379d12509ea004a2bbc57702fd045e08b8111004d1b562ff87ea8a5b1804586911483cb1db429681e48c8707dc69d44db8e6a190a15ac2b509b51b4e39a8a4e88a7126c2294059a0222e2c02c46d1847e000a007c00f1f111b1e1a580028d7f0a448eb46a78d4e0f8c91146a79cc60f747d4469d891e113a340c23b026915be25584b708d50a4685f8290879b480406280c907990a4614892270ade43fa1acc17306b119ee387871308e512de82484b488a7114c25b44799f563ecc23c8fac891b123438a86428ccf455481791d6852342fc91382911de20aa2102c66709d6134451340599626081486a8059086919c655b851d145d160e06187c48ac71cdc2c144fb8e6a158a0bac643098505c60ba8171034d12de85884fb096e19c233cc37d1091006e57c8ae31396006c576467188a6428a16fc73505bd173e2e7905c8cdf053428146658812192a16fc73d0e8a0b7a321c73d0e8a1d2416f455b8ab6352230dc4b30575184e080866508d1179657b8099140d17262e48c0506f22b922e4c37506e62c2a0e2c1c5108d166e4388c9b0575165e3c4866087b339847ce83d91f3d112635486da84db09b42248a2084db0dcc136433386662e4a1e9c3d30db5153e5d8832b17ed14ce199833917310e461c8904489bf1a7460244c9980a0d9c5f0444986ea28c21f3c789012210921e5cfa71f4a1bf47d043b3900a21343c64395a38a184c46c4361813201a60348acd14420ccc5744359822205bc0008026869b090400f432989d22ada191c66f09d6112203cc07915060dbc5344311860247a418342ff8872426a17ac43902190bc666f839485c3169c8bb41f1910a165c541836914e5007e00f84150062263400f86550991007e00f81f1082e0ade018831083e305f400fc01f017b105c2c2401f803e41f41708773006211bc15b87ed03221aac38d80bd0b0a07c433890111fe600b437f9150856f0adc2d285e70b7a07c615b849505c207c400f87730b0a19840458263055e066c83440bd817a0ca417f4225844a3b9a170c2e1082a0bd2170c03105e2) (ReplayFast.packedGroup 6 0x42e40c880310f9a4164046850b1632027200ec01d0392003405f807903f215dc04f8d970cbe10642c24079817e00c46048e390ba63e7c6cb80e501ba3e741eb8fa2803b02fc0a5801d03f20304052401d817e01e2006c0bf0716003428981f3003a01e60608577075201bc10a401d871601e422284eb0ce5003605f844703d207ec0fb81f9053a072407c8577001a007412d809f029204cc6cb86f9029e0c442b9857b091a16122bdc4f50b0915de22880a5060e120410a40f983d207ec0fb829d03f202fc060814b014b072422880a5060a03e4013429d86e60e2c0f985770dde111c57c8a2515a21d940df803106560e5c14e87f7011a09643ef8637236e2bea2bbc3730e09144e05f927b0552023487442c7858e07621d4c0bf24f60ea4154409d8716027419585130d15027604e8a9a8a9f1a4c54a451b8a3614ce2758a488a3711145bf42dd85ba146c3ea8179088a13ac5f9452d8062447219fc0bf03ee0cfc88f927b05520374523451b97ee03ec5c1449f8022127a1aec5870afe0aec1ae860c8a1b10dc003437f8d12013a1b0c36113710a1e143837e841b0a1c106449f850e127a0b8c28702e10eee14383ba833f0a1c0cf42df850e0b7a269c2870c250d56143835481770a1c05d41d7850e075a265c2870c35131e143867882fb0a1c0be448d850e1232229c28708a50b6e14382da81f30a1c07c4441850e110225cc2870c7d0a661438298829f0a1c0a7449d850e12720ecc28703b104261438108816f0a1c05b4001850e0002259c2870965125e1438496857f0a1c15f4459850e1162210c28708410f0614383c086fb0a1c1be4353850e0d4a185c287061507be14381ee83db0a1c0f641db850e076a078c28701e106c614381b0834f0a1c0d344af895e139426c8c30895f2a7c2658a94895745ec22e883288fb0a1c0b7845102e6000220fc24b050e007c0ef841f08e70a1c286442b850e0a9425c441f85b61a1c324440f837a4432027c287009d10062ca85f287a70d743e643cb80623cac1458fc8877b0a1c38643a9888e18ec1748a4701ba090a1acc6db0bbe16c206fc20f0006037a198c2870b461b2c36285d9092e1a34220431380623ba2178c6cf195d0bb6176853314b60cb40bc42ed8a9e2a62175d1b5193228aa165c3a90d3e2a32143c58d0855008e0118017021e1f82142c0dd00e903ae0758f90850300c47304267884a10e420f40838372020a130d0650fb60cc212fc3130c221d5c42b423980621f4a07ac0c901e9086e2c684ae82a316340a84203850a45120e5c6b10d99030e0618400811b111c04640ad808602b40b9858d0a35060e06e828682fb010c1ac4135a1360f4a099c0110aed049619f810d19bd00ae0f4802b0782042409241158ee61b6c35783bc81cb004408a40d18b4e0f2c00384050435023e068819b011e1db421b80e5026a077c09991c3011a08a48b5861f08e60df41334135a38618040ef91151e8e1bbc1be861281cb0234114861481a3103c047c31508210236222808f000601bc03884190b56072c381860101ca1074849841501a204d4130808d03ee07ec17584ab161104d600180dd03be131c16582bb0486171c38f40d18b56104404780dd03960344001823908321c0c93d852d05ee10547b38826811f16ac20c8281011e2d543008411039604d4068817d042a13ec14080a10306023c23e8261069e10ec8c58a5f04be3954101922705e10a060e58411026a03440be82150c021ae48c1840d01f611f40cb80e684bf072c208813501a205f410a80a1011e060c23e9108826b470c0e5817d042a104412f82ed03de04d414042ed839605f410a85ea82fb007c208860103be134c88a852d05da105415d89d102f9134e0ef8601003e104412f91c309a607ec21d84150c26489c38f40e7883a039a1d0d1950495072e2d484110b5218040ef81cb0d120aea0e5c5a90af61c4c38785870b32072c06e82b105f20d6a0e5c3a10e261c3c0e5860103be470c1be868d093d1bf62f589d12425072e0e585a90822470c34482f9028e013c37e852c839716a4208825f2386072c02782468b3302fc18b42818dde0a042cc41698eae05a213bce991e3209dc77b463d8bf618f22e1c4c30982170c1e7471d868e000a38cc87304911c360f7801e879710e400342ad878e494a0e9c34703a5086681d82191a75083686282ad0e32083210dd1bb0436178a1bfc02700020bcc632870c805b0f2c016837e8e372934558888114dd1a2e5d9832b17f119ee4fb8c3c8b1b4714018858c892300c42cb4115882604545aa404d82c2124401c804c8c9b270c25bc05506b5127e2d4819f0cf508c63a687370e8a193424f4171846238244fe8170848f091c00f44ab896e12ac8d2868a82d3189c3088168859f189416742df85be12fa38cc5d704951be611c80028dd308f4001464f81ba01ea08ec2d921ce0472108c21100e9055e0ab839682471cd4091447da1f60d3a067c1c3019d03d607a8b8a877700f407083ba843b1c6410e86eb0dd2192223cc437083d0ede32783b688ef11e423b847c86b7090c001421d843a1c6218ac5ab0452168c30a86f9048601542d591750b520c1a175c31106020bac1ad83148e1b131426087350e7a141c15f46f9803e16ac03d46ad836e026485245ab8062168c2d5898d0b56168c21d90430e3d)) (q (ReplayFast.packedGroup 6 0x1394545429d803a0a741fb8cfa853b10bc20382a902a6154c2a884bf24a6130439e81a10a0a30e462c84e7154d054e203801d0aa61544250829d06120c440a9842f24a612fc260873d034214140bdd1b918b1054e2038409003a128414e83090622155c2a98551183e25d40a9831f05be136c0bd82c2863f00742d283b88587101c00e84a1053a0c2418885570aa230948178ba7039649d44f9844b05862fa417e858e8587155c2a88a8b06560c7c161927b16f90c7e397818907c21d52188c5570aa61dec188842f062e30845f3844514060b6418f856703322a245bb84ef18450c7e39785570aa6064c3b98c230e122a2218bc42d0e6a05ea188c4bf0da61302184c2a905731dec0e5872f0aae154c2aa8437088a305460c8a0117ca2cac16c8bc905720a54577836905db0f8452542b98aaa155c2a98c1516562f2439787330eda1dcc6648c1d18362bbc1b5881a8553154c2aa85510bde0fdc623429d85520a7422183f70bdd0aa62218011003a128420385570aa6154421c8c1f02a60aa42d283fb0b760b7a154c5510aae10e42038553183e054c00884090772136c88084aa853b155c2a985550aa2311c21e8c14851b0dc472b427985f600720e3c1c719f9078e69a80851a55072e07c840501f202940e580311b19072e00e84131aa6105415c828d19b234d4243808482f71ccc255414f8a5e05340e6817a81df072c1ff40718cc603bc184402f8bfa076a00ec279005e053c03881e3199e00742098405198e48c46614279805e053c0f1801d0826121466341e3882e00be038802f1bce34841458db882930fb46eb402f87c605240a78071003a00bc65d8de71bbe078c918840b1bad078e01781491bbe121400e402f803a12240f1814900e200bc70f8d350076096c176402f83c601c400e827900720a7464e8071003a00e414e802f055238943748d55007a0c446ff81f70f0215d2188c02f22450aa601e801d00720a7403883d7224637fa13cc02f03c60aa4038801d1a7e3364639923922ea09e441880571a0a1e040fb8d26855301c400e803b053a33f410d8c9c8523084c22741e3803a05240a78cc7091e0aa401d8ca6805f00bc14881e301c20b760188c7c83c7053c63380dd07c2332a017c14901f2007416e802f091e078a017c02f003a0aa412d829d05db102c702429d8b3a0a7216ec071057300c46ce42a9803a16740a78071199e331c14ec3b724710a460a78cbb01c2321a12dc7b307d905260a780710836101c6678cbb19860fb440588010292122400e42238aae15442f7845d182108262a985550aa2314429a8c4683ef155c2aa83c483c700c46c841d78c222c1a0adc28d1a61053e0ad814e838f0a3466c415b851a00c468740858102155c2a992330109053e0388d3f00e2490a08dc3d51bfe38841f18c9c81f300c46c140a5806232d2038c0f9082a107400e83150832046c2ce8489014a331c1f08ccb0caa01c40a4cca1194d046e91f8cba81f31054204841d003a330c6eb80f90832381207cc0f91a561bec18a83e11c0e195420882731ad502162a98551246901c64008805101620d4042807119621bec20840f98aa615440e0848f1005029691b880f186d01e63b9884080e3154c2a88520803b00c46d1400d8062292400e8071064e01e45b9832b16d21aac006815b1709003607c85cb014a2e0400689e300f22dcc08d82cc81f301e45b980a517021d940388a4906562da400689e3037a007418f8b8506ea0b3430880f90fea437c33b846281f3007403883270db1029603c8b73003a2924038832b16d20cd41118b1480f301c4193922d00e201e45c2832720fa02945bf407980e20e0c03c407180f201c45b991f7003901c600689e3149206f4038838f0ff61e6403c806720ae10dc5bd407981f22922038c0710ff61e643fb87a7071600344f18a49037a05245c0853316fe01e403380d7023a063c04a813b0206057456381cd23210526524844301f313ac5bf4071a0aa01c45bf40e58c924222060c0310ebd02965c0800d13c6423c6a58ac6813b000484d401d803a2e0a03ccb7316de18b41b58545170901c61ba8373170a1514563401d89de2922006c00d003a11145a484eb147100762238445003a01be54b802389d630f200ec2dd088a008c00e83270cea261c19a85d100de2a6c08d856880df1aac0ad4023838e06fc54a401d85ba00c483887f910b2008c21d801c80470b7401890710ff2216422284eb05aa10ec608401d85aa2a12006c2dd03c6146c006803100460074223806f1cbe0ea40fd824b0b4a178c215829107ba3e5a037c44700de01c493d8caf048901c611d843f0ca501be3678653131a0a4412281fb054a075a011c023017e1be403785d322de03745ca4023803a45bc06e80bf0dba082200ec38b003a0cfc17683750d2219fa00ec01d067e0c9c1c582ed0d0e1a54348841f07a50076193838b01ba45bc19f82ed003a11241e68b94803b038403c807100de02fc1c584470a9e0bb400e90590d0e1a54348848109d6142c18b81a70cb6008c0fd859b025d01e619384470392210c00ec6770716153c15c82ed21ca1a443fa809d10a63544462400d8a360b740f18445001a007405f8079042a1be407082a9013f02342c2407980f2209c36c90b9006203743e68e5f011a170420b851880f30e2c19f82ed0a9e) (ReplayFast.packedGroup 6 0x33b403b815f0a4620d44028ca11a5501ce01a852b00e600d42ab8553086e493203bc0210396122c676407388da00d401081cb003a01dc2388cf1086e19a423483e107aa005c67c909b19d100d62a98551006a01cc5818557183e029421d8099141d00d60e580a5003a19dc3968557031a06240c987290aa202142858407083214c429a80ef21fa036407a8c11188200d45e8843b087205745038c3d0e0e21dc43788750f321f9442c8357049a42fc006867b1cf60f9406b40f5804203d40188cdc81eb03bc042841903960ed40528e1708fe056a06cc0850a6a14c420c80730aae154406c40ef810a14d4298841900e6155c2a880ef01b32bc457b8b0b01b210e40eb40ef810a14c403980a50aa203bc111843b0bc900d601080a5039600d4676825b19f903be0428419004202940e385570aa2041454580a502ba021429a850b0e5e1cb42a8843b0872026450a825f14210216042844700e602942ab855108722bc404c8a04810b01cc0e583b5003a03bc87783f70876109400885a909721adc8b385010346103433483ab086a053407a845d097631ec22087750b2a021207ac72d031a15542a88bd7248a283462680f50fa22e1a0a6c5a90e26186425982ba81df00c403980a50aae15445788a8b029a10241fe80ef04f6055411182651ab905362ab855100e62bc40a6808482ab00c4010810519b9054e0f18cd8810b00840e583b5014a37041898ce1010a371a0a6c021014a05740b18cf481df00840528cfd02be387a039c073004210640c0407380e610e40e585530aa203bc29b854b0a92315c62d8c39091600843088cfc81df01cc01081cb076a154c2a88cad084a10bc1fb82a90a4a05ea06cc0210396122c67e40c3890633d203bc48b039501ce2a985510aae307c01085370301008601081cb076a030c212850b003a06ac11582090cd207f48518073002201dc21c81d50aa203645c582fb22be059c5858adb160e05a456440d9845600740f8822b041200840e583b50186109427e80730866007433481fd214612f40d383c90862114c28581ab0876004403b843903aa1cbc0c481930e5215440b38b0b139a2c1c16b8ac101b221e43ba839908e645d412540d98e5e1cb412f40c3803a072c1da8021035608ac104866903fa428c039801100ee07542a885a9083219741d590ed05fa1aa406181a302aa069421a8775079221e406c81528187007410481d505fa08ac010841921da01cc00886690b520eac0e583b5035607f4851807701ee15441fa8507078e1ccc21a80c303360d4c1d1826a80ef19a429b814d084a16a47fe80ee80e7075400e82090cd207f4851822b0356008408181cb076a19dc3968557031215446088c2904a209cc87684250a0e0bec5e5860f0e660bf481d8ba700e62bc403b8be915160c241b5839280e70624394807284e715440d585570456007429b8af103e2059a128c5510aae304400e86690cee1cb40c681890e5205348888af1051a2f2a0eac01d041219a40fe90a3045600840e583b50dda075429a81a1084a16a438986190022136c15d84cb244908260818021035608ac0fe820904a21404281873d0342130a135c87902a50946115802121fa06ac397872d0aae154428585350a6e059c5788b0b15b610e4583836f04bd059e11585350a1606ac08180a5003a19dc3968557031a0624394855104a2059c3d788770e0e30a421d8099142909461158535035615441b6837917c1082687e801d0cee1cb40c681890e5215542a88c3117ae09ac104853704a109ae87e85510aaa2f5c00e86770e5a06340c4872919a619bc6288251851a2bfa0fec22b0356008400e84a709421404281873d034245ec2f78439097207f2115c1ab0042029400e85570aa6154460f822b087607f400e85a90aa615445078cfb0aaa311c2ab8c1f154e019c2778c590d0a494c15683c904fe45d463c827318e508ae0d585530aa230e42728aa680e3205c03841f185f6457a0d5c437003a06ac25384a103e20c5c22182b883e300740d584a70ef612842ab85530aaa2a2460a8be7205e07c41958ba483e3155c2a9801d094e1dec5f380210e5e06240fe84450886183c5018511184106ae2ab8553086e06ac29581f0835710dc2ab8553035607c654484e5181d06ae0108445086e00742ab90ed1a3a119417e917520fa0d9c0a9c1cb014a37046d98d1b190648dc115845b1031008614e8437053a054c20482790206007417e81ab04a234748af81f1004211942e284490c560f3a010c15308120a740d58d1d08ca00820f8c01d0cee1cb42ab818d03121ca42aa8c0d15de30741468bc8835711e455d402188120a7400e82fd20fa054c13c855704a2457c161903b03562a145f1802117460cac6d941ab84f200748af8409053a094417e907d020619dc3968557031a062439481f103562b845f68c351cad07c600e86770e5a155c0c681890e52288c54781f11cad06ae13c801d05fa054c14e907d08120944161903b22be072c1da855706222bcc5d58445035609aa188c279003a0bf40a9829d20fa102412882c32076457c0e583b50cee1cb42ab818d08c22b5c567844506d609ae195917504d50b0e00e86770e5a155c0c68555181a2bbc5f28a8708c2307214ec551053a155c0a982c318210c262ab855106560cbc5f48b411b16181a161c5570aa2)))) (q (q (q (ReplayFast.packedGroup 6 0x3742238c3f234e02b441e887b082e181406540ad8e8a1cdc2238c3f01ba469c10a86d680ff181455d4017802e01fc056401780fe105c00b841d07120d2c018844700f60f7a03fc7710022000432880ed00fe412c81281a303360eec1a683bd0d921e1c1ca407f883a17540008003077a1cf403f820b0682007a076c41d0ca2105c00b80ed03de1e7c363806c81db00042238680816f000432740ad8022107418e87710be2196203fc771002218c4866901f05660e5200bc07f002e10e4913841d0ee2004407680ad01f101fe21c9227088e01fc1a640178872106c20b8771088e004400b40ad8d9e3ffc1a6401787d617542ed8651213649440f786c9016e26d48d585ed002a005c15f80ad096903e634a858881db1084334862f13e5021e02884348003021c22180310001021e01880870caa1612043c5e1073e17842218a5f010e175c2ee84170022195c328841b093a12b415d860903621ad414185e10caa105c35386d1007a03b401a83af142e011406b846f06ea09bc09b832881db021c223807c810f1954330404782b2069a004c44f1f61000600480f90002005417f400181f203b404385dd0bc219542eb8447002202dc08980f70976011c17f80570482209c7fa845d09360c64212817d0cae06cc0ac81d30001044e2f0882701f2175c32a80ed016e130c2ee8011043e046422391610b0902de0d08199087202da07cc0f90256111c8ba81a9033210e407685dd0caa175c00881132356087c0a885848227011c35340f981da17742f0865500221314260821f008e044c04580f8822713142ee84c101ee00443a287350bae044c2cd8119057d044e22380110caa178407684c1098a1774023821f104e1ffc24d915d04cd03e6212849b104d03b620580870caa03b435281ac81db17742f085d700221fbc85a860b05be117c41340c9889e0d42043c0870bc2177490d823d0caa175c00880310b8202241708d53094a03b4221849107221b0c52f8145155e2adc338850f0b362aa2044c0310c51021e08d80890022021c08980f8810f021c8aa8655047a105c045806c810f17842ee921b047a021c0cc819b019204b4045820d05ea337a096c0430022009c07b84390b85032608d8089888e0332043c11b008617842ee921b047a175c22380890086004408480c9010e022c22c812d0419032608482f303c2009c0d3903b01ee0f0406485c2823705cc0b781090022028c08b80f985c208f40188a330d4d03d6045917c81df16941be85e681d316b42fc40d98e1e1c4c0cf84c681af3b8477a828b06250016002901c80b700148394035806a1a6c02d40a582120902038d1970cc1016e01a86910a8a209a01dc03b0abe3c8201dc03b006e3baa01ac54b0e42158c06b803500e2016c008841d1252102421a80a50486092c030821081af00d406b85450895035e02d80110ed6035c46a8d9881af19541c840c38ed20872052c6190c3a16ec269407382de052c13e4071806a08a4936405b8a9619f401a82290e4100e60518450806b02a40e480110a9605fa010c5a508420aea00ec39b0d7d0016002803505b90016010840b00b60084002801d091600e41f08e0704b61074712405b804200f406e9123014a00c46c4403587c6007603980f8800b00840028035000a008402d80a30042022c00e89ef0952358469082711b71016e00e805b1aa60074010804300ee376c17d80711b5101de2508c8080e301c403b405b80b60084008847c80b7029401084171ba500160528021003a001433480c300861284851805b01ae03a422c80d9097a36fa074c021003a128433490a30022010c06b90051902159c23e873516350366010801d094219a485180a50116116425e8d2704e2359a06bc1cd1901016e010801d0942010c02d80d702e6320202dc021003a004407b8cfb008602940438583004e088c02d8483083637e206bc021003a128402180d702de320206bc021003a128433490a3014a069c09584bd02a2349c6b382711b7d030e01080d701860294674807f004100160528021000a33a406c807f000a030a06cc0050042035e07080c387c631b2002c0d707c20f8c06180d9000a00ec010840b083a323c12d8c9c800b00440108043206a029401085570aa615542058ca11002202c4108457000a03a41f7802700ae37b206cc0a51be6325470980dd248d035e06b83e318e5035e052802101c2491c69340c3804211c4241841b1c1d02961ea80a500e60f6c6f140a580e60f5403b88110f0607dc6a683dd0dd2321a042c49f0e1e076a017c3810b4a484c01782ba80ef008420e840b0292379a039c417004100d620b8ce4804301cc20380730042072c01a83e107aa0f8c67c8ce91c4231b201ac0350ef601dc01081cb014a1cbc2ab8437088a110c042814f01ae0c5c5768be313fe030c60940d7804200d4042814f0886111421b877b0396029439785570aaa2bbc5f28c191402030e0ae82d905d9021601a8443088a10dc042877b00e6072c052872f0aae154c23c8be71842280c16c80c302ba0bb2061c077039602941d28805106a154c2a8852304f635ba042c073010a10240e583e11c49021603981cb0812046a03bc021010a072a039c021039601cc03b80858916030a03bc0a500e601dc91b880b100200840e58ca102a501de0398021039602942a985511c0a) (ReplayFast.packedGroup 6 0x34c57c818d0105034e504833505a6070c2a28c450eb60e5c3fd879903d610dc6094083866a282416981c301a61e5c3fc8d39071e020c1cb8c4506d2310c3a9879b17a5034e504806505a6034a0c6c0991411033e5fa80cf086e06820bbd14b152d01c603884f709e6344a095c12b09d613fa0bac37305d505be114808d02bb1074065413d80060f7a010c0210d960552051c15d07c218e2009c013013e08a2009d22d027a028c21c867d027a004c18a80a323ba188420885ff0876021c4e180ca827b19f489280310caa10e420a82430217489c5ca40a38cfa105401880a30f1e004c6f88b948147028c2d485df0db1028e09e819b1eea00443ba8013061a028c2ff85fb0c2e125c752864a802703c4085841500261de41d0410b882a1dd4009c3a30336163c07891f3061a004c05185fb0c2e18041c386650d7e0902009c3a30336163c078830d021615e42c085fb0c2e04dc24b80130cca091c03083d10976199a085c0f10f62195421c86ff0699028e05181690215028e3ba80a282171dd4085416982d2000400891250f1e1a1c01741698002127c082c0110661027604e816f0062041481e89db147e02745a58b3709c20b345ad87fb0f3228fc81e89db086e2d0c059840e820b02747aa8b6302d21a4451f809d1696041403c84cf16a104160188b6302d21a4401a8ac3013a2d2c0f28b570a2a0c9c81e81050dde08a40ca410582ea2cdc51f809d16962d8c01a8ac3020a40f44ed81bd165a2b4c10090bc82d328fc04e8169169505d604e816f969605bc5ad84e1147d051628e819e813b28fc84f8a3f028a02740ce8b510a7a0664354852524b211ec347409d813a2cdc0e8829302e9027681e817716c60e2c3ad818d1586145c04e819d89b228fa0c6c38b086e2d0c81e89db0a7e063419b8031107d05de29d8031207a000c0c68e6682df388c5a58a3f23ee05a62738192828b13bc0c9407180e234e205bc6550b0a19840a28789016e105c01881ba828b19840b4813681cb1bc437a80e4812302443f380868247189c449411989f61064091410f888e108a084c2c905ca476c0ff88a30dee0a6a051c5390db5027604e80a302122ccc5ab89d706ee10dc12a8b3e8213051459889d516a216bc12a87ce81472af40a28abe813b2d640a28b5280e320a427c403980e205cc0b78109002200e2038c043081602740bb8173083a0bdc08c810f0696028c2b3873711461a8403840a3802205dc0b7817300860c3c330808b050d02760bb816f16aa000c13a817702de05cc0518777002e10e4894809d19de0d3a051c41d0cc217ac051841d082e05dc3f1816904c606740e2416782ce007a0e3c02703f21a820e2c44b22d20f9a0ddc439243e06e67f9859305160f620a7c713029d06ce3ae85ce8357027c22a41a980820a120d1c0310d5904d63b98134834302cc6094193a31e2d7483d81931c2a2ce48c78b5d0346151456281b903262d843b281a1231e2d740d1854523f5068e59c8b6506ea068a0d2c56121bd068e59c819316c21d9452081bf0343403459c819316c21d948c78b5d088a10dc4ee8af51689067e0e2883703161eac41d41939482110c2758b5c82eb41f42f5809f00f6462c3bd817508360ada0c6c343147d06261bc81bb0a3a1844296872b10d505fe1ba829682fb022c4ec417b893249f20b4c6050c1207ba0b3c0010495058e1fc843482bf1da444181b081cf12dc65f40dba396027e06d8447068e027c1a485eb067a41ec07d87890af2081c06f918a813f027c06dc3470e3a036c2da8349088e17ac3518abb082e0f942be40db8e3a073c07380db0195057677b827704e20a24756415b80620f2c7d141558b4a038a043c057010d054e31380b10dce441414f41518b4a2c42042c085045248b2042c68908122e2c18184150c3e00441d580851729053e210804e829719a40d7849908d60aec301856c829316f407141458a520c5a09bc5790ae2038a096d059149a08bc556412b954a1344558412593fa149208dc4b90e2610840a64113845e029a07cc2a116e903c62d1824a81c717a400085e281a301040038285018e0342056c0e3015903be55b8a51110229c2076cd3b03fe0862071ca5506720cca056c1f51789029e12e874316cd022630f8619058d01b604687cc8057022403680e3088e0374076802b009217ac8e480db028e11144e485c9014313ac1364089806201b406e80ed005602b420d8f1f044e3e747d3869d1f4101b601580ed0b6e03742238049239e02b406e808880930854120402b828e02b439f873701ba07747a180ef1b1600ac02480bf054a07e403680a11c1200c41b180f88143038c05380a101e2009a036c0ef01ba03b410a8306809310ec06e8f43088e02b42db82e90c7a01b2015c0dd088e02b422285b70392372c21d89c9159602a40d1855d009200aa077c4470b6e473c7a180ad01ba03bc152806c81f316541ec40ef888e12542db8de081db02b4222873f0e6e037422382f101de32bc07681130d2e03e407180db01520d52089c44501da111c39f873701de0bc42c780dd195e02b434880f9015200c411282e681f31a5c34886330c0a17ec30187370b1e1cfc3a28e0913fa10940b8854d0a1203e42ad92770062100207cc321024a119a05dc0a9017503b606e84470e7e1cdc0778caf107a16dc43d40ad8b6e)) (q (ReplayFast.packedGroup 6 0x1a4434d9152806f00dc0b78585001200dc0b7866c806f06740048445006e023402488270d3643da024c34b006e023400481df0d22030c285835f237e02a42228323040a03042a384ae806f0124070803700b60d2c02e405b806e0024024844501c2209c018869b042a15aa01bd1bf001202a422280372012016c0358175142d01ae3b4879a806f11140048327237e02a401b8aa309d613a426e807915ba1a6c08c8a1a806f0c9c0048147088a016c01b810c80b700c4070832723e600240a387cd0092016c2e581950491016e19380a9088a46fc266800900b60d7c50b8113021d016e0188327015211148df84cd0012297c19182050d22016c285806e80b7111422380c1025a08d4195822f16d500de15e831a8013111c02d8037088a317c0548b0706f22ab40da806d18021d6c0048031201a1fec3f887f70f4e027419a804901c201ac26c8c4d00e2024c5da83411cdd024e0da81210276139408180230d2e12c4226845d09ee315a038c445021d01b62228037088e016c5568009013a00c402480e1039e472462e833b013e06ac80b405b806e002405480db0062111422385c90876016c069862500da1744359882d149628aa036c61116bd016e21d84450b921334018805b0eca403486f87f90c4a21648118b4080b711142e480e1088e2cd453e85d100d6016c89291cf1ce5016e2228b3514fa01ac2e480e11ce900de06d80370152016c0c4803102e1016e018844700b602ec573405b888a133421d81710c22028201bc12b0152002401b8711006213ac1368a8321ca1fe421d885905aa2a3a01bc009039e472401b819309da290a01bc0fb039e472422384eb14a62ad455b80370366128c42a826114cd00de27480ee80570ec420e8f9a801346fc018820f01521114266802b0126016c2238c5f160e30043ad8049006e147c0368095083a00240bf406d81261114223805b18be02a458380370a3e083c266802b0b9230042b487f50f960124036824d011a032412b406d888a02a4266802b0126172402d844718be2c1c60085690ff61fc40388c570fe61f946928bdd01fe2e2419f8125046a3e4a01bc445041e02a4266802b0126172402d844718be2c1c600843b184a15a43fd87f100e2315c3fa88530f96207c4cc899d2226094c385872b0dc61b845ee8037012e026c0368257049a3492036c59f03ce1eec40587b907e60f0c2144037a2261b8c39585690fea214c38587fb0fe201c440f87af0eb605fc642816b0b3e00dc0f3818b027e05b202dc43b088a02a404985c90056133402480e100da2b946028be914fa1d5c312864710ba217c40f80bf01ba2dd407c80b917be379437281e907d20efc5fd85b31736016c0a18bff21da106473b40bf8126111453e802b01c2111c05f84ef18060d2c09180f10de5048e0708e6b02723e6a036c049088a03843b28123201a437c3fc862310b201b41718644812700ac0548445099a024c05d843b014302840988375059e13ac51140a181420b3c2758a8e826314741bb81a4812702a4098402b8152024c015813182e204ae22384eb156900ae04980a9005602ee275815e805718442238093005602a422284cd09d609b40a290590b9a04ac33885cb069620e2049c093087618440984093888e111421d802b01522e2462f8b07184a300469c82390fe62f748328da1049a09ec1108d2518ad00ae0548049088a038419f843b012618440bc85c9017616fc02480e1005649ec11d9227201505e6054817189d61114223826d145a2ab44178a7e812710ec054804901c2111c09884eb04da28c455a8a8301262a3a098c0a9009211140708447161617240698c5f180a024e116809282571844462412582de198206ec445088e03740bc8375099103760988c0081530384054817081a730943088c288093034c02440bb846a184426f4049833a038412580e1033a111c2d383a101c210ec20b819d009203742ec841323e6101470485a70ada1054015812b0176111401881250b2d0676070801e821b10ec0868cee82f304c409181bf0e35048e091871521bd04c66028b7511022f0a095c5d9018604c40ec4125840a04ac536851d0a2e136462340bb9c1202ec170836481bb489c09280dc81f303e45f441498b9a17440c940dd8b4e0522002c6bb0d7a1b04002404981ba05e402441958d7e2e52093c16f0b0903860708127011a032a0c8c34b06b501be3b4806e831b4784233830082f3036412041779502135c53c4083810644920b2c5d90d8a1b2c06c81df05b60d620afca83031228820a2cab5045e294a098c1370dd6076a06cc0d30d9e169407185bb0da205bc01881b881a705bc05e40cf8c4a41848784099886e100a041d26101b101e60bc8a6b06d22892037d0b90dae06440af8b2680472a5c0c6802317ea0d2403c806f0289008e0698023013a020c54b4079a45a3112037c023013a034c54b808323ee2fd2011c07917a605945fa8a9702ee01bc3b9802315f2034c50480990062019c3cd8c45059a1fec3cc80ce80f3059454b8177069601bc0988c450d2201e40ce416580de46bc0bb4145987a008c57c80d3028a2822098c0d314122fd416687fb0f321ebc0118af9013200c41bc81b702820594067843702620dec6094023952e0654011419d89b230ca0cac889031b13bc62140d3952e111401140838046) (ReplayFast.packedGroup 6 0x415c62a87950c8634ec83283ad172101162778039911241ec01881cd006a00e45418045156e1d940e18437151e150c3ac84d7016601bc1478a43154a2174193832d0f3202ac53380d50d6a02540948132800300040a840238002008a026c0011565011e0008b10807f0004556403980022ad2010c00118bd006e0008c62802f00040264007804239ac00b8fb1000e025c7db4007804239ac00b8fb1000e0f6c7e44017804239ac00b80391f9a006c23884831f7e3f1433480f7007e31bc03b401b8002011c7cd80391f9a3cb40108e6b0036169402882130c6a3d8a028c44f1e59011e01c8fcd05fa005a01cc0211cd600e47cd86d1003500e601c8f6309120a447964039804239ac1f08003047a3f22015c0390053010c02a8660802f005c7358021817a47fa00bcef50006005c7e48021012e0f6c7db40219dea000c00b8fc907c23ec200bc20f000e3cb400b8fb080370f847e440178916113a009c0d90cf9000622180470002000c13a80b702cd00060008013002e0e7a000c0130002006c12284170e01006e009821b08da004c000801b006201ac3db841b082e164423a820f089e00841458f9c8037004c20b80010e020912009c05b0b09003620a8005086e001404085a30092038c11880510ee60e9c02e800511121dcc0b7884100b20144009804f0062016c3078419005600a405a81970336141c036856f001a07cc011801b00f2189c67980b105a22fe2040c0490062001421b8b951be22632036c05b0de5018606c834c80bf0d1405d4015802a0242017c05b005d00760b4801c80bb016c36a405980b61042028c05b21ad013e02d84f48093016c8924047800a161201bc03101ad00be0478004803f016c017401d80b612e402f803703b6020a00cc16f003e05a430a4005800a016c00c841d0fd61804065401980b6001400c85a90822057200cc16f0db20074002805b224a006421989b480330074002805b008e004c3be816f0486016c7a183150de60062023c16f0cf90076018804e800b011c002805b02de00741c689bb02d2013405480c7013e016c0238049003b00c400e804f882a2e5200ec16f000a090c00e824b00c205bc04f401d8c3e016c0b7804f029e19ac026863b010a0ac400e4047800a05bc3b480470486187c30c808900ba024a023c00502de016c08284190021001602d816f009a1064002801100b61a0c38780a10109001602d80310c32187c026816f0bd6001406f8059082a04f48aa85c70c81001602d85eb009a02740c98031082a1074204842702de106402d8149027a3e646ca8faf1f863ee475f8431010202e47e581c11002202c1f885f50bee001200cc16f0486475c0b7824301da4552003c40501a2451c04b81a900a2169c00380190bb2011c342811f2172021a023c04700da058a037c62513f50046008806e817700440844009801205f205cc011023502160048084815f002407a408980220222054c0090cc9029e0048360805f004401740a18022053204fc0090421026e00489d881330024326409780120612049c01104650236004815680ff004408b407d80220ad200dc009003501ee00480cc80f300241774075801248f2038c009137101b600883aa80c7002481c405f80220e0202bc01106a50156004807c80a70044179404d8012112a025c00900e9009e0088026808f004415d40458012271a020c009141500ce0048a18804b002450a402182de3cb47d88fc502de00847e68ca1100a20d442688090f4a142c0168fa5020e058491d84ed0a4d0086227820f0b4205bc17c80d901ae056c1f28021051603ac026402180063982005c00f0096002c22184370a8214ec3158df100be1c7a007c00900f6003c11f802100ea015c0188025082e2e52012c127001d0086007803d024d003e01880210a1a003a010c00901ce0d6c21b810a801f1dec010800f00d6002c004807b0b9608f40b48155195e10942dc843707d206b41579159015e066c0c382cb0e46033a007c06b0016002481c807b0022018c01e864d0f6e003c2e5823d0b4a04dc0c18559014e26e40c3920f02ee0b140364021806600c47ca858b0f6e0e72007c06b0012003c81c807b002200f43268caf038d002e0298041007a002c004807b235e004401285d90bbe1b1421b88892136011c01081db03da1bdc01885950089011e004807b02d217640088070804b1a5c01286c71ed9009622184370ee610840298041007a00fc005800900f646bc00780470332066c2b280550a4a06bc5ca8025203e0abc37c81fb064a09fc11b404780122224029800b0ee601ec0079039002202d4203852b083205ec02380558d8e04d2023d25306960c9443986af0db6422408a835d025e14e41518259008d014e363800900ea014c2b2830b00f60154007903900220d6c2ec81690a56222420d8159070a076c038c07f10f5014e004807b00ea0aac02980570a4a1dcc00790390022159c14a819700f203642ec81690bbe1b1404680fd00e245f42124025804a27aa046c66908d6052c07281b080f3002403d807500aa0642038c299013101b654084d917f90166204805880d7111c03d8001048628cc223807b0002039c000871e80b7105402d86550e3d0176387858680b705bc21c9227069a10e400184471ffe05bc9138718809305bc37e403783b61352004c009006e))) (q (q (ReplayFast.packedGroup 4 0xa400480230c220104182810109e2106c001802f1e41000e018800705163e74227820f00ca000c14040338062001c7d3828b1e5d00be78f8f2902c2124a014c0370062001c10b828b219d009620b800e803f00a42c2400f800a16140278049082a003400f85a900b2028a004ca9b0c22008a002c00f000a00d4004400f800a161401a807b01e600140188007001e00462df828b1e420f8c721400f801e1a6434880d9008d003e00780050e41003e002841b0b090016002816f00221a4424f8717001e0dfc1234011802205bc1834011800a1db408184190ace065c635816f083a00941d880050eda19f420c856703320c54018841520fa00d430c801100fa02b403880a700d20db40a08eb507c6068a012c40d00c600ba004c66100121612010c01b006a00942758067037a006c01a8017004231849068c0500660cd41958b5f1772017c36f8be1171a093c0a94033803600d4019802589d60092019c01b006a00cc27580208067006c01a80330ec61d949068c048067019c0de801b006a13ac9068c05011a1f7408e87f7031e025446287a7027615240818180803700d4018907b111200e402280330036302c028828f086e30b2028c01b0066019c19383350656064c5de8051185a1b7c5c88627241e0b042e58f0a80a300cc03381bd09b2) (ReplayFast.packedGroup 3 0x5c00a863b04d100260018661000a002406c801300c2107c2de816502a900260078031000e105c0084003801e1984045801f0136000c00484b50836003a00fc0030a92000c004800f082e12d2004c00f0cc2022c00f802b00e604440b9807f0cfa015c0524003801e19840458031000e009c001801f005601d4237908f005a002420b847680130014018800917f20ce40104003804e00cc0188007000a00dc01282a70076002401186110082000c78f8f211e4e0ecc4314027801e009c20b8028804f003c330808b003e010c015807501ee06340398173004e014c8438203018a069a014c033001e00c40038005006e)) (q (ReplayFast.packedGroup 2 0x340008005009e00740b7800f01320062000c00f082e001c0018661006200244c680d900260594000400980061984007803d00160042003c003001e03a40188007001218440118031000e00243088661001e001427284dd09c600fc026907b111209b405785f28013003c3308009007a02bc00d80118096) (ReplayFast.packedGroup 0 0x50002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26170 : (runProg 6 (evenMask 217) (s26170,get4 s26170 0) p26170).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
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
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  intro h22 h36 h44 h76 h82 h88 h90 h94 h100 h102 h104
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u86 := (R u22 Z1076 22)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s26170 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3632,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z960,Z4877,Z960,Z960⟩,⟨Z1912,Z5747,Z1912,Z1912⟩,⟨(R u113 Z2733 113),Z6596,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3885,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u22 Z1089 22),(R Z5010 u76 76),(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨Z2146,(R Z5986 u94 94),Z2146,Z2146⟩,⟨(R Z2991 u26 26),Z6899,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u65 Z452 65),Z4202,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u94 94),Z5182,(R (R u90 (R Z1336 u82 82) 90) u94 94),(R (R u90 (R Z1336 u82 82) 90) u94 94)⟩,⟨Z2342,Z6168,Z2342,Z2342⟩,⟨Z3196,Z7159,Z3196,Z3196⟩⟩,⟨⟨(R Z722 u94 94),Z4660,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5491,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2534 113),(R Z6362 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3318,(R Z7434 u94 94),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3697,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z979,(R Z4910 u76 76),Z979,Z979⟩,⟨(R u102 Z1968 102),Z5829,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R Z2801 u86 86),Z6696,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u102 Z277 102),Z4038,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1154,(R Z5044 u76 76),Z1154,Z1154⟩,⟨Z2172,Z6026,Z2172,Z2172⟩,⟨(R u63 Z3024 63),(R Z6918 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4326,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1390,Z5240,Z1390,Z1390⟩,⟨(R Z2369 u38 38),(R Z6195 u82 82),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R Z3228 u94 94),(R (R Z7205 u82 82) u88 88),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u79 Z747 79),Z4714,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1656 u88 88) u94 94),Z5607,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u49 Z2551 49),(R Z6398 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3417,(R (R Z7518 u88 88) u94 94),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3762,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4935 u76 76),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u104 Z2066 104),Z5849,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2872,(R Z6749 u82 82),Z2872,Z2872⟩⟩,⟨⟨(R u79 Z340 79),(R Z4096 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1190,Z5069,Z1190,Z1190⟩,⟨(R Z2237 u108 108),Z6068,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3086,(R Z6957 u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z621 15),Z4466,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u90 Z1424 90),Z5288,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u102 Z2388 102),(R Z6228 u82 82),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3255 127),(R (R Z7246 u82 82) u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4747 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u36 Z1770 36),Z5656,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2633 113),(R Z6503 u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3495,(R Z7556 u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3842,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1071 u86 86),(R Z4987 u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2121,Z5871,Z2121,Z2121⟩,⟨(R u49 Z2930 49),(R (R Z6795 u88 88) u94 94),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u104 Z392 104),Z4138,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R Z1259 u26 26),Z5140,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u44 Z2255 44),(R Z6127 u94 94),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u63 Z3125 63),(R (R Z7039 u82 82) u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z690,Z4536,Z690,Z690⟩,⟨(R Z1496 u94 94),Z5310,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2454,Z6311,Z2454,Z2454⟩,⟨(R u63 Z3271 63),(R Z7317 u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4802,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u44 (R u36 Z1832 36) 44),Z5704,(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨Z2691,Z6556,Z2691,Z2691⟩,⟨Z3577,(R Z7710 u94 94),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3641,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z966,Z4886,Z966,Z966⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5751,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u113 Z2744 113),Z6620,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z225 65),(R Z3976 u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u22 Z1093 22),(R Z5031 u76 76),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R u44 Z2150 44),Z5992,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u90 Z2998 90),(R Z6904 u82 82),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R Z483 u26 26),Z4224,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1341,Z5188,Z1341,Z1341⟩,⟨Z2347,(R Z6174 u82 82),Z2347,Z2347⟩,⟨Z3201,(R (R Z7177 u82 82) u94 94),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z730 15),Z4680,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5503,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2538 113),(R Z6367 u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3326,Z7459,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z35,Z3735,Z35,Z35⟩,⟨Z983,(R Z4916 u76 76),Z983,Z983⟩,⟨(R Z1998 u40 40),Z5834,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u63 Z2826 63),Z6708,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u102 Z288 102),Z4046,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1176 u88 88),(R Z5049 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2182,(R Z6036 u82 82),Z2182,Z2182⟩,⟨(R u127 Z3050 127),Z6934,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4360,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1399,Z5246,Z1399,Z1399⟩,⟨Z2375,(R Z6200 u82 82),Z2375,Z2375⟩,⟨(R u63 Z3235 63),(R (R Z7211 u82 82) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4720,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5630,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2572 113),Z6411,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3451,(R Z7522 u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3771,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R Z1021 u88 88),(R Z4959 u76 76),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u104 Z2076 104),Z5855,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R Z2884 u40 40),(R Z6761 u82 82),(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4106 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u22 Z1194 22),Z5098,(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨(R u44 Z2243 44),Z6088,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3106,Z6980,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z646 79),Z4482,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u90 Z1433 90),Z5294,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u102 Z2392 102),(R Z6238 u88 88),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u127 Z3259 127),(R Z7259 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z786 79),Z4751,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1809,Z5681,Z1809,Z1809⟩,⟨Z2645,(R Z6520 u94 94),Z2645,Z2645⟩,⟨Z3505,(R Z7564 u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3861,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u22 Z1077 22),(R Z4991 u76 76),(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z2134,Z5956,Z2134,Z2134⟩,⟨(R u113 Z2946 113),(R Z6803 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z406,Z4148,Z406,Z406⟩,⟨(R u90 Z1265 90),Z5146,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u44 (R u36 Z2259 36) 44),Z6135,(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,⟨(R u127 Z3151 127),(R (R Z7084 u88 88) u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z695,Z4544,Z695,Z695⟩,⟨Z1503,Z5436,Z1503,Z1503⟩,⟨(R u49 Z2510 49),Z6316,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3291 127),(R Z7350 u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z917,Z4811,Z917,Z917⟩,⟨Z1871,Z5728,Z1871,Z1871⟩,⟨(R Z2697 u100 100),Z6564,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3593,Z7739,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3663,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z971,Z4898,Z971,Z971⟩,⟨(R u102 Z1960 102),Z5819,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u22 Z2768 22),Z6660,(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u65 Z239 65),Z3990,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u22 Z1098 22),(R Z5036 u76 76),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z2154,Z6000,Z2154,Z2154⟩,⟨(R u90 Z3004 90),(R Z6908 u82 82),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z492,Z4240,Z492,Z492⟩,⟨Z1363,Z5211,Z1363,Z1363⟩,⟨Z2352,(R (R Z6180 u82 82) u88 88),Z2352,Z2352⟩,⟨Z3211,(R Z7190 u82 82),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z738 15),Z4691,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1628,Z5508,Z1628,Z1628⟩,⟨(R u49 Z2543 49),(R Z6387 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3375,(R Z7499 u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3742,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z987,(R Z4920 u76 76),Z987,Z987⟩,⟨(R u104 Z2009 104),Z5839,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z2841 127),(R Z6717 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4062 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1181,(R Z5053 u76 76),Z1181,Z1181⟩,⟨(R Z2186 u108 108),Z6043,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3061 127),(R Z6947 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z567,Z4426,Z567,Z567⟩,⟨Z1403,Z5262,Z1403,Z1403⟩,⟨(R u102 Z2379 102),(R Z6211 u82 82),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u63 Z3247 63),(R Z7225 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4730,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5636,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2594,Z6444,Z2594,Z2594⟩,⟨Z3458,(R Z7529 u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3814,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u22 Z1027 22),(R Z4964 u76 76),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨Z2095,Z5859,Z2095,Z2095⟩,⟨(R u104 Z2891 104),Z6766,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4114 u76 76),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u22 Z1198 22),Z5120,(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨(R u44 (R u36 Z2247 36) 44),Z6096,(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨Z3115,(R Z6990 u94 94),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z657 79),Z4502,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1447,Z5300,Z1447,Z1447⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6284,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3263 127),(R Z7288 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z794 79),Z4773,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1815 u100 100),Z5689,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u36 Z2666 36),(R Z6532 u94 94),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3538,(R Z7633 u94 94),Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z179,Z3874,Z179,Z179⟩,⟨(R u22 Z1081 22),(R Z5000 u76 76),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R u44 Z2138 44),(R Z5962 u82 82),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u113 Z2955 113),Z6826,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4176,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1274,Z5168,Z1274,Z1274⟩,⟨Z2295,Z6147,Z2295,Z2295⟩,⟨(R u127 Z3162 127),(R Z7091 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z704,Z4552,Z704,Z704⟩,⟨Z1510,Z5450,Z1510,Z1510⟩,⟨(R u113 Z2526 113),Z6338,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3295 127),(R (R Z7400 u88 88) u94 94),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z935,Z4836,Z935,Z935⟩,⟨(R Z1894 u38 38),Z5733,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2706 49),Z6578,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3613,Z7785,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3670,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z975,Z4903,Z975,Z975⟩,⟨(R u104 (R u102 Z1964 102) 104),Z5825,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u102 Z2787 102),Z6668,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u22 Z261 22),Z4006,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1129,(R Z5040 u76 76),Z1129,Z1129⟩,⟨Z2168,Z6014,Z2168,Z2168⟩,⟨(R u90 Z3009 90),(R Z6914 u82 82),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u90 Z504 90),Z4250,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1376,Z5219,Z1376,Z1376⟩,⟨Z2360,(R (R Z6190 u82 82) u94 94),Z2360,Z2360⟩,⟨Z3224,(R Z7199 u82 82),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z743 79),Z4709,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1651,Z5601,Z1651,Z1651⟩,⟨(R u49 Z2547 49),(R Z6392 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3397,(R Z7509 u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3758,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1004,(R Z4930 u76 76),Z1004,Z1004⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5843,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u127 Z2850 127),Z6729,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4076 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u22 Z1186 22),Z5058,(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨(R u44 Z2193 44),Z6052,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3071,(R Z6951 u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u44 Z585 44),Z4458,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1413,Z5266,Z1413,Z1413⟩,⟨Z2384,(R Z6222 u82 82),Z2384,Z2384⟩,⟨(R u127 Z3251 127),(R (R Z7238 u82 82) u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4738 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1755 102),Z5649,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2622 113),(R Z6495 u94 94),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3467,(R Z7543 u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3829,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1064,(R Z4983 u76 76),Z1064,Z1064⟩,⟨Z2108,Z5864,Z2108,Z2108⟩,⟨(R Z2907 u88 88),(R Z6779 u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R Z379 u40 40),(R Z4119 u76 76),(R Z379 u40 40),(R Z379 u40 40)⟩,⟨Z1202,Z5131,Z1202,Z1202⟩,⟨(R u44 (R u36 Z2251 36) 44),(R Z6103 u82 82),(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨(R Z3121 u108 108),Z7025,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z669,Z4528,Z669,Z669⟩,⟨Z1490,Z5306,Z1490,Z1490⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6292,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3267 63),(R Z7296 u94 94),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4780,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z1822 36),Z5698,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2682,Z6540,Z2682,Z2682⟩,⟨Z3561,(R Z7639 u94 94),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3879,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u22 Z1085 22),(R Z5006 u76 76),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2142,Z5971,Z2142,Z2142⟩,⟨Z2986,Z6854,Z2986,Z2986⟩⟩,⟨⟨(R u65 Z446 65),Z4184,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1318 90),Z5175,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2319,Z6159,Z2319,Z2319⟩,⟨(R u127 Z3166 127),(R Z7126 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z718 u94 94),Z4640,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u22 Z1520 22),Z5462,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2530 113),(R Z6352 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3299 127),(R Z7409 u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z949,Z4856,Z949,Z949⟩,⟨(R u102 Z1900 102),Z5737,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u49 Z2719 49),Z6587,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3635,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z961,Z4878,Z961,Z961⟩,⟨Z1923,Z5748,Z1923,Z1923⟩,⟨(R u113 Z2738 113),Z6600,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3886,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u22 Z1090 22),(R Z5011 u76 76),(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨(R u44 Z2147 44),(R Z5987 u94 94),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z2992,(R Z6901 u82 82),Z2992,Z2992⟩⟩,⟨⟨Z459,Z4204,Z459,Z459⟩,⟨(R u90 (R Z1338 u82 82) 90),Z5183,(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2343,(R Z6170 u82 82),Z2343,Z2343⟩,⟨Z3197,(R Z7173 u82 82),Z3197,Z3197⟩⟩,⟨⟨(R Z723 u94 94),Z4662,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5492,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2535 113),(R Z6363 u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3320,(R Z7441 u94 94),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3701,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z980,(R Z4913 u76 76),Z980,Z980⟩,⟨(R u102 Z1969 102),Z5830,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2806,Z6700,Z2806,Z2806⟩⟩,⟨⟨(R u102 Z282 102),Z4040,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1167,(R Z5045 u76 76),Z1167,Z1167⟩,⟨Z2179,Z6028,Z2179,Z2179⟩,⟨(R u63 Z3025 63),(R Z6921 u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4328,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1392,Z5243,Z1392,Z1392⟩,⟨(R Z2370 u38 38),(R Z6196 u82 82),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R Z3229 u94 94),(R (R Z7206 u82 82) u88 88),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u79 Z748 79),Z4716,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1657 u88 88),Z5625,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2568 113),(R Z6399 u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3418,(R (R Z7519 u88 88) u94 94),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3763,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4936 u76 76),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u104 (R u102 Z2070 102) 104),Z5850,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨Z2881,(R (R Z6750 u82 82) u88 88),Z2881,Z2881⟩⟩,⟨⟨(R u79 Z341 79),(R Z4098 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1191,Z5070,Z1191,Z1191⟩,⟨(R Z2238 u108 108),Z6071,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u44 Z3087 44),(R Z6958 u88 88),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u15 Z622 15),Z4468,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1425,Z5289,Z1425,Z1425⟩,⟨(R u102 Z2389 102),(R Z6230 u82 82),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3256 127),(R (R Z7247 u82 82) u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4748 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u36 Z1771 36),Z5659,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2634 113),(R Z6504 u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3496,(R Z7561 u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z141,Z3847,Z141,Z141⟩,⟨(R Z1072 u86 86),(R Z4988 u76 76),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2130,Z5872,Z2130,Z2130⟩,⟨(R u49 Z2932 49),(R Z6796 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u104 Z394 104),Z4140,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R Z1260 u26 26),Z5141,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u44 (R u36 Z2256 36) 44),(R Z6128 u94 94),(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨(R u63 Z3126 63),(R (R Z7042 u82 82) u94 94),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z691,Z4538,Z691,Z691⟩,⟨(R Z1497 u94 94),Z5311,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2478 u40 40),Z6312,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3272 63),(R Z7318 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u22 Z876 22),Z4806,(R u22 Z876 22),(R u22 Z876 22)⟩,⟨(R u44 (R u36 Z1833 36) 44),Z5725,(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R Z2694 u100 100),Z6559,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3578,(R Z7721 u94 94),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3642,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z967,Z4888,Z967,Z967⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5752,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u113 Z2745 113),Z6624,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3978,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u22 Z1094 22),(R Z5032 u76 76),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨(R u44 Z2151 44),Z5994,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u90 Z3001 90),(R Z6905 u82 82),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R Z484 u26 26),Z4232,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1343,Z5189,Z1343,Z1343⟩,⟨Z2348,(R Z6176 u82 82),Z2348,Z2348⟩,⟨Z3202,(R Z7185 u82 82),Z3202,Z3202⟩⟩,⟨⟨(R u15 Z732 15),Z4684,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1606,Z5504,Z1606,Z1606⟩,⟨(R u113 Z2539 113),(R Z6368 u88 88),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3327,Z7484,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3737,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z984,(R Z4917 u76 76),Z984,Z984⟩,⟨(R Z2001 u40 40),Z5836,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2834 127),Z6712,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4050 u76 76),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1177 u88 88),(R Z5050 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2183 u108 108),Z6038,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u127 Z3051 127),(R Z6935 u94 94),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4362,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1400,Z5254,Z1400,Z1400⟩,⟨(R u102 Z2376 102),(R Z6203 u82 82),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u63 Z3238 63),(R (R Z7212 u82 82) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4722,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5631,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2573 113),Z6416,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3452,(R Z7525 u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z88,Z3773,Z88,Z88⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z4960 u76 76),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R u104 (R Z2081 u100 100) 104),Z5856,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R Z2885 u40 40),(R Z6762 u82 82),(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨Z353,(R Z4108 u76 76),Z353,Z353⟩,⟨(R u22 Z1195 22),Z5099,(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨(R u44 (R u36 Z2244 36) 44),Z6091,(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨Z3108,(R Z6982 u94 94),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z647 79),Z4490,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u90 Z1435 90),Z5295,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u102 Z2394 102),(R Z6240 u88 88),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3260 127),(R Z7263 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z787 79),Z4761,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1812 u100 100),Z5683,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2647,(R Z6524 u94 94),Z2647,Z2647⟩,⟨Z3528,(R Z7565 u88 88),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3866,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u22 Z1078 22),(R Z4995 u76 76),(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨Z2135,Z5958,Z2135,Z2135⟩,⟨(R u113 Z2947 113),(R Z6804 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4160,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1267 90),Z5147,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u44 (R u36 Z2260 36) 44),Z6136,(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨(R u127 Z3152 127),(R Z7085 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z696,Z4546,Z696,Z696⟩,⟨Z1504,Z5439,Z1504,Z1504⟩,⟨(R u49 Z2511 49),Z6319,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3292 127),(R Z7351 u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z922,Z4827,Z922,Z922⟩,⟨Z1885,Z5730,Z1885,Z1885⟩,⟨(R Z2698 u100 100),Z6568,(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3594,Z7755,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3665,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z972,Z4899,Z972,Z972⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5820,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R Z2774 u38 38),Z6663,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z244,Z3992,Z244,Z244⟩,⟨(R u22 Z1100 22),(R Z5037 u76 76),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z2155,Z6006,Z2155,Z2155⟩,⟨Z3005,(R Z6909 u82 82),Z3005,Z3005⟩⟩,⟨⟨(R u90 Z495 90),Z4242,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1364,Z5214,Z1364,Z1364⟩,⟨Z2354,(R Z6182 u82 82),Z2354,Z2354⟩,⟨Z3214,(R (R Z7191 u82 82) u94 94),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z739 15),Z4692,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1629,Z5587,Z1629,Z1629⟩,⟨(R u49 Z2544 49),(R Z6388 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3380,(R (R Z7501 u88 88) u94 94),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3745,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z988,(R Z4922 u76 76),Z988,Z988⟩,⟨(R u104 Z2010 104),Z5840,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z2846 127),(R Z6720 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4070 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u22 Z1183 22),(R Z5054 u76 76),(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨Z2187,(R Z6046 u88 88),Z2187,Z2187⟩,⟨(R u127 Z3062 127),(R (R Z6948 u88 88) u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z579,Z4428,Z579,Z579⟩,⟨Z1404,Z5263,Z1404,Z1404⟩,⟨Z2381,(R Z6212 u82 82),Z2381,Z2381⟩,⟨(R u127 Z3248 127),(R (R Z7227 u82 82) u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4732,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5637,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2598 49),(R Z6451 u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3460,(R Z7530 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3823,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u22 Z1031 22),(R Z4965 u76 76),(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨Z2096,Z5861,Z2096,Z2096⟩,⟨Z2896,Z6767,Z2896,Z2896⟩⟩,⟨⟨(R Z376 u40 40),(R Z4116 u76 76),(R Z376 u40 40),(R Z376 u40 40)⟩,⟨Z1199,Z5125,Z1199,Z1199⟩,⟨(R u44 Z2248 44),Z6098,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R Z3118 u108 108),Z6999,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z658 79),Z4510,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1452,Z5302,Z1452,Z1452⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6286,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3264,(R Z7290 u82 82),Z3264,Z3264⟩⟩,⟨⟨(R Z810 u76 76),Z4777,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1817,Z5690,Z1817,Z1817⟩,⟨(R u36 Z2667 36),Z6535,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3540,(R Z7634 u94 94),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3875,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u22 Z1082 22),(R Z5001 u76 76),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u44 Z2139 44),(R Z5963 u82 82),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u113 Z2956 113),(R Z6836 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4178,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1277,Z5171,Z1277,Z1277⟩,⟨Z2300,Z6148,Z2300,Z2300⟩,⟨(R u127 Z3163 127),(R Z7092 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z708,Z4628,Z708,Z708⟩,⟨(R u22 Z1514 22),Z5457,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2527 113),Z6340,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3296 127),(R Z7401 u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z940,Z4845,Z940,Z940⟩,⟨(R Z1896 u38 38),Z5734,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2707 49),Z6579,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3680,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z976,(R Z4904 u76 76),Z976,Z976⟩,⟨(R u104 (R u102 Z1965 102) 104),Z5826,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u102 Z2791 102),Z6672,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u22 Z264 22),Z4008,(R u22 Z264 22),(R u22 Z264 22)⟩,⟨Z1130,(R Z5041 u76 76),Z1130,Z1130⟩,⟨Z2169,Z6020,Z2169,Z2169⟩,⟨(R u90 Z3010 90),(R Z6915 u82 82),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u90 Z505 90),Z4252,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1382,Z5220,Z1382,Z1382⟩,⟨Z2361,(R (R Z6191 u82 82) u94 94),Z2361,Z2361⟩,⟨(R Z3225 u94 94),(R Z7200 u82 82),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z744 79),Z4710,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1653 u88 88) u94 94),Z5604,(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u49 Z2548 49),(R Z6394 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3399,(R Z7510 u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3759,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1005,(R Z4931 u76 76),Z1005,Z1005⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5846,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u127 Z2852 127),(R Z6734 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4078 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1187,Z5062,Z1187,Z1187⟩,⟨Z2229,Z6063,Z2229,Z2229⟩,⟨Z3075,(R Z6953 u88 88),Z3075,Z3075⟩⟩,⟨⟨Z586,Z4460,Z586,Z586⟩,⟨Z1414,Z5267,Z1414,Z1414⟩,⟨(R u102 Z2385 102),(R Z6224 u82 82),(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨(R u127 Z3252 127),(R (R Z7239 u82 82) u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4740 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1756 102),Z5650,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2623 113),(R Z6496 u94 94),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3488,(R Z7544 u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3830,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1065,(R Z4984 u76 76),Z1065,Z1065⟩,⟨Z2109,Z5865,Z2109,Z2109⟩,⟨Z2912,(R Z6782 u94 94),Z2912,Z2912⟩⟩,⟨⟨(R u104 Z383 104),Z4122,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1235,Z5134,Z1235,Z1235⟩,⟨(R u44 Z2252 44),(R Z6104 u82 82),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R Z3122 u108 108),Z7032,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z671,Z4530,Z671,Z671⟩,⟨Z1491,Z5307,Z1491,Z1491⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6294 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3268 63),(R Z7307 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4781,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u44 (R u36 Z1826 36) 44),Z5699,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨Z2684,Z6547,Z2684,Z2684⟩,⟨Z3572,(R Z7641 u94 94),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3880,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u22 Z1086 22),(R Z5007 u76 76),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2143,(R Z5974 u88 88),Z2143,Z2143⟩,⟨(R Z2988 u26 26),Z6881,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u65 Z447 65),Z4186,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 Z1324 90),Z5176,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2327,Z6160,Z2327,Z2327⟩,⟨Z3177,Z7131,Z3177,Z3177⟩⟩,⟨⟨Z719,Z4644,Z719,Z719⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5481,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2531 113),(R Z6354 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3300 127),(R Z7410 u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z950,Z4857,Z950,Z950⟩,⟨(R u102 Z1905 102),Z5739,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2727 113),Z6588,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3637,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z964,Z4879,Z964,Z964⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5749,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u113 Z2739 113),Z6615,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3915,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u22 Z1091 22),(R Z5029 u76 76),(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨(R u44 Z2148 44),Z5990,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z2994,(R Z6902 u82 82),Z2994,Z2994⟩⟩,⟨⟨Z472,Z4206,Z472,Z472⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u94 94),Z5186,(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R u90 (R Z1339 u82 82) 90) u94 94)⟩,⟨Z2344,(R Z6171 u82 82),Z2344,Z2344⟩,⟨Z3199,(R (R Z7174 u82 82) u88 88),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z726 15),Z4668,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5493,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2536 113),(R Z6364 u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3324,(R Z7442 u94 94),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3703,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z981,(R Z4914 u76 76),Z981,Z981⟩,⟨(R u102 Z1975 102),Z5832,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u63 Z2814 63),Z6703,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z284,Z4042,Z284,Z284⟩,⟨Z1168,(R Z5046 u76 76),Z1168,Z1168⟩,⟨Z2180,(R Z6034 u82 82),Z2180,Z2180⟩,⟨(R u127 Z3045 127),Z6929,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4354,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1393,Z5244,Z1393,Z1393⟩,⟨(R Z2373 u38 38),(R Z6198 u82 82),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u63 Z3232 63),(R (R Z7207 u82 82) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4718,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5627,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2569 113),(R Z6400 u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3420,(R (R Z7520 u88 88) u94 94),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3765,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4953 u76 76),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u104 (R u102 Z2071 102) 104),Z5851,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R Z2882 u40 40),(R Z6752 u82 82),(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4100 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1192,Z5071,Z1192,Z1192⟩,⟨(R Z2240 u108 108),Z6080,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3099,(R Z6960 u94 94),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z634 15),Z4470,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1429,Z5290,Z1429,Z1429⟩,⟨Z2390,(R Z6232 u82 82),Z2390,Z2390⟩,⟨(R u127 Z3257 127),(R Z7255 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4749 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1791,Z5661,Z1791,Z1791⟩,⟨(R u113 Z2635 113),(R Z6512 u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3498,(R Z7562 u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z158,Z3848,Z158,Z158⟩,⟨(R Z1074 u86 86),(R Z4989 u76 76),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2131,Z5942,Z2131,Z2131⟩,⟨(R u113 Z2940 113),(R Z6797 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u104 Z397 104),Z4142,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u90 Z1262 90),Z5144,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u44 (R u36 Z2257 36) 44),Z6131,(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨(R u63 Z3127 63),(R Z7051 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z692,Z4540,Z692,Z692⟩,⟨Z1499,Z5312,Z1499,Z1499⟩,⟨(R u104 Z2495 104),Z6314,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u63 Z3273 63),(R Z7332 u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u22 Z877 22),Z4809,(R u22 Z877 22),(R u22 Z877 22)⟩,⟨(R u36 Z1834 36),Z5726,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2695,Z6560,Z2695,Z2695⟩,⟨Z3589,(R Z7728 u94 94),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3644,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z969,Z4890,Z969,Z969⟩,⟨(R u102 Z1955 102),Z5817,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2750,Z6628,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z232 65),Z3982,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u22 Z1095 22),(R Z5034 u76 76),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R u44 Z2152 44),Z5996,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3002,(R (R Z6906 u82 82) u94 94),Z3002,Z3002⟩⟩,⟨⟨(R Z485 u26 26),Z4236,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1356,Z5190,Z1356,Z1356⟩,⟨Z2349,(R (R Z6178 u82 82) u88 88),Z2349,Z2349⟩,⟨Z3203,(R Z7186 u82 82),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z734 15),Z4686,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1617,Z5505,Z1617,Z1617⟩,⟨(R u113 Z2540 113),(R Z6371 u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3355,Z7486,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3739,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z985,(R Z4918 u76 76),Z985,Z985⟩,⟨(R Z2002 u40 40),Z5837,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2837 127),(R Z6714 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4052 u76 76),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1179 u88 88),(R Z5051 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2184 u108 108),Z6040,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3056 127),Z6943,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4366,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1401,Z5255,Z1401,Z1401⟩,⟨Z2377,(R Z6204 u82 82),Z2377,Z2377⟩,⟨(R u63 Z3239 63),(R (R Z7213 u82 82) u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4724,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5634,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2575 113),Z6436,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3455,(R Z7527 u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3774,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1023,(R Z4962 u76 76),Z1023,Z1023⟩,⟨Z2083,Z5857,Z2083,Z2083⟩,⟨Z2886,Z6764,Z2886,Z2886⟩⟩,⟨⟨Z365,(R Z4110 u76 76),Z365,Z365⟩,⟨(R u22 Z1196 22),Z5116,(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨(R u44 Z2245 44),Z6092,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3110,(R Z6983 u94 94),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z648 79),Z4494,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1438,Z5297,Z1438,Z1438⟩,⟨Z2397,Z6255,Z2397,Z2397⟩,⟨(R u127 Z3261 127),(R Z7270 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z788 79),Z4764,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1813 u100 100),Z5686,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u36 Z2664 36),(R Z6526 u94 94),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3531,(R Z7566 u88 88),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z162,Z3868,Z162,Z162⟩,⟨(R u22 Z1079 22),(R Z4997 u76 76),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z2136,Z5959,Z2136,Z2136⟩,⟨(R u113 Z2952 113),(R Z6805 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z415 1),Z4168,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1268 90),Z5165,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u44 Z2261 44),Z6139,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u127 Z3153 127),(R Z7086 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z697,Z4548,Z697,Z697⟩,⟨(R u22 Z1508 22),Z5441,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u49 Z2524 49),Z6320,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3293 127),Z7395,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z925,Z4831,Z925,Z925⟩,⟨(R Z1892 u38 38),Z5731,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2699 u100 100),Z6571,(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3595,Z7768,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3666,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z973,Z4900,Z973,Z973⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5823,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨Z2781,Z6664,Z2781,Z2781⟩⟩,⟨⟨Z247,Z3998,Z247,Z247⟩,⟨(R u22 Z1101 22),(R Z5038 u76 76),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2156,Z6007,Z2156,Z2156⟩,⟨(R u90 Z3006 90),(R Z6911 u82 82),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u90 Z502 90),Z4244,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1366,Z5215,Z1366,Z1366⟩,⟨Z2355,(R Z6184 u82 82),Z2355,Z2355⟩,⟨Z3217,(R Z7192 u82 82),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z741 15),Z4696,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1630,Z5596,Z1630,Z1630⟩,⟨(R u49 Z2545 49),(R Z6389 u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3392,(R Z7502 u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3746,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z989,(R Z4924 u76 76),Z989,Z989⟩,⟨Z2029,Z5841,Z2029,Z2029⟩,⟨(R u127 Z2847 127),Z6721,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4072 u76 76),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u22 Z1184 22),(R Z5055 u76 76),(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨(R Z2188 u108 108),(R Z6047 u88 88),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 Z3063 127),(R Z6949 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u44 Z580 44),Z4440,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1411,Z5264,Z1411,Z1411⟩,⟨(R u102 Z2382 102),(R Z6219 u82 82),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3249 127),(R Z7235 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4734 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1712,Z5647,Z1712,Z1712⟩,⟨(R u49 Z2610 49),Z6458,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3464,(R Z7536 u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3826,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u22 Z1032 22),(R Z4979 u76 76),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z2104,Z5862,Z2104,Z2104⟩,⟨(R u104 Z2897 104),(R Z6768 u94 94),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R Z377 u40 40),(R Z4117 u76 76),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨Z1200,Z5127,Z1200,Z1200⟩,⟨(R u44 Z2249 44),Z6100,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3119,Z7007,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z659 79),Z4524,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1470,Z5303,Z1470,Z1470⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6287,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3265 63),(R Z7292 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z811,Z4778,Z811,Z811⟩,⟨(R u44 (R u36 Z1820 36) 44),Z5692,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨Z2678,Z6536,Z2678,Z2678⟩,⟨Z3543,(R Z7635 u94 94),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3877,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u22 Z1083 22),(R Z5004 u76 76),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R u44 Z2140 44),(R Z5964 u82 82),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u113 Z2958 113),(R Z6837 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4180,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1287,Z5173,Z1287,Z1287⟩,⟨Z2303,Z6155,Z2303,Z2303⟩,⟨(R u127 Z3164 127),(R Z7093 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z710,Z4634,Z710,Z710⟩,⟨(R u22 Z1515 22),Z5460,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2528 113),Z6342,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3297 127),(R Z7402 u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z941,Z4852,Z941,Z941⟩,⟨Z1897,Z5735,Z1897,Z1897⟩,⟨(R u49 Z2712 49),Z6580,(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3684,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z977,(R Z4908 u76 76),Z977,Z977⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5827,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u102 Z2793 102),Z6692,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R Z269 u38 38),Z4034,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1151,(R Z5042 u76 76),Z1151,Z1151⟩,⟨Z2170,Z6023,Z2170,Z2170⟩,⟨(R u90 Z3011 90),(R Z6916 u82 82),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R Z507 u76 76),Z4318,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1388,Z5221,Z1388,Z1388⟩,⟨Z2364,(R (R Z6192 u82 82) u94 94),Z2364,Z2364⟩,⟨(R Z3226 u94 94),(R (R Z7203 u82 82) u88 88),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z745 79),Z4711,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1654 u88 88) u94 94),Z5605,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u49 Z2549 49),(R Z6395 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3412,(R (R Z7512 u88 88) u94 94),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3760,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1006,(R Z4933 u76 76),Z1006,Z1006⟩,⟨(R u104 Z2064 104),Z5847,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2855,(R Z6737 u94 94),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z331 79),(R Z4080 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1188,Z5067,Z1188,Z1188⟩,⟨Z2230,Z6064,Z2230,Z2230⟩,⟨Z3084,(R Z6955 u88 88),Z3084,Z3084⟩⟩,⟨⟨Z618,Z4462,Z618,Z618⟩,⟨(R u90 Z1421 90),Z5286,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2386,(R Z6226 u82 82),Z2386,Z2386⟩,⟨(R u127 Z3253 127),(R (R Z7244 u82 82) u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z763 15),(R Z4744 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1762 u100 100),Z5652,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2624 113),(R Z6498 u94 94),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3489,(R Z7553 u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3831,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1069,(R Z4985 u76 76),Z1069,Z1069⟩,⟨Z2110,Z5869,Z2110,Z2110⟩,⟨(R u49 Z2920 49),Z6791,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u104 Z386 104),Z4124,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1247,Z5136,Z1247,Z1247⟩,⟨(R u44 (R u36 Z2253 36) 44),(R Z6115 u88 88),(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨(R Z3123 u108 108),Z7034,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z688,Z4532,Z688,Z688⟩,⟨(R Z1494 u94 94),Z5308,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6295 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3269 63),(R Z7308 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4782,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u44 (R u36 Z1827 36) 44),Z5702,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨Z2686,Z6548,Z2686,Z2686⟩,⟨Z3574,(R Z7695 u94 94),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z3881,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u22 Z1087 22),(R Z5008 u76 76),(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨Z2144,(R Z5975 u88 88),Z2144,Z2144⟩,⟨(R Z2989 u26 26),(R Z6884 u82 82),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u65 Z449 65),Z4188,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1330 90),Z5177,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2328,Z6163,Z2328,Z2328⟩,⟨Z3194,Z7133,Z3194,Z3194⟩⟩,⟨⟨(R Z720 u94 94),Z4646,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5484,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2532 113),(R (R Z6358 u88 88) u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3316,(R Z7412 u94 94),Z3316,Z3316⟩⟩,⟨⟨Z951,Z4858,Z951,Z951⟩,⟨(R u102 Z1906 102),Z5741,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2731 113),Z6592,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3639,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z965,Z4885,Z965,Z965⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5750,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u113 Z2743 113),Z6619,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z3974 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u22 Z1092 22),(R Z5030 u76 76),(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨(R u44 Z2149 44),Z5991,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u90 Z2995 90),(R (R Z6903 u82 82) u88 88),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R Z482 u26 26),Z4210,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u94 94),Z5187,(R (R u90 (R Z1340 u82 82) 90) u94 94),(R (R u90 (R Z1340 u82 82) 90) u94 94)⟩,⟨Z2345,(R Z6172 u82 82),Z2345,Z2345⟩,⟨Z3200,(R Z7176 u82 82),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z728 15),Z4678,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5495,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2537 113),(R Z6366 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3325,Z7451,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3733,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z982,(R Z4915 u76 76),Z982,Z982⟩,⟨Z1977,Z5833,Z1977,Z1977⟩,⟨(R u63 Z2815 63),Z6704,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u102 Z286 102),Z4044,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1171,(R Z5047 u76 76),Z1171,Z1171⟩,⟨Z2181,(R Z6035 u82 82),Z2181,Z2181⟩,⟨(R u127 Z3049 127),(R Z6932 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4356,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1394,Z5245,Z1394,Z1394⟩,⟨(R Z2374 u38 38),(R Z6199 u82 82),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u63 Z3234 63),(R (R Z7209 u82 82) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4719,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5628,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2570 113),(R Z6408 u94 94),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3434,(R (R Z7521 u88 88) u94 94),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3769,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1020 u82 82),(R Z4955 u76 76),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z5853,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R Z2883 u40 40),(R (R Z6753 u82 82) u94 94),(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4104 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u22 Z1193 22),Z5095,(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨Z2241,Z6087,Z2241,Z2241⟩,⟨Z3101,(R Z6971 u94 94),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z645 79),Z4472,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u90 Z1431 90),Z5292,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u102 Z2391 102),Z6234,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u127 Z3258 127),(R Z7256 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4750 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1808,Z5662,Z1808,Z1808⟩,⟨(R u113 Z2636 113),(R Z6519 u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3500,(R Z7563 u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3854,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1075,(R Z4990 u76 76),Z1075,Z1075⟩,⟨Z2133,Z5955,Z2133,Z2133⟩,⟨(R u113 Z2943 113),(R Z6802 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z400 u88 88),Z4146,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u90 Z1264 90),Z5145,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u44 Z2258 44),Z6134,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u63 Z3128 63),(R Z7083 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z694,Z4542,Z694,Z694⟩,⟨(R u22 Z1502 22),Z5432,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R Z2503 u108 108),Z6315,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3274 63),Z7340,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z888 u26 26),Z4810,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u44 (R u36 Z1838 36) 44),Z5727,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨(R Z2696 u100 100),Z6563,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3591,(R Z7730 u94 94),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3661,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z970,Z4894,Z970,Z970⟩,⟨(R u102 Z1957 102),Z5818,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2753,Z6659,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z237 65),Z3984,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u22 Z1096 22),(R Z5035 u76 76),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2153,Z5999,Z2153,Z2153⟩,⟨Z3003,(R Z6907 u82 82),Z3003,Z3003⟩⟩,⟨⟨(R u90 Z491 90),Z4238,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1362,Z5191,Z1362,Z1362⟩,⟨Z2351,(R (R Z6179 u82 82) u88 88),Z2351,Z2351⟩,⟨Z3208,(R (R Z7188 u82 82) u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z735 15),Z4688,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1627,Z5506,Z1627,Z1627⟩,⟨Z2541,(R Z6380 u88 88),Z2541,Z2541⟩,⟨Z3357,(R Z7498 u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3741,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z986,(R Z4919 u76 76),Z986,Z986⟩,⟨(R u104 Z2004 104),Z5838,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z2840 127),Z6716,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z300,(R Z4056 u76 76),Z300,Z300⟩,⟨(R Z1180 u88 88),(R Z5052 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2185 u108 108),Z6042,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u127 Z3057 127),Z6944,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4422,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1402,Z5261,Z1402,Z1402⟩,⟨Z2378,(R Z6210 u82 82),Z2378,Z2378⟩,⟨(R u63 Z3244 63),(R (R Z7214 u82 82) u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4728,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5635,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2593 u82 82),Z6440,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3456,(R Z7528 u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3813,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u22 Z1025 22),(R Z4963 u76 76),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2084,Z5858,Z2084,Z2084⟩,⟨(R u104 Z2888 104),(R Z6765 u88 88),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z374,(R Z4112 u76 76),Z374,Z374⟩,⟨(R u22 Z1197 22),Z5119,(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨(R u44 Z2246 44),Z6095,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3112,(R Z6989 u94 94),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z656 79),Z4498,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1445 u76 76),Z5299,(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨Z2401,Z6256,Z2401,Z2401⟩,⟨(R u127 Z3262 127),(R Z7281 u82 82),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z792 79),Z4769,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1814 u100 100),Z5688,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2665,(R Z6528 u94 94),Z2665,Z2665⟩,⟨Z3536,(R Z7567 u94 94),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z173,Z3873,Z173,Z173⟩,⟨(R u22 Z1080 22),(R Z4998 u76 76),(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨(R u44 Z2137 44),Z5960,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u113 Z2953 113),(R Z6818 u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z426 1),Z4174,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1273,Z5166,Z1273,Z1273⟩,⟨(R u44 (R u36 Z2262 36) 44),Z6140,(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,⟨(R u127 Z3154 127),(R Z7089 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z702,Z4550,Z702,Z702⟩,⟨(R u22 Z1509 22),Z5447,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u113 Z2525 113),Z6335,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3294 127),(R Z7399 u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z926,Z4834,Z926,Z926⟩,⟨(R Z1893 u38 38),Z5732,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2700,Z6572,Z2700,Z2700⟩,⟨Z3596,Z7783,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3668,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z974,Z4901,Z974,Z974⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5824,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u102 Z2782 102),Z6667,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u22 Z255 22),Z4002,(R u22 Z255 22),(R u22 Z255 22)⟩,⟨(R u22 Z1102 22),(R Z5039 u76 76),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2167,Z6008,Z2167,Z2167⟩,⟨(R u90 Z3007 90),(R Z6913 u82 82),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨Z503,Z4248,Z503,Z503⟩,⟨Z1369,Z5218,Z1369,Z1369⟩,⟨Z2358,(R Z6186 u82 82),Z2358,Z2358⟩,⟨Z3220,(R Z7198 u82 82),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z742 79),Z4700,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1631,Z5600,Z1631,Z1631⟩,⟨(R u49 Z2546 49),(R Z6390 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3395,(R Z7503 u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3756,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z990,(R Z4926 u76 76),Z990,Z990⟩,⟨(R u104 (R u102 Z2058 102) 104),Z5842,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u127 Z2849 127),Z6722,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4074 u76 76),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u22 Z1185 22),(R Z5056 u76 76),(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨(R u44 Z2191 44),(R Z6048 u88 88),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3068,(R Z6950 u88 88),Z3068,Z3068⟩⟩,⟨⟨(R u44 Z581 44),Z4454,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1412,Z5265,Z1412,Z1412⟩,⟨(R u102 Z2383 102),(R Z6220 u82 82),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3250 127),(R Z7236 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4736 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1737 u38 38),Z5648,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2621 113),Z6484,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3465,(R Z7537 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3827,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1063,(R Z4980 u76 76),Z1063,Z1063⟩,⟨Z2105,Z5863,Z2105,Z2105⟩,⟨(R u104 Z2902 104),Z6776,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R Z378 u40 40),(R Z4118 u76 76),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1201,Z5130,Z1201,Z1201⟩,⟨(R u44 (R u36 Z2250 36) 44),(R Z6102 u82 82),(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨(R Z3120 u108 108),Z7014,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z660 79),Z4526,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1471,Z5304,Z1471,Z1471⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6288,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3266 63),(R Z7293 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4779,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u36 Z1821 36),Z5694,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2680,Z6539,Z2680,Z2680⟩,⟨Z3553,(R Z7637 u94 94),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3878,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u22 Z1084 22),(R Z5005 u76 76),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2141,Z5968,Z2141,Z2141⟩,⟨Z2965,Z6846,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z441 65),Z4182,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 Z1317 90),Z5174,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2318,Z6156,Z2318,Z2318⟩,⟨(R u127 Z3165 127),(R Z7094 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z715,Z4636,Z715,Z715⟩,⟨Z1516,Z5461,Z1516,Z1516⟩,⟨(R u113 Z2529 113),Z6348,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3298 127),(R Z7408 u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z948,Z4855,Z948,Z948⟩,⟨(R u102 Z1899 102),Z5736,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2717 49),Z6586,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3686,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z978,(R Z4909 u76 76),Z978,Z978⟩,⟨(R u102 Z1967 102),Z5828,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u102 Z2796 102),Z6695,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨Z275,Z4036,Z275,Z275⟩,⟨Z1153,(R Z5043 u76 76),Z1153,Z1153⟩,⟨Z2171,Z6024,Z2171,Z2171⟩,⟨Z3012,Z6917,Z3012,Z3012⟩⟩,⟨⟨Z512,Z4322,Z512,Z512⟩,⟨Z1389,Z5236,Z1389,Z1389⟩,⟨Z2367,(R Z6194 u82 82),Z2367,Z2367⟩,⟨(R Z3227 u94 94),(R (R (R Z7204 u82 82) u88 88) u94 94),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z746 79),Z4712,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1655 u94 94),Z5606,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2550 49),(R Z6396 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3415,(R (R Z7513 u88 88) u94 94),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3761,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1016,(R Z4934 u76 76),Z1016,Z1016⟩,⟨(R u104 Z2065 104),Z5848,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2859,(R Z6748 u82 82),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z334 79),(R Z4092 u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1189,Z5068,Z1189,Z1189⟩,⟨(R Z2236 u108 108),Z6066,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u44 Z3085 44),(R Z6956 u88 88),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u15 Z620 15),Z4464,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u90 Z1422 90),Z5287,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2387,(R Z6227 u82 82),Z2387,Z2387⟩,⟨(R u127 Z3254 127),(R (R Z7245 u82 82) u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4745 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1765,Z5655,Z1765,Z1765⟩,⟨(R u113 Z2632 113),(R Z6499 u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3493,(R Z7555 u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3832,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1070 u86 86),(R Z4986 u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2112,Z5870,Z2112,Z2112⟩,⟨(R u49 Z2921 49),(R Z6794 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z390,Z4130,Z390,Z390⟩,⟨Z1248,Z5137,Z1248,Z1248⟩,⟨(R u44 Z2254 44),(R Z6116 u88 88),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3124,Z7036,Z3124,Z3124⟩⟩,⟨⟨Z689,Z4534,Z689,Z689⟩,⟨(R Z1495 u94 94),Z5309,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6310,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3270 63),(R (R Z7309 u88 88) u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4783,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u36 Z1828 36),Z5703,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2688,Z6555,Z2688,Z2688⟩,⟨Z3575,(R Z7703 u94 94),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z194,Z3882,Z194,Z194⟩,⟨(R u22 Z1088 22),(R Z5009 u76 76),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2145,Z5982,Z2145,Z2145⟩,⟨(R Z2990 u26 26),(R Z6887 u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u65 Z450 65),Z4194,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u94 94),Z5179,(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R u90 (R Z1335 u82 82) 90) u94 94)⟩,⟨Z2340,Z6164,Z2340,Z2340⟩,⟨Z3195,Z7141,Z3195,Z3195⟩⟩,⟨⟨(R Z721 u94 94),Z4652,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5490,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2533 113),(R (R Z6360 u88 88) u94 94),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3317,(R Z7423 u94 94),Z3317,Z3317⟩⟩,⟨⟨Z952,Z4876,Z952,Z952⟩,⟨Z1911,Z5743,Z1911,Z1911⟩,⟨(R u113 Z2732 113),Z6595,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3620⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26170 ok26170)
