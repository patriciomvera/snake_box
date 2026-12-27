import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1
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
private def s28239 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 734172510832263184) (lf 9003074065242245660740) (lf 57349)) (node (lf 3959808043) (lf 7527055294175667142684) (lf 3959808043) (lf 3959808043)) (node (lf 121509793849485) (lf 134155384815624) (lf 121509793849485) (lf 121509793849485)) (node (lf 16577880243) (lf 1062930883167944724) (lf 16577880243) (lf 16577880243))) (node (node (lf 7453250302387237781643) (lf 1080959579020197934) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339638579237) (lf 1116978477817331740) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804250415315) (lf 122608163455032) (lf 135804250415315) (lf 135804250415315)) (node (lf 16846119099) (lf 97860293378084) (lf 16846119099) (lf 16846119099))) (node (node (lf 1220629) (lf 1116999922857476160) (lf 1220629) (lf 1220629)) (node (lf 9224227824150620029082) (lf 963869282075836468) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 105181121517887267174711324) (lf 103358119837704) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 3375389) (lf 1062958370958917670) (lf 3375389) (lf 3375389))) (node (node (lf 103914386186381) (lf 6641611572038928285712) (lf 103914386186381) (lf 103914386186381)) (node (lf 97926090784102505085681668) (lf 927847081992372288) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 2040049) (lf 765688905285812236) (lf 2040049) (lf 2040049)) (node (lf 3342667) (lf 12616958008) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1335435) (lf 963859940119330832) (lf 9002983996548232970314) (lf 1335435)) (node (lf 4093943821) (lf 7379517370382741323804) (lf 4093943821) (lf 4093943821)) (node (lf 1504262753983479822) (lf 122605478903828) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 112434676557187077582258228) (lf 882786895388934164) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 112710479093893) (lf 981883685752750132) (lf 112710479093893) (lf 112710479093893)) (node (lf 64324987297813) (lf 900815588623450158) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973401673) (lf 945863686705791044) (lf 5973401673) (lf 5973401673)) (node (lf 14093889000144529899582) (lf 134148203675684) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 1237015) (lf 113260637093966) (lf 1237015) (lf 1237015)) (node (lf 68723839311925) (lf 8855301946572114755638) (lf 68723839311925) (lf 68723839311925)) (node (lf 942181) (lf 1098976173398310920) (lf 942181) (lf 942181)) (node (lf 3309863) (lf 11408965674) (lf 3309863) (lf 3309863))) (node (node (lf 8117414157133615890572) (lf 8043591143241168617488) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 118210990497927) (lf 918844283468480584) (lf 118210990497927) (lf 118210990497927)) (node (lf 9224444023324234301610) (lf 6936777489418304241676) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3318163) (lf 972892974139195448) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000375941) (lf 837759151358033948) (lf 9002984000946279481426) (lf 10000375941)) (node (lf 16040452267) (lf 864776895999770652) (lf 16040452267) (lf 16040452267)) (node (lf 8929206034056095482002) (lf 105014769303588) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130803) (lf 111060607123476) (lf 16712130803) (lf 16712130803))) (node (node (lf 13892722831) (lf 1080963977066709046) (lf 13892722831) (lf 13892722831)) (node (lf 65424633258023) (lf 7379517383576880857140) (lf 65424633258023) (lf 65424633258023)) (node (lf 12765696388745191374922) (lf 1062972121162809418) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 8658067569) (lf 972888576092618788) (lf 8658067569) (lf 8658067569))) (node (node (lf 118757994446996) (lf 136352529055828) (lf 118757994446996) (lf 118757994446996)) (node (lf 105565801316508) (lf 8855301948771138011194) (lf 105565801316508) (lf 105565801316508)) (node (lf 1990851) (lf 14093533192) (lf 1990851) (lf 1990851)) (node (lf 3178809) (lf 120957688315946) (lf 3178809) (lf 3178809))) (node (node (lf 1564827) (lf 7379562399781945344016) (lf 1564827) (lf 1564827)) (node (lf 118760746303684) (lf 9150548943038434689100) (lf 118760746303684) (lf 118760746303684)) (node (lf 7449960527) (lf 7453367388276404027404) (lf 7449960527) (lf 7449960527)) (node (lf 3482023) (lf 118759872987196) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9740205138888510980100) (lf 819750800632234030) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 63225610018867) (lf 8043699236229295472668) (lf 63225610018867) (lf 63225610018867)) (node (lf 64327403610133) (lf 860285396771553322) (lf 64327403610133) (lf 64327403610133)) (node (lf 16712130805) (lf 103358119854116) (lf 16712130805) (lf 16712130805))) (node (node (lf 87970662170764) (lf 1116999922454822970) (lf 87970662170764) (lf 87970662170764)) (node (lf 1531963) (lf 8855301945472603127860) (lf 1531963) (lf 1531963)) (node (lf 6241869853) (lf 76968229961736) (lf 6241869853) (lf 6241869853)) (node (lf 3219847) (lf 801734195516096550) (lf 3219847) (lf 3219847))) (node (node (lf 14698111123) (lf 131952335093872) (lf 14698111123) (lf 14698111123)) (node (lf 17248559293) (lf 1080966173472718906) (lf 17248559293) (lf 17248559293)) (node (lf 6912794663) (lf 7748299120674179547148) (lf 6912794663) (lf 6912794663)) (node (lf 3522881) (lf 8707709977384637136946) (lf 3522881) (lf 3522881))) (node (node (lf 12953329821) (lf 981863889644453904) (lf 12953329821) (lf 12953329821)) (node (lf 1679437) (lf 1117024657037197396) (lf 1679437) (lf 1679437)) (node (lf 1657395039200723052) (lf 134149814779916) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3391869) (lf 8117477227315245695044) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 155655) (lf 810737552788455440) (lf 120959567364166) (lf 155655)) (node (lf 129204361715851) (lf 783712105391308828) (lf 129204361715851) (lf 129204361715851)) (node (lf 130305886822541) (lf 860285394758287372) (lf 130305886822541) (lf 130305886822541)) (node (lf 9224480056519836713138) (lf 1062930883167961108) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1140957189) (lf 95665833492515) (lf 1140957189) (lf 1140957189)) (node (lf 64325524299827) (lf 8855247898978539700270) (lf 64325524299827) (lf 64325524299827)) (node (lf 135804116164807) (lf 129755190755384) (lf 135804116164807) (lf 135804116164807)) (node (lf 68726792364093) (lf 11945787428) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10182836931262867980292) (lf 109964249694280) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 35738222026805) (lf 98964368687156) (lf 35738222026805) (lf 35738222026805)) (node (lf 14832844956) (lf 129749620129800) (lf 14832844956) (lf 14832844956)) (node (lf 3490077) (lf 1062968266563715110) (lf 3490077) (lf 3490077))) (node (node (lf 103914654638221) (lf 7895990169053459496976) (lf 103914654638221) (lf 103914654638221)) (node (lf 112713432342661) (lf 1080969471202066496) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315742795) (lf 9395552268) (lf 7315742795) (lf 7315742795)) (node (lf 3490127) (lf 945863679390810168) (lf 3490127) (lf 3490127)))) (node (node (node (lf 7158066364012550996100) (lf 1080971122617221136) (lf 118761349382226) (lf 7158066364012550996100)) (node (lf 1351112876378849292) (lf 9150404801462079504412) (lf 1351112876378849292) (lf 1351112876378849292)) (node (lf 999912930287337614) (lf 105013293023252) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 136905641320629) (lf 1098959680723943444) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 918820095354028164) (lf 107214464319540) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 134702859460757) (lf 918829989817319470) (lf 134702859460757) (lf 134702859460757)) (node (lf 8120901717) (lf 990899682979577924) (lf 8120901717) (lf 8120901717)) (node (lf 2105567) (lf 990895278289027108) (lf 2105567) (lf 2105567))) (node (node (lf 1237139) (lf 1080977171206242382) (lf 1237139) (lf 1237139)) (node (lf 4094074909) (lf 9150485880549023481910) (lf 4094074909) (lf 4094074909)) (node (lf 1892581) (lf 12616957960) (lf 1892581) (lf 1892581)) (node (lf 3359023) (lf 103365502009386) (lf 3359023) (lf 3359023))) (node (node (lf 221207) (lf 7084369458605781860368) (lf 221207) (lf 221207)) (node (lf 8486430125394151096454) (lf 109959484964936) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584194637) (lf 8707664920497642422284) (lf 7584194637) (lf 7584194637)) (node (lf 3473761) (lf 1098999263142838328) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1105927) (lf 878307490923020316) (lf 8707854113463434182744) (lf 1105927)) (node (lf 1581231) (lf 9150449837458353291292) (lf 1581231) (lf 1581231)) (node (lf 48933972369429) (lf 12818251812) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577880279) (lf 129752305074196) (lf 16577880279) (lf 16577880279))) (node (node (lf 13892706439) (lf 878307492936286266) (lf 13892706439) (lf 13892706439)) (node (lf 135801968418967) (lf 7379535397975390371892) (lf 135801968418967) (lf 135801968418967)) (node (lf 121510733439179) (lf 15838576703) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056889) (lf 15838576676) (lf 1056889) (lf 1056889))) (node (node (lf 14496825492) (lf 1080981571400237142) (lf 14496825492) (lf 14496825492)) (node (lf 516143) (lf 900822188377571386) (lf 516143) (lf 516143)) (node (lf 7315693637) (lf 16375513096) (lf 7315693637) (lf 7315693637)) (node (lf 3359035) (lf 8707836073776157229098) (lf 3359035) (lf 3359035))) (node (node (lf 1826967) (lf 7896071233846752313360) (lf 1826967) (lf 1826967)) (node (lf 99740291179273090748661770) (lf 1117004866096398412) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175194343) (lf 8117450174931155845132) (lf 16175194343) (lf 16175194343)) (node (lf 3309941) (lf 9002956967253887303740) (lf 3309941) (lf 3309941)))) (node (node (node (lf 2885787659) (lf 864786796906020910) (lf 2885787659) (lf 2885787659)) (node (lf 92487031319405306755432466) (lf 927827290783072284) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 64327135043605) (lf 1062954526829281322) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303956283609) (lf 129749620146212) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 5570207763) (lf 900825483422752832) (lf 5570207763) (lf 5570207763)) (node (lf 94902964506261946789871642) (lf 900818887158333492) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 68725718605901) (lf 9395339272) (lf 68725718605901) (lf 68725718605901)) (node (lf 3178761) (lf 1062942977795899430) (lf 3178761) (lf 3178761))) (node (node (lf 8043618171440365453450) (lf 6420169578360718196752) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 581699) (lf 900825484228100160) (lf 581699) (lf 581699)) (node (lf 16040911047) (lf 76968364376076) (lf 16040911047) (lf 16040911047)) (node (lf 3260741) (lf 9002893911361545863218) (lf 3260741) (lf 3260741))) (node (node (lf 303139) (lf 8855401004873196158992) (lf 303139) (lf 303139)) (node (lf 59929625469003) (lf 9150666042126304673878) (lf 59929625469003) (lf 59929625469003)) (node (lf 1974511) (lf 8707836057283482812428) (lf 1974511) (lf 1974511)) (node (lf 3506557) (lf 120959433146436) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1138821) (lf 878307490117713936) (lf 8707854103567829532742) (lf 1138821)) (node (lf 1053944578863022218) (lf 7379508363183486566428) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1062962225558880396) (lf 1004410478438940684) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 68727329415253) (lf 8707628896098669903892) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1946263557) (lf 878301994975412276) (lf 1946263557) (lf 1946263557)) (node (lf 33538930286629) (lf 8043600166933097791534) (lf 33538930286629) (lf 33538930286629)) (node (lf 8191327264458147414166) (lf 882810542942093372) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 114852675792889672121417788) (lf 1098976173398310948) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10182981059645553156100) (lf 1117002671837872200) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 4094124085) (lf 981883683135504436) (lf 4094124085) (lf 4094124085)) (node (lf 1827031) (lf 93462246801416) (lf 1827031) (lf 1827031)) (node (lf 3490079) (lf 6936777505910978658346) (lf 3490079) (lf 3490079))) (node (node (lf 121506572181645) (lf 6715425569931664982032) (lf 121506572181645) (lf 121506572181645)) (node (lf 1026932878448541828) (lf 8855419045659984740416) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16846266603) (lf 6936741460621285212172) (lf 16846266603) (lf 16846266603)) (node (lf 3359063) (lf 1098986069003108408) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2483101701) (lf 89619862355984) (lf 120960775323736) (lf 2483101701)) (node (lf 1433647) (lf 837755298235498524) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 909832138022010900) (lf 1728595) (lf 1728595)) (node (lf 136355885498548) (lf 107762072190996) (lf 136355885498548) (lf 136355885498548))) (node (node (lf 1140973575) (lf 878307492667850806) (lf 1140973575) (lf 1140973575)) (node (lf 134152566751380) (lf 1080959575597416494) (lf 134152566751380) (lf 134152566751380)) (node (lf 16711885015) (lf 1099000917779185732) (lf 16711885015) (lf 16711885015)) (node (lf 2056415) (lf 945863679390810148) (lf 2056415) (lf 2056415))) (node (node (lf 12282159251) (lf 113262784905294) (lf 12282159251) (lf 12282159251)) (node (lf 106115557187765) (lf 1080963973643927606) (lf 106115557187765) (lf 106115557187765)) (node (lf 1876131) (lf 13153894408) (lf 1876131) (lf 1876131)) (node (lf 3522863) (lf 8707709972986590625834) (lf 3522863) (lf 3522863))) (node (node (lf 10551816850932691550222) (lf 8855256889685120040976) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 48933166964805) (lf 1080973870054113352) (lf 48933166964805) (lf 48933166964805)) (node (lf 131957302051044) (lf 9395699724) (lf 131957302051044) (lf 131957302051044)) (node (lf 3162467) (lf 7748515319844572790844) (lf 3162467) (lf 3162467)))) (node (node (node (lf 2617368583) (lf 107212853379100) (lf 2617368583) (lf 2617368583)) (node (lf 16174669969) (lf 900805693018800156) (lf 16174669969) (lf 16174669969)) (node (lf 64327135158341) (lf 122609103093796) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577650871) (lf 9002956945263654748180) (lf 16577650871) (lf 16577650871))) (node (node (lf 10035172900632860393480) (lf 927848738104918074) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 135252682399894) (lf 8855274923874838855732) (lf 135252682399894) (lf 135252682399894)) (node (lf 8191345281055680184474) (lf 16376389748) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056833) (lf 1062964968028782628) (lf 1056833) (lf 1056833))) (node (node (lf 3959644179) (lf 1080983768276009050) (lf 3959644179) (lf 3959644179)) (node (lf 1564847) (lf 927843786141843514) (lf 1564847) (lf 1564847)) (node (lf 6778560549) (lf 1062968266563715080) (lf 6778560549) (lf 6778560549)) (node (lf 3506491) (lf 846774590507515954) (lf 3506491) (lf 3506491))) (node (node (lf 2214830097) (lf 864770301614358544) (lf 2214830097) (lf 2214830097)) (node (lf 129207314784459) (lf 113258019848270) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040911055) (lf 8707754992490189996044) (lf 16040911055) (lf 16040911055)) (node (lf 3408249) (lf 8707854098070271393852) (lf 3408249) (lf 3408249)))) (node (node (node (lf 10403029131) (lf 918841538044854318) (lf 10403029131) (lf 10403029131)) (node (lf 133603213615283) (lf 1116978477548601372) (lf 133603213615283) (lf 133603213615283)) (node (lf 48934106587207) (lf 122607492333618) (lf 48934106587207) (lf 48934106587207)) (node (lf 2056315) (lf 846770192460890148) (lf 2056315) (lf 2056315))) (node (node (lf 10403094675) (lf 927848738507571264) (lf 10403094675) (lf 10403094675)) (node (lf 103916399648923) (lf 900818889842688052) (lf 103916399648923) (lf 103916399648923)) (node (lf 6241820701) (lf 801722100888010760) (lf 6241820701) (lf 6241820701)) (node (lf 3375377) (lf 129749620293670) (lf 3375377) (lf 3375377))) (node (node (lf 85837127537679366701088780) (lf 7084252365015470014480) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1630403) (lf 9150485886046581620800) (lf 1630403) (lf 1630403)) (node (lf 1974503) (lf 846753699786424332) (lf 1974503) (lf 1974503)) (node (lf 3211591) (lf 115460666966066) (lf 3211591) (lf 3211591))) (node (node (lf 1400995) (lf 981863891926204432) (lf 1400995) (lf 1400995)) (node (lf 51132458639373) (lf 1117024657305698416) (lf 51132458639373) (lf 51132458639373)) (node (lf 7852679251) (lf 765693303332306964) (lf 7852679251) (lf 7852679251)) (node (lf 3408255) (lf 8117513256112264724548) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1138823) (lf 927831143100301328) (lf 118760812511306) (lf 1138823)) (node (lf 7315218469) (lf 8043591149838238384156) (lf 7315218469) (lf 7315218469)) (node (lf 1695823) (lf 1004418175020449804) (lf 1695823) (lf 1695823)) (node (lf 66528306045013) (lf 97866467393556) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 112710479093899) (lf 918841538447507508) (lf 112710479093899) (lf 112710479093899)) (node (lf 64325255864341) (lf 7379562416274619760686) (lf 64325255864341) (lf 64325255864341)) (node (lf 1777753) (lf 1099000917242314812) (lf 1777753) (lf 1777753)) (node (lf 1007735) (lf 458788) (lf 1007735) (lf 1007735))) (node (node (lf 12147990677) (lf 1080976071694614604) (lf 12147990677) (lf 12147990677)) (node (lf 8389107771) (lf 837769591886659638) (lf 8389107771) (lf 8389107771)) (node (lf 1585337443753328672) (lf 1062942977795899400) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 3309861) (lf 8707664936990316838954) (lf 3309861) (lf 3309861))) (node (node (lf 8117288054694580748428) (lf 7527082309176361648144) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 98531217785703672605851654) (lf 1116998269026631744) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040943787) (lf 7969759128750899150860) (lf 16040943787) (lf 16040943787)) (node (lf 3359067) (lf 14496235576) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4630618117) (lf 878297595318222876) (lf 134155183489116) (lf 4630618117)) (node (lf 11142328850567594852390) (lf 837755300919853084) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1089990970954113218) (lf 990896931314827284) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2023543) (lf 8707745989688981749780) (lf 2023543) (lf 2023543))) (node (node (lf 5301985295) (lf 107214598209590) (lf 5301985295) (lf 5301985295)) (node (lf 31339772796967) (lf 1080959576402952238) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398278219) (lf 1004421477447696454) (lf 51133398278219) (lf 51133398278219)) (node (lf 1958111) (lf 1098986069003108388) (lf 1958111) (lf 1958111))) (node (node (lf 14429905047) (lf 119859854393428) (lf 14429905047) (lf 14429905047)) (node (lf 864795044787683484) (lf 9150666024534118629430) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 1892515) (lf 1062957271447273480) (lf 1892515) (lf 1892515)) (node (lf 3326259) (lf 108863060230186) (lf 3326259) (lf 3326259))) (node (node (lf 1564833) (lf 837748701165731856) (lf 1564833) (lf 1564833)) (node (lf 119310502125765) (lf 981896874993287244) (lf 119310502125765) (lf 119310502125765)) (node (lf 131957302001868) (lf 103363488743436) (lf 131957302001868) (lf 131957302001868)) (node (lf 3375473) (lf 9002893916859104002108) (lf 3375473) (lf 3375473)))) (node (node (node (lf 108861718642823) (lf 1116999920441557020) (lf 108861718642823) (lf 108861718642823)) (node (lf 16174817425) (lf 900805695703154716) (lf 16174817425) (lf 16174817425)) (node (lf 64327672078421) (lf 129755190755364) (lf 64327672078421) (lf 64327672078421)) (node (lf 13872528070710259515480) (lf 9003001981259928535060) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 1224996691971784712) (lf 981886984287633466) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 66524816023605) (lf 7600923348458071916596) (lf 66524816023605) (lf 66524816023605)) (node (lf 1810525) (lf 1098993770618060882) (lf 1810525) (lf 1810525)) (node (lf 141303889133760) (lf 1098997064119549988) (lf 141303889133760) (lf 141303889133760))) (node (node (lf 10537361555) (lf 119857707188314) (lf 10537361555) (lf 10537361555)) (node (lf 96718788228421268288241696) (lf 102262903570490) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16443613413) (lf 666609713080860684) (lf 16443613413) (lf 16443613413)) (node (lf 3408193) (lf 1098976173398360114) (lf 3408193) (lf 3408193))) (node (node (lf 270353) (lf 900799098633388048) (lf 270353) (lf 270353)) (node (lf 8043708269824413548682) (lf 117656066375764) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1974385) (lf 115458116829196) (lf 1974385) (lf 1974385)) (node (lf 3539321) (lf 7969885260326791331908) (lf 3539321) (lf 3539321)))) (node (node (node (lf 13624270987) (lf 107214061338670) (lf 13624270987) (lf 13624270987)) (node (lf 8929061900174174208146) (lf 963856090486456348) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 12617969311018801217558) (lf 12819251250) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 16846315739) (lf 945849385739436068) (lf 16846315739) (lf 16846315739))) (node (node (lf 14161207443) (lf 981890282822516800) (lf 14161207443) (lf 14161207443)) (node (lf 102816351084699) (lf 927840484922605620) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725718556749) (lf 1098959680723648520) (lf 68725718556749) (lf 68725718556749)) (node (lf 3178773) (lf 13153894438) (lf 3178773) (lf 3178773))) (node (node (lf 85837127663781805736230924) (lf 7895909104260166680592) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 46734412161093) (lf 7896125303430559924288) (lf 46734412161093) (lf 46734412161093)) (node (lf 1974501) (lf 972854491231846412) (lf 1974501) (lf 1974501)) (node (lf 3342663) (lf 8707836078174203740210) (lf 3342663) (lf 3342663))) (node (node (lf 10846928735012479320070) (lf 6641611578635998052380) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 121509793849541) (lf 1564680) (lf 121509793849541) (lf 121509793849541)) (node (lf 16846332147) (lf 891794094777729044) (lf 16846332147) (lf 16846332147)) (node (lf 3539327) (lf 8707836088069808390212) (lf 3539327) (lf 3539327)))))) (node (node (node (node (node (lf 155653) (lf 878287698908119056) (lf 8707773038774536716358) (lf 155653)) (node (lf 58827831894059) (lf 783712102706954268) (lf 58827831894059) (lf 58827831894059)) (node (lf 130305886871693) (lf 860268902083624972) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846315731) (lf 1098959680723779604) (lf 16846315731) (lf 16846315731))) (node (node (lf 1155085) (lf 1080971124630487086) (lf 1155085) (lf 1155085)) (node (lf 31339638579221) (lf 7084360467899201519662) (lf 31339638579221) (lf 31339638579221)) (node (lf 119311441748119) (lf 107764957872184) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727329366109) (lf 846774590507466788) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 46731190509587) (lf 105564056027200) (lf 46731190509587) (lf 46731190509587)) (node (lf 9224227824150619963546) (lf 981883680853753908) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 121510733389981) (lf 107756703219720) (lf 121510733389981) (lf 121510733389981)) (node (lf 3391773) (lf 14496235558) (lf 3391773) (lf 3391773))) (node (node (lf 121506572230797) (lf 6862972500923845558288) (lf 121506572230797) (lf 121506572230797)) (node (lf 97926681079912863791333380) (lf 9150512907644345892928) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1974473) (lf 76969572352012) (lf 1974473) (lf 1974473)) (node (lf 3391821) (lf 1062952873400696888) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1597579) (lf 981874338628845584) (lf 8707854105766852788298) (lf 1597579)) (node (lf 7315365925) (lf 7527091322972686172188) (lf 7315365925) (lf 7315365925)) (node (lf 1504262753983447054) (lf 860280997248581652) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 112434528969722038816768052) (lf 9932570644) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 702640716170477700) (lf 1080962877555081268) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 103915996995733) (lf 9150485876150976970798) (lf 103915996995733) (lf 103915996995733)) (node (lf 8120901719) (lf 1004418178778546244) (lf 8120901719) (lf 8120901719)) (node (lf 2105595) (lf 882808885621522468) (lf 2105595) (lf 2105595))) (node (node (lf 3691175955) (lf 113262784577614) (lf 3691175955) (lf 3691175955)) (node (lf 4362575901) (lf 7527172402059630149686) (lf 4362575901) (lf 4362575901)) (node (lf 942183) (lf 458760) (lf 942183) (lf 942183)) (node (lf 3375405) (lf 1062942977796014122) (lf 3375405) (lf 3375405))) (node (node (lf 270363) (lf 8855247882485865283600) (lf 270363) (lf 270363)) (node (lf 118211393151111) (lf 963880277192114248) (lf 118211393151111) (lf 118211393151111)) (node (lf 1941613) (lf 7231925394598193938444) (lf 1941613) (lf 1941613)) (node (lf 3375457) (lf 1062964968028782648) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13221601413) (lf 864776894657355804) (lf 8707854110164899299410) (lf 13221601413)) (node (lf 16040452239) (lf 7896071240443822080028) (lf 16040452239) (lf 16040452239)) (node (lf 51133264076883) (lf 122606955348004) (lf 51133264076883) (lf 51133264076883)) (node (lf 16712130791) (lf 115458653700116) (lf 16712130791) (lf 16712130791))) (node (node (lf 11745222795) (lf 100066497888310) (lf 11745222795) (lf 11745222795)) (node (lf 65424633159703) (lf 819754093865517108) (lf 65424633159703) (lf 65424633159703)) (node (lf 12765561280206010400794) (lf 14094426194) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 1056893) (lf 14093533220) (lf 1056893) (lf 1056893))) (node (node (lf 118757994446996) (lf 10939760724) (lf 118757994446996) (lf 118757994446996)) (node (lf 532543) (lf 9150449853951027707962) (lf 532543) (lf 532543)) (node (lf 1990819) (lf 14496235528) (lf 1990819) (lf 1990819)) (node (lf 3211577) (lf 129753781469226) (lf 3211577) (lf 3211577))) (node (node (lf 1826971) (lf 7527136352371890192400) (lf 1826971) (lf 1826971)) (node (lf 1663051) (lf 981896877275037772) (lf 1663051) (lf 1663051)) (node (lf 7449927759) (lf 107761535320076) (lf 7449927759) (lf 7449927759)) (node (lf 3506545) (lf 120958896275516) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1188989884648439812) (lf 878301994572759086) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 32439284424723) (lf 8855355975473992138780) (lf 32439284424723) (lf 32439284424723)) (node (lf 64327672045637) (lf 882810541734133802) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905775554777) (lf 107756703236132) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1204243) (lf 102265521143866) (lf 1204243) (lf 1204243)) (node (lf 33539064487979) (lf 9150449850652492824628) (lf 33539064487979) (lf 33539064487979)) (node (lf 51133398294605) (lf 765688905285599240) (lf 51133398294605) (lf 51133398294605)) (node (lf 3285391) (lf 93462246801446) (lf 3285391) (lf 3285391))) (node (node (lf 12550627467) (lf 131954482577520) (lf 12550627467) (lf 12550627467)) (node (lf 1153027620231151776) (lf 1116994970491748410) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1958119) (lf 7969660049559096819724) (lf 1958119) (lf 1958119)) (node (lf 3547567) (lf 9002857882564526833714) (lf 3547567) (lf 3547567))) (node (node (lf 1319057) (lf 1080943082922999824) (lf 1319057) (lf 1319057)) (node (lf 51132458688581) (lf 131949717749844) (lf 51132458688581) (lf 51132458688581)) (node (lf 202318730371182) (lf 7969939272735994298380) (lf 202318730371182) (lf 202318730371182)) (node (lf 3416479) (lf 8707773037675025088580) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 155659) (lf 819744752043212816) (lf 129755660517446) (lf 155659)) (node (lf 837765199679471754) (lf 6715425576528734748700) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 130306960629901) (lf 105012756152332) (lf 130306960629901) (lf 130306960629901)) (node (lf 2007157) (lf 1098959680723795988) (lf 2007157) (lf 2007157))) (node (node (lf 1946296333) (lf 95668451377198) (lf 1946296333) (lf 1946296333)) (node (lf 29140480991253) (lf 9150395804158429397038) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804116164759) (lf 129757338239032) (lf 135804116164759) (lf 135804116164759)) (node (lf 114852675792889672658419804) (lf 972875381952888868) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10182981059645553156114) (lf 963880284506996808) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 4362575931) (lf 8855401024664405458996) (lf 4362575931) (lf 4362575931)) (node (lf 121510666272924) (lf 134148203511816) (lf 121510666272924) (lf 121510666272924)) (node (lf 3522845) (lf 1098999263142838310) (lf 3522845) (lf 3522845))) (node (node (lf 121506840682637) (lf 8855220860888101011472) (lf 121506840682637) (lf 121506840682637)) (node (lf 1026932878649893058) (lf 1116998268757901376) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7315742763) (lf 972854491231862796) (lf 7315742763) (lf 7315742763)) (node (lf 3277139) (lf 972885277557686328) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1089541) (lf 1116982327450206224) (lf 120960372670546) (lf 1089541)) (node (lf 1351139265865924644) (lf 7084387479601361141788) (lf 1351139265865924644) (lf 1351139265865924644)) (node (lf 1071978770998050958) (lf 122605479067668) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 136905641205941) (lf 103364025614356) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 918820095555379332) (lf 837769597188259894) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 103366241173652) (lf 927837186387722286) (lf 103366241173652) (lf 103366241173652)) (node (lf 8120901705) (lf 1062957277017636932) (lf 8120901705) (lf 8120901705)) (node (lf 2105535) (lf 1062952873400696868) (lf 2105535) (lf 2105535))) (node (node (lf 1237127) (lf 1080977173353726030) (lf 1237127) (lf 1237127)) (node (lf 8389107765) (lf 900819989354315830) (lf 8389107765) (lf 8389107765)) (node (lf 1925349) (lf 990895278289027080) (lf 1925349) (lf 1925349)) (node (lf 3408175) (lf 7748479281151949111338) (lf 3408175) (lf 3408175))) (node (node (lf 221199) (lf 7379517363785671557136) (lf 221199) (lf 221199)) (node (lf 8486466154191170060422) (lf 8855401035659521736776) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8389501029) (lf 9002812825677532119052) (lf 8389501029) (lf 8389501029)) (node (lf 3490145) (lf 1099008059235991608) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1543577607) (lf 900827138327379996) (lf 9003002018643323879512) (lf 1543577607)) (node (lf 1433745) (lf 864776898684125212) (lf 1433745) (lf 1433745)) (node (lf 51132995625029) (lf 14965735460) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880247) (lf 134150351650836) (lf 16577880247) (lf 16577880247))) (node (node (lf 13892968591) (lf 900827140340645946) (lf 13892968591) (lf 13892968591)) (node (lf 104465887019158) (lf 7527109350565335220276) (lf 104465887019158) (lf 104465887019158)) (node (lf 121510733439131) (lf 15839256684) (lf 121510733439131) (lf 121510733439131)) (node (lf 8658034753) (lf 16375513124) (lf 8658034753) (lf 8658034753))) (node (node (lf 1269787) (lf 1117010366271782998) (lf 1269787) (lf 1269787)) (node (lf 1581247) (lf 918836584202731578) (lf 1581247) (lf 1581247)) (node (lf 7315693605) (lf 990907372917112840) (lf 7315693605) (lf 7315693605)) (node (lf 3391803) (lf 8707854088174666743850) (lf 3391803) (lf 3391803))) (node (node (lf 1564815) (lf 8043645186436697161744) (lf 1564815) (lf 1564815)) (node (lf 99740291233316286277107722) (lf 981897974504915022) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16175194319) (lf 8707745985290935238668) (lf 16175194319) (lf 16175194319)) (node (lf 3342709) (lf 8117540273311982485564) (lf 3342709) (lf 3342709)))) (node (node (node (lf 5033271307) (lf 878307492130979886) (lf 5033271307) (lf 5033271307)) (node (lf 102816619602099) (lf 963856087936303132) (lf 102816619602099) (lf 102816619602099)) (node (lf 102762974726248130400632852) (lf 1062972119015325738) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712114393) (lf 134148203528228) (lf 16712114393) (lf 16712114393))) (node (node (lf 5570256915) (lf 900827140743299136) (lf 5570256915) (lf 5570256915)) (node (lf 94905178124558541550665754) (lf 7896107282434980642868) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718605853) (lf 972854491231649800) (lf 68725718605853) (lf 68725718605853)) (node (lf 3211529) (lf 103358120001574) (lf 3211529) (lf 3211529))) (node (node (lf 1286173) (lf 6641530507245635469328) (lf 1286173) (lf 1286173)) (node (lf 614467) (lf 7896107289032050409536) (lf 614467) (lf 614467)) (node (lf 16577781959) (lf 765688905285795852) (lf 16577781959) (lf 16577781959)) (node (lf 3293509) (lf 108863597101106) (lf 3293509) (lf 3293509))) (node (node (lf 319523) (lf 9150548910053085855760) (lf 319523) (lf 319523)) (node (lf 51132458688525) (lf 1080981566635507798) (lf 51132458688525) (lf 51132458688525)) (node (lf 1974509) (lf 9002983962463372509196) (lf 1974509) (lf 1974509)) (node (lf 3539325) (lf 129755526299716) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1204357) (lf 900809545336029200) (lf 9003002008747719229510) (lf 1204357)) (node (lf 8633913991695749628042) (lf 7527082315773431414812) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1062970472097464460) (lf 1004413776973873164) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 68727597867109) (lf 801722101290909716) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 5167620109) (lf 837768497676632116) (lf 5167620109) (lf 5167620109)) (node (lf 64325524332597) (lf 837765193840148526) (lf 64325524332597) (lf 64325524332597)) (node (lf 9076798002144061571222) (lf 12819333180) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 114852675792886373586534460) (lf 103358120001572) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10537312403) (lf 109964250021960) (lf 10537312403) (lf 10537312403)) (node (lf 33539064504349) (lf 9150666023434607001652) (lf 33539064504349) (lf 33539064504349)) (node (lf 1827023) (lf 846770192460890120) (lf 1827023) (lf 1827023)) (node (lf 3178789) (lf 7231925411090868355114) (lf 3178789) (lf 3178789))) (node (node (lf 121508719730837) (lf 6862999522521609830416) (lf 121508719730837) (lf 121508719730837)) (node (lf 1630279) (lf 981890280205271104) (lf 1630279) (lf 1630279)) (node (lf 15906726091) (lf 7231889365801174908940) (lf 15906726091) (lf 15906726091)) (node (lf 3408215) (lf 13288128568) (lf 3408215) (lf 3408215)))) (node (node (node (lf 4630585349) (lf 79173159247888) (lf 129756868477016) (lf 4630585349)) (node (lf 25841409253391) (lf 7896044218846057807900) (lf 25841409253391) (lf 25841409253391)) (node (lf 50033618231379) (lf 12819005460) (lf 50033618231379) (lf 50033618231379)) (node (lf 1117027414004498612) (lf 7748515297854340235284) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 3154255887) (lf 900827140072210486) (lf 3154255887) (lf 3154255887)) (node (lf 1098981675319574676) (lf 1116988373153251374) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 16711885001) (lf 13289119814) (lf 16711885001) (lf 16711885001)) (node (lf 2056383) (lf 972885277557686308) (lf 2056383) (lf 2056383))) (node (node (lf 14429642899) (lf 117658683621460) (lf 14429642899) (lf 14429642899)) (node (lf 106115557187741) (lf 1116992771199762486) (lf 106115557187741) (lf 106115557187741)) (node (lf 1925351) (lf 945863679390810120) (lf 1925351) (lf 1925351)) (node (lf 3162419) (lf 107763548586026) (lf 3162419) (lf 3162419))) (node (node (lf 1319067) (lf 9150404794865009737744) (lf 1319067) (lf 1319067)) (node (lf 40136939708425) (lf 1117002667073142856) (lf 40136939708425) (lf 40136939708425)) (node (lf 1080994218402152652) (lf 1062926485121597452) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3309923) (lf 7969876248729490063420) (lf 3309923) (lf 3309923)))) (node (node (node (lf 4765048839) (lf 981874339434151964) (lf 4765048839) (lf 4765048839)) (node (lf 1581201) (lf 8043681221830785957916) (lf 1581201) (lf 1581201)) (node (lf 46734814781461) (lf 1564708) (lf 46734814781461) (lf 46734814781461)) (node (lf 9150697582724241866934) (lf 8117540251321749930004) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10035172900632860393480) (lf 102265520816186) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 35737953558581) (lf 837768495059386420) (lf 35737953558581) (lf 35737953558581)) (node (lf 9224371956933029675162) (lf 990907379560972370) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249018097) (lf 1098993765584617508) (lf 17249018097) (lf 17249018097))) (node (node (lf 6107127827) (lf 1080983770423492698) (lf 6107127827) (lf 6107127827)) (node (lf 1581121) (lf 981886979388637242) (lf 1581121) (lf 1581121)) (node (lf 1941733) (lf 1062970465587003400) (lf 1941733) (lf 1941733)) (node (lf 3522875) (lf 11945836594) (lf 3522875) (lf 3522875))) (node (node (lf 4362346525) (lf 7527172381168909221904) (lf 4362346525) (lf 4362346525)) (node (lf 120410282221707) (lf 981897976786665550) (lf 120410282221707) (lf 120410282221707)) (node (lf 16040911023) (lf 111060070252556) (lf 16040911023) (lf 16040911023)) (node (lf 3424633) (lf 9003002003250161090620) (lf 3424633) (lf 3424633)))) (node (node (node (lf 11476770955) (lf 927837191689322542) (lf 11476770955) (lf 11476770955)) (node (lf 6863008549520194945170) (lf 85770229153820) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 65426915254343) (lf 1004406082942500914) (lf 65426915254343) (lf 65426915254343)) (node (lf 8389615707) (lf 882798990016725028) (lf 8389615707) (lf 8389615707))) (node (node (lf 12013707411) (lf 105564055699520) (lf 12013707411) (lf 12013707411)) (node (lf 138001394393267) (lf 918833285667848244) (lf 138001394393267) (lf 138001394393267)) (node (lf 8389369933) (lf 81367618715656) (lf 8389369933) (lf 8389369933)) (node (lf 3457297) (lf 12616957990) (lf 3457297) (lf 3457297))) (node (node (lf 85837127663781805736280084) (lf 7379400270195359711248) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1663171) (lf 900825486912454720) (lf 1663171) (lf 1663171)) (node (lf 2040039) (lf 882782497342259212) (lf 2040039) (lf 2040039)) (node (lf 3227975) (lf 118759201898546) (lf 3227975) (lf 3227975))) (node (node (lf 1466531) (lf 9150666003643397701648) (lf 1466531) (lf 1466531)) (node (lf 59928551661581) (lf 105012755791880) (lf 59928551661581) (lf 59928551661581)) (node (lf 7852679219) (lf 801722100888141844) (lf 7852679219) (lf 7852679219)) (node (lf 3441023) (lf 8707809066472044118084) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1204359) (lf 927848735286345744) (lf 120959835799626) (lf 1204359)) (node (lf 4093992973) (lf 8855247889082935050268) (lf 4093992973) (lf 4093992973)) (node (lf 61028197556295) (lf 1062954524816015372) (lf 61028197556295) (lf 61028197556295)) (node (lf 66528305913909) (lf 7969795161945964691476) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 86321394720901) (lf 98966985932852) (lf 86321394720901) (lf 86321394720901)) (node (lf 33538661720085) (lf 7527136368864564609070) (lf 33538661720085) (lf 33538661720085)) (node (lf 5973401685) (lf 1004411581708681284) (lf 5973401685) (lf 5973401685)) (node (lf 1007727) (lf 118753161838628) (lf 1007727) (lf 1007727))) (node (node (lf 12147925125) (lf 1117004870861127756) (lf 12147925125) (lf 12147925125)) (node (lf 68723570860061) (lf 7379562420672666271798) (lf 68723570860061) (lf 68723570860061)) (node (lf 193522637176864) (lf 882803388063301640) (lf 193522637176864) (lf 193522637176864)) (node (lf 3326245) (lf 9002812842170206535722) (lf 3326245) (lf 3326245))) (node (node (lf 8117414157133615939732) (lf 7600869285471334072336) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 98531217821732469624815622) (lf 918844280784126024) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16846250187) (lf 8117333081340843999244) (lf 16846250187) (lf 16846250187)) (node (lf 3391835) (lf 14764703800) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2483200005) (lf 810737553593761820) (lf 134156257230956) (lf 2483200005)) (node (lf 11142328850567594852366) (lf 7379562406379015110684) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 981902380672499858) (lf 1062954525352886292) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121147479) (lf 9002893894868871446548) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731956875) (lf 963870386754863158) (lf 9731956875) (lf 9731956875)) (node (lf 31339772796951) (lf 1116988373421981742) (lf 31339772796951) (lf 31339772796951)) (node (lf 67626206978123) (lf 1099000917913403462) (lf 67626206978123) (lf 67626206978123)) (node (lf 1958079) (lf 13288128548) (lf 1958079) (lf 1958079))) (node (node (lf 14563860629) (lf 131952334995540) (lf 14563860629) (lf 14563860629)) (node (lf 105565801365684) (lf 1080963974449463350) (lf 105565801365684) (lf 105565801365684)) (node (lf 1990891) (lf 1098986069003108360) (lf 1990891) (lf 1990891)) (node (lf 3359031) (lf 8707755008982864412714) (lf 3359031) (lf 3359031))) (node (node (lf 1826977) (lf 8855274904083629555728) (lf 1826977) (lf 1826977)) (node (lf 13490512069) (lf 1080976068271833164) (lf 13490512069) (lf 13490512069)) (node (lf 1957999) (lf 7969840193544191967244) (lf 1957999) (lf 1957999)) (node (lf 3408241) (lf 108864268189756) (lf 3408241) (lf 3408241)))) (node (node (node (lf 40133315338245) (lf 89620667662364) (lf 40133315338245) (lf 40133315338245)) (node (lf 131954281660560) (lf 7600977378459460927516) (lf 131954281660560) (lf 131954281660560)) (node (lf 51133264076821) (lf 129757338239012) (lf 51133264076821) (lf 51133264076821)) (node (lf 13872528070710259515448) (lf 9003074038853966594068) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1224996691971768328) (lf 1080966176089964602) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1405158271937331252) (lf 864790090139303988) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 6241869909) (lf 990910678095855704) (lf 6241869909) (lf 6241869909)) (node (lf 3162371) (lf 1062970465587003428) (lf 3162371) (lf 3162371))) (node (node (lf 10537361547) (lf 119859854671962) (lf 10537361547) (lf 10537361547)) (node (lf 11806492703664705601568) (lf 963872583160873018) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15906676933) (lf 6272559594774731063308) (lf 15906676933) (lf 15906676933)) (node (lf 3440961) (lf 103366038880306) (lf 3440961) (lf 3440961))) (node (node (lf 532513) (lf 918813494458548240) (lf 532513) (lf 532513)) (node (lf 8634004080183119200394) (lf 1080983764853276756) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1657395039200723052) (lf 118756651761676) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3187075) (lf 8707755023276515573828) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11476885643) (lf 963877534318641198) (lf 11476885643) (lf 11476885643)) (node (lf 8929061901273685835922) (lf 981870488995971100) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12618104419557713788950) (lf 990896933328093234) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16846315707) (lf 972870983906312228) (lf 16846315707) (lf 16846315707))) (node (node (lf 12013756563) (lf 981891934036115520) (lf 12013756563) (lf 12013756563)) (node (lf 138001260109995) (lf 8043708256622689763380) (lf 138001260109995) (lf 138001260109995)) (node (lf 51132995575837) (lf 93461307228168) (lf 51132995575837) (lf 51132995575837)) (node (lf 3195157) (lf 945863679390810150) (lf 3195157) (lf 3195157))) (node (node (lf 86322065875085) (lf 8855139796094808195088) (lf 86322065875085) (lf 86322065875085)) (node (lf 55531042086981) (lf 8855355995265201438784) (lf 55531042086981) (lf 55531042086981)) (node (lf 2040037) (lf 990868890009763852) (lf 2040037) (lf 2040037)) (node (lf 3162443) (lf 9003001997752602951730) (lf 3162443) (lf 3162443))) (node (node (lf 10847144907794593103878) (lf 6715398554930970476572) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 130305886871749) (lf 1826824) (lf 130305886871749) (lf 130305886871749)) (node (lf 16443662547) (lf 9932406804) (lf 16443662547) (lf 16443662547)) (node (lf 107215269134371) (lf 9002983993249698086980) (lf 107215269134371) (lf 107215269134371)))))) (node (node (node (node (node (lf 286725) (lf 783715955024183312) (lf 115462009143366) (lf 286725)) (node (lf 102816082649227) (lf 8855220867485170778140) (lf 102816082649227) (lf 102816082649227)) (node (lf 130306960629957) (lf 122604942032908) (lf 130306960629957) (lf 130306960629957)) (node (lf 16846315699) (lf 882786895388786708) (lf 16846315699) (lf 16846315699))) (node (node (lf 1140957195) (lf 1116988376039227438) (lf 1140957195) (lf 1140957195)) (node (lf 64325255864371) (lf 7379508373079091216430) (lf 64325255864371) (lf 64325255864371)) (node (lf 135804250415303) (lf 1564728) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727329366077) (lf 882803388063301668) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 46731190509573) (lf 107215269625920) (lf 46731190509573) (lf 46731190509573)) (node (lf 9224227823600260169882) (lf 1080962874132299828) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14832845004) (lf 294920) (lf 14832845004) (lf 14832845004)) (node (lf 3440925) (lf 15838576678) (lf 3440925) (lf 3440925))) (node (node (lf 121508719730843) (lf 7379481334988652527632) (lf 121508719730843) (lf 121508719730843)) (node (lf 97926681115941660810297348) (lf 963875879145603136) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 2040009) (lf 846753699786440716) (lf 2040009) (lf 2040009)) (node (lf 3359055) (lf 1098981670956531768) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1335443) (lf 981891930814890000) (lf 9003002010946742485066) (lf 1335443)) (node (lf 7315169293) (lf 819740899725983772) (lf 7315169293) (lf 7315169293)) (node (lf 113813078204559) (lf 860285395295158292) (lf 113813078204559) (lf 113813078204559)) (node (lf 112434676543674628493180980) (lf 945837291111645204) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 918813498284261508) (lf 1080971125033140276) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 134702859460787) (lf 900815591307804718) (lf 134702859460787) (lf 134702859460787)) (node (lf 66526426882121) (lf 972885284470063172) (lf 66526426882121) (lf 66526426882121)) (node (lf 2105591) (lf 12616957988) (lf 2105591) (lf 2105591))) (node (node (lf 5838659603) (lf 981897979403911246) (lf 5838659603) (lf 5838659603)) (node (lf 8389140541) (lf 900819986669961270) (lf 8389140541) (lf 8389140541)) (node (lf 942187) (lf 120952453529608) (lf 942187) (lf 942187)) (node (lf 3391789) (lf 1098971775351849002) (lf 3391789) (lf 3391789))) (node (node (lf 270359) (lf 9150395787665754980368) (lf 270359) (lf 270359)) (node (lf 8486466157489772093634) (lf 981894675970031688) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 68727060930637) (lf 97865930522636) (lf 68727060930637) (lf 68727060930637)) (node (lf 3408225) (lf 1098993765584617528) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13221666949) (lf 864780749122306076) (lf 9003002015344788996178) (lf 13221666949)) (node (lf 131403384971407) (lf 8043645193033766928412) (lf 131403384971407) (lf 131403384971407)) (node (lf 48933972369477) (lf 105015306240036) (lf 48933972369477) (lf 48933972369477)) (node (lf 16712130775) (lf 118757188632596) (lf 16712130775) (lf 16712130775))) (node (node (lf 13892706443) (lf 107214598537270) (lf 13892706443) (lf 13892706443)) (node (lf 93696104730989123407855638) (lf 8855256909476329340980) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12765696388745191374874) (lf 14967046232) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 8658067521) (lf 14496235556) (lf 8658067521) (lf 8658067521))) (node (node (lf 14496743572) (lf 13087244372) (lf 14496743572) (lf 14496743572)) (node (lf 516155) (lf 864793391358541882) (lf 516155) (lf 516155)) (node (lf 8929278100447367282850) (lf 14764703752) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3277113) (lf 134151828045866) (lf 3277113) (lf 3277113))) (node (node (lf 1237135) (lf 7600923328666862616592) (lf 1237135) (lf 1237135)) (node (lf 50033081294923) (lf 9150666036628746534988) (lf 50033081294923) (lf 50033081294923)) (node (lf 7449731119) (lf 7748515293456293724172) (lf 7449731119) (lf 7449731119)) (node (lf 3539313) (lf 129754989428796) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1188989885118226436) (lf 837765199141748782) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 92487031319406406334308386) (lf 9150503880653881835548) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 51132995510293) (lf 12819185706) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130777) (lf 311332) (lf 16712130777) (lf 16712130777))) (node (node (lf 1543675923) (lf 107214866972730) (lf 1543675923) (lf 1543675923)) (node (lf 67624059232307) (lf 864790092823658548) (lf 67624059232307) (lf 67624059232307)) (node (lf 68725718605909) (lf 846753699786227720) (lf 68725718605909) (lf 68725718605909)) (node (lf 3293443) (lf 846770192460890150) (lf 3293443) (lf 3293443))) (node (node (lf 14698111115) (lf 136350381604984) (lf 14698111115) (lf 14698111115)) (node (lf 1597507) (lf 7527172407557188288576) (lf 1597507) (lf 1597507)) (node (lf 2023655) (lf 8707529812508821061644) (lf 2023655) (lf 2023655)) (node (lf 3178821) (lf 107764085456946) (lf 3178821) (lf 3178821))) (node (node (lf 1581217) (lf 1116971880478834704) (lf 1581217) (lf 1581217)) (node (lf 59928551710789) (lf 136347764326484) (lf 59928551710789) (lf 59928551710789)) (node (lf 202318730371180) (lf 9002956940865608237068) (lf 202318730371180) (lf 202318730371180)) (node (lf 3441021) (lf 115461874925636) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 77978150488493595035746308) (lf 837759150552727568) (lf 134153707094086) (lf 77978150488493595035746308)) (node (lf 1053944579064422562) (lf 6862999529118679597084) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1062970472097464516) (lf 860290892316508172) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 68727597867123) (lf 6936741465019331723284) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 42333143965709) (lf 95665833664558) (lf 42333143965709) (lf 42333143965709)) (node (lf 64324987412517) (lf 810743598760230958) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804116066455) (lf 134153237332024) (lf 135804116066455) (lf 135804116066455)) (node (lf 114852675792889672658419772) (lf 990889780730806308) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10182981059645083369476) (lf 981894683016511560) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 35738222026781) (lf 963869284625989684) (lf 35738222026781) (lf 35738222026781)) (node (lf 14832730268) (lf 107756703236104) (lf 14832730268) (lf 14832730268)) (node (lf 3359007) (lf 1099008059235991590) (lf 3359007) (lf 3359007))) (node (node (lf 121508719763613) (lf 9150368766067990708240) (lf 121508719763613) (lf 121508719763613)) (node (lf 918844288368394372) (lf 105561438453824) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7181262891) (lf 1062926485121449996) (lf 7181262891) (lf 7181262891)) (node (lf 3293523) (lf 990899676335603768) (lf 3293523) (lf 3293523)))) (node (node (node (lf 872488965) (lf 1116999919636250640) (lf 129756465823826) (lf 872488965)) (node (lf 1351139265865924620) (lf 7379535384781250838556) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 1071978770998018190) (lf 860290892853379092) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 136355885498596) (lf 8117414150532183326740) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 1171471) (lf 878304194132918326) (lf 1171471) (lf 1171471)) (node (lf 134153036538034) (lf 963865983540953134) (lf 134153036538034) (lf 134153036538034)) (node (lf 136903762043081) (lf 1062972120760156228) (lf 136903762043081) (lf 136903762043081)) (node (lf 2056439) (lf 1098981670956531748) (lf 2056439) (lf 2056439))) (node (node (lf 1499287) (lf 1117005970372755534) (lf 1499287) (lf 1499287)) (node (lf 68723570810909) (lf 918834385179476022) (lf 68723570810909) (lf 68723570810909)) (node (lf 1990885) (lf 1062952873400696840) (lf 1990885) (lf 1990885)) (node (lf 3457327) (lf 7969840210036866383914) (lf 3457327) (lf 3457327))) (node (node (lf 188431) (lf 819734302656217104) (lf 188431) (lf 188431)) (node (lf 8486466157489704943750) (lf 9150548940839411433544) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8389501005) (lf 846753699786588172) (lf 8389501005) (lf 8389501005)) (node (lf 3514795) (lf 7453367414664683094076) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2617319431) (lf 927831143905607708) (lf 9003074076237361938520) (lf 2617319431)) (node (lf 1974447) (lf 7527172387765978988572) (lf 1974447) (lf 1974447)) (node (lf 64327672045651) (lf 122608163455012) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577781975) (lf 7969939277134040809492) (lf 16577781975) (lf 16577781975))) (node (node (lf 7600842263877932630150) (lf 918841538850160698) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 135252682399922) (lf 837768492375031860) (lf 135252682399922) (lf 135252682399922)) (node (lf 121510733373595) (lf 15839518828) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056881) (lf 972892974139195428) (lf 1056881) (lf 1056881))) (node (node (lf 3959660571) (lf 1117010368419266646) (lf 3959660571) (lf 3959660571)) (node (lf 1564859) (lf 918836586887086138) (lf 1564859) (lf 1564859)) (node (lf 7852564549) (lf 1062964968028782600) (lf 7852564549) (lf 7852564549)) (node (lf 3440955) (lf 9003001993354556440618) (lf 3440955) (lf 3440955))) (node (node (lf 1826959) (lf 8855301925681393827856) (lf 1826959) (lf 1826959)) (node (lf 120410416455883) (lf 1080977167783460942) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040943823) (lf 9002893890470824935436) (lf 16040943823) (lf 16040943823)) (node (lf 3252619) (lf 8707836083671761879100) (lf 3252619) (lf 3252619)))) (node (node (node (lf 5033517067) (lf 900827139535339566) (lf 5033517067) (lf 5033517067)) (node (lf 133602945179827) (lf 981870486714220572) (lf 133602945179827) (lf 133602945179827)) (node (lf 102762974726246480931749908) (lf 1098983323848310826) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17249018073) (lf 801734195516096548) (lf 17249018073) (lf 17249018073))) (node (node (lf 5570453523) (lf 918841539252813888) (lf 5570453523) (lf 5570453523)) (node (lf 94905178124558541550600218) (lf 8043681235024925491252) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6241820749) (lf 1062926485121237000) (lf 6241820749) (lf 6241820749)) (node (lf 3293449) (lf 458790) (lf 3293449) (lf 3293449))) (node (node (lf 51129237069837) (lf 6715317483540607893520) (lf 51129237069837) (lf 51129237069837)) (node (lf 680003) (lf 8043681241621995257920) (lf 680003) (lf 680003)) (node (lf 16712081639) (lf 801717702841630732) (lf 16712081639) (lf 16712081639)) (node (lf 3342661) (lf 8707755013380910923826) (lf 3342661) (lf 3342661))) (node (node (lf 352291) (lf 963849493416689680) (lf 352291) (lf 352291)) (node (lf 59928551710733) (lf 1080983765658763354) (lf 59928551710733) (lf 59928551710733)) (node (lf 2105585) (lf 8707854071681992327180) (lf 2105585) (lf 2105585)) (node (lf 3359103) (lf 134153572876356) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1335429) (lf 900827137522073616) (lf 9003074066341757288518) (lf 1335429)) (node (lf 4093992997) (lf 7600869292068403839004) (lf 4093992997) (lf 4093992997)) (node (lf 8707854107422429315212) (lf 14966423564) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68727597867093) (lf 7231925398996240449556) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 86321394720907) (lf 864790095440904244) (lf 86321394720907) (lf 86321394720907)) (node (lf 31339638464533) (lf 9150422825756193669166) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061472918) (lf 14966816828) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1056891) (lf 107756703383588) (lf 1056891) (lf 1056891))) (node (node (lf 12147925139) (lf 112163272949836) (lf 12147925139) (lf 12147925139)) (node (lf 68723570860085) (lf 1080962874937835572) (lf 68723570860085) (lf 68723570860085)) (node (lf 193522637176920) (lf 882798990016725000) (lf 193522637176920) (lf 193522637176920)) (node (lf 3195173) (lf 97867943788586) (lf 3195173) (lf 3195173))) (node (node (lf 121508719730829) (lf 7084360451406527102992) (lf 121508719730829) (lf 121508719730829)) (node (lf 47834058006599) (lf 9150666030031676768320) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906726059) (lf 7305676342096147333132) (lf 15906726059) (lf 15906726059)) (node (lf 3424599) (lf 13556596792) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1409392645) (lf 107212048400400) (lf 134154915053656) (lf 1409392645)) (node (lf 61026049810471) (lf 8855274910680699322396) (lf 61026049810471) (lf 61026049810471)) (node (lf 47834460741651) (lf 945860935041040404) (lf 47834460741651) (lf 47834460741651)) (node (lf 134706416615604) (lf 7969876226739257507860) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 5301739535) (lf 918841538581725238) (lf 5301739535) (lf 5301739535)) (node (lf 134153036538004) (lf 95665833803822) (lf 134153036538004) (lf 134153036538004)) (node (lf 136354006221000) (lf 14966898758) (lf 136354006221000) (lf 136354006221000)) (node (lf 2023663) (lf 990899676335603748) (lf 2023663) (lf 2023663))) (node (node (lf 12282159239) (lf 117660831105108) (lf 12282159239) (lf 12282159239)) (node (lf 103916399665309) (lf 100063880314934) (lf 103916399665309) (lf 103916399665309)) (node (lf 1990887) (lf 972885277557686280) (lf 1990887) (lf 1990887)) (node (lf 3195187) (lf 7969876238833885413418) (lf 3195187) (lf 3195187))) (node (node (lf 1319063) (lf 819734305340571664) (lf 1319063) (lf 1319063)) (node (lf 48933166964745) (lf 927853679062138956) (lf 48933166964745) (lf 48933166964745)) (node (lf 131957302051020) (lf 1098955282677432332) (lf 131957302051020) (lf 131957302051020)) (node (lf 3342691) (lf 8117450201319434911804) (lf 3342691) (lf 3342691)))) (node (node (node (lf 13355835527) (lf 1080953531236483100) (lf 13355835527) (lf 13355835527)) (node (lf 1974465) (lf 8855337961075482624028) (lf 1974465) (lf 1974465)) (node (lf 64327135158293) (lf 1826852) (lf 64327135158293) (lf 64327135158293)) (node (lf 2039929) (lf 8707836061681529323540) (lf 2039929) (lf 2039929))) (node (node (lf 1224988445433233416) (lf 107214866645050) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 66524279136309) (lf 7379562419573154644020) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956933029609626) (lf 1062964973599031378) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17249018049) (lf 990910671452045348) (lf 17249018049) (lf 17249018049))) (node (node (lf 3959644171) (lf 1117012565295038554) (lf 3959644171) (lf 3959644171)) (node (lf 11806208975238779568160) (lf 1080966172667183162) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 2007269) (lf 1098999263142838280) (lf 2007269) (lf 2007269)) (node (lf 3350935) (lf 990889780730855474) (lf 3350935) (lf 3350935))) (node (node (lf 270365) (lf 8855337954478412857360) (lf 270365) (lf 270365)) (node (lf 129206509461643) (lf 981902372551442516) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040714415) (lf 8117477196528920117260) (lf 16040714415) (lf 16040714415)) (node (lf 3449251) (lf 9003074060844199149628) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13624254603) (lf 927848737299611694) (lf 13624254603) (lf 13624254603)) (node (lf 8929061901273753084066) (lf 8855401011470265925660) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 48934106488855) (lf 882810542271004722) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389615675) (lf 891806189405683748) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161191059) (lf 107215269298240) (lf 14161191059) (lf 14161191059)) (node (lf 103916399583387) (lf 8855355988668131672116) (lf 103916399583387) (lf 103916399583387)) (node (lf 6241755165) (lf 9932275720) (lf 6241755165) (lf 6241755165)) (node (lf 3490065) (lf 990895278289027110) (lf 3490065) (lf 3490065))) (node (node (lf 85837127663781805736280076) (lf 7526974222785304559632) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1728707) (lf 7600977398250670227520) (lf 1728707) (lf 1728707)) (node (lf 1892553) (lf 891789696731217932) (lf 1892553) (lf 1892553)) (node (lf 3260743) (lf 129754318340146) (lf 3260743) (lf 3260743))) (node (node (lf 10773348927598900822020) (lf 1080943083728535568) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 59929625468941) (lf 105015977410568) (lf 59929625468941) (lf 59929625468941)) (node (lf 7718199347) (lf 81367618846740) (lf 7718199347) (lf 7718199347)) (node (lf 3473791) (lf 9002956971651933814852) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1335431) (lf 89619862028304) (lf 129755928952906) (lf 1335431)) (node (lf 7315365931) (lf 810733703155580956) (lf 7315365931) (lf 7315365931)) (node (lf 61028197556239) (lf 1062972117002059788) (lf 61028197556239) (lf 61028197556239)) (node (lf 68727329169461) (lf 8707664924895688933396) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 112709673787525) (lf 107214463991860) (lf 112709673787525) (lf 112709673787525)) (node (lf 64325524299813) (lf 864786791604420654) (lf 64325524299813) (lf 64325524299813)) (node (lf 48934106603593) (lf 13154902084) (lf 48934106603593) (lf 48934106603593)) (node (lf 1007679) (lf 120952453529636) (lf 1007679) (lf 1007679))) (node (node (lf 99516339626117) (lf 112161125793868) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362575925) (lf 7527136373262611120182) (lf 4362575925) (lf 4362575925)) (node (lf 193522637144096) (lf 11945787400) (lf 193522637144096) (lf 193522637144096)) (node (lf 3162407) (lf 846770192461004842) (lf 3162407) (lf 3162407))) (node (node (lf 8117414157133615939724) (lf 810727103401459728) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 118211393167559) (lf 8855355999663247949896) (lf 118211393167559) (lf 118211393167559)) (node (lf 16846250155) (lf 9002776796880513089548) (lf 16846250155) (lf 16846250155)) (node (lf 3490139) (lf 15838576696) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4630683653) (lf 819744752848519196) (lf 8117540285406610391122) (lf 4630683653)) (node (lf 11142328850567594819598) (lf 7527136358968959959068) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1089988771729391762) (lf 1098983322371915796) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8121147447) (lf 108861583835156) (lf 8121147447) (lf 8121147447))) (node (node (lf 9731956871) (lf 963877534855512118) (lf 9731956871) (lf 9731956871)) (node (lf 31339772698647) (lf 6863008549512073887796) (lf 31339772698647) (lf 31339772698647)) (node (lf 51133398212635) (lf 13557555274) (lf 51133398212635) (lf 51133398212635)) (node (lf 9445859000902036996286) (lf 1062958370958917668) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14563942549) (lf 131954482479188) (lf 14563942549) (lf 14563942549)) (node (lf 105565801365660) (lf 7379562422871689527354) (lf 105565801365660) (lf 105565801365660)) (node (lf 1925315) (lf 13288128520) (lf 1925315) (lf 1925315)) (node (lf 3424567) (lf 115460130095146) (lf 3424567) (lf 3424567))) (node (node (lf 1269911) (lf 9150422809263519252496) (lf 1269911) (lf 1269911)) (node (lf 14564270279) (lf 1117004865827668044) (lf 14564270279) (lf 14564270279)) (node (lf 7584211023) (lf 8707709956493916209164) (lf 7584211023) (lf 7584211023)) (node (lf 3441009) (lf 8117477222917199183932) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1188959098322862084) (lf 107212853706780) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1466419) (lf 918820091528314908) (lf 1466419) (lf 1466419)) (node (lf 64327403610181) (lf 134155384815652) (lf 64327403610181) (lf 64327403610181)) (node (lf 113643749955258445950812216) (lf 93461307244580) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 9731956877) (lf 1080971125435793466) (lf 9731956877) (lf 9731956877)) (node (lf 1405189058262908980) (lf 7896071253637961613364) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 6241869901) (lf 1098999268176199772) (lf 6241869901) (lf 6241869901)) (node (lf 3187075) (lf 1098999263142838308) (lf 3187075) (lf 3187075))) (node (node (lf 12550643867) (lf 1117024659922944112) (lf 12550643867) (lf 12550643867)) (node (lf 11806492703664705568800) (lf 9150566947541339553850) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16443547845) (lf 7231790286609372577804) (lf 16443547845) (lf 16443547845)) (node (lf 3473729) (lf 7969840214434912895026) (lf 3473729) (lf 3473729))) (node (node (lf 1319069) (lf 918813497142902800) (lf 1319069) (lf 1319069)) (node (lf 8634058123378647646346) (lf 1117012562409111636) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1657395039200723052) (lf 120955675049996) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3219847) (lf 111063828348996) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13624369291) (lf 981880387217866798) (lf 13624369291) (lf 13624369291)) (node (lf 1482805) (lf 9150666010240467468316) (lf 1482805) (lf 1482805)) (node (lf 12618104419557713690646) (lf 1062954527366152242) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 16846250203) (lf 990885382684229668) (lf 16846250203) (lf 16846250203))) (node (node (lf 14161240211) (lf 1080969474624847936) (lf 14161240211) (lf 14161240211)) (node (lf 7010609527555859234970) (lf 8855364995867386429492) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 68725718556701) (lf 97859890610184) (lf 68725718556701) (lf 68725718556701)) (node (lf 3277077) (lf 1062957271447273510) (lf 3277077) (lf 3277077))) (node (node (lf 103914386186389) (lf 9150287701274697891856) (lf 103914386186389) (lf 103914386186389)) (node (lf 46734412128261) (lf 9150503900445091135552) (lf 46734412128261) (lf 46734412128261)) (node (lf 1876169) (lf 1062926485121433612) (lf 1876169) (lf 1876169)) (node (lf 3195211) (lf 9003074055346641010738) (lf 3195211) (lf 3195211))) (node (node (lf 10847144912192639614982) (lf 6862972507520915324956) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 112713566560397) (lf 115461539381256) (lf 112713566560397) (lf 112713566560397)) (node (lf 16443662515) (lf 945837291111481364) (lf 16443662515) (lf 16443662515)) (node (lf 13086916643) (lf 8707854102468317904964) (lf 13086916643) (lf 13086916643)))))) (node (node (node (node (node (lf 548869) (lf 878297594512916496) (lf 118760544075846) (lf 548869)) (node (lf 129205167055019) (lf 9150368772665060474908) (lf 129205167055019) (lf 129205167055019)) (node (lf 121509793800333) (lf 1004396184787566604) (lf 121509793800333) (lf 121509793800333)) (node (lf 16309182643) (lf 945837291111497748) (lf 16309182643) (lf 16309182643))) (node (node (lf 1946263563) (lf 1116999921649516590) (lf 1946263563) (lf 1946263563)) (node (lf 33538661834789) (lf 810743596075876398) (lf 33538661834789) (lf 33538661834789)) (node (lf 119311441649815) (lf 120959097602104) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727329235005) (lf 891810587452260388) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 46732801187861) (lf 927851487487967304) (lf 46732801187861) (lf 46732801187861)) (node (lf 1548349) (lf 1116991671688134708) (lf 1548349) (lf 1548349)) (node (lf 121510666272924) (lf 118753161674760) (lf 121510666272924) (lf 121510666272924)) (node (lf 3473693) (lf 16375513126) (lf 3473693) (lf 3473693))) (node (node (lf 88521223348365) (lf 783705505637187600) (lf 88521223348365) (lf 88521223348365)) (node (lf 97926681115943859833552900) (lf 981890277923520576) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1117024664420122824) (lf 882782497342275596) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3457359) (lf 13153894456) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1597587) (lf 1080953530431176720) (lf 9003074068540780544074) (lf 1597587)) (node (lf 7315365901) (lf 8855256896282189807644) (lf 7315365901) (lf 7315365901)) (node (lf 1071978770998051014) (lf 1004400583371014164) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 112434676557187076642734132) (lf 1062930883168108564) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 918820095555379338) (lf 98966986260532) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 134702322573461) (lf 918829987132964910) (lf 134702322573461) (lf 134702322573461)) (node (lf 5973385289) (lf 1004421477313478724) (lf 5973385289) (lf 5973385289)) (node (lf 2105583) (lf 972880879511109668) (lf 2105583) (lf 2105583))) (node (node (lf 5838921751) (lf 981897981551394894) (lf 5838921751) (lf 5838921751)) (node (lf 68723839311901) (lf 8855337975369133785142) (lf 68723839311901) (lf 68723839311901)) (node (lf 106994141370981130044981282) (lf 134148203675656) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3457325) (lf 7231970447087142141994) (lf 3457325) (lf 3457325))) (node (node (lf 270351) (lf 810727106085814288) (lf 270351) (lf 270351)) (node (lf 7896134315035445444742) (lf 1117002666804412488) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8389533805) (lf 7969795157547918180364) (lf 8389533805) (lf 8389533805)) (node (lf 3440993) (lf 1098997064119550008) (lf 3440993) (lf 3440993)))) (node (node (node (lf 107762072780933) (lf 864776894858919964) (lf 9003074072938827055186) (lf 107762072780933)) (node (lf 1071961176664260750) (lf 8855301932278463594524) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327403610195) (lf 122607492284452) (lf 64327403610195) (lf 64327403610195)) (node (lf 16712130743) (lf 120956211920916) (lf 16712130743) (lf 16712130743))) (node (node (lf 11745222791) (lf 864793393975787578) (lf 11745222791) (lf 11745222791)) (node (lf 93696104730988573316399126) (lf 7084387492795500675124) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12765696388745191309338) (lf 14967079004) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 8658034801) (lf 14764703780) (lf 8658034801) (lf 8658034801))) (node (node (lf 14496825494) (lf 981902379597906006) (lf 14496825494) (lf 14496825494)) (node (lf 516151) (lf 8855337977568157040698) (lf 516151) (lf 516151)) (node (lf 7852630117) (lf 15838576648) (lf 7852630117) (lf 7852630117)) (node (lf 3309881) (lf 8117540263416377835562) (lf 3309881) (lf 3309881))) (node (node (lf 1564823) (lf 864770298930003984) (lf 1564823) (lf 1564823)) (node (lf 58829979639883) (lf 1080976069077368908) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194347) (lf 7969876222341210996748) (lf 16175194347) (lf 16175194347)) (node (lf 3277173) (lf 134153036005436) (lf 3277173) (lf 3277173)))) (node (node (node (lf 1138699) (lf 878304193596047406) (lf 1138699) (lf 1138699)) (node (lf 92487031301390908245950482) (lf 918820094212669468) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327672045589) (lf 945860936517435434) (lf 64327672045589) (lf 64327672045589)) (node (lf 17249018101) (lf 118753161691172) (lf 17249018101) (lf 17249018101))) (node (node (lf 3422724115) (lf 900825483422728227) (lf 3422724115) (lf 3422724115)) (node (lf 67624059232299) (lf 7600959377255090946100) (lf 67624059232299) (lf 67624059232299)) (node (lf 51133398294557) (lf 882782497342062600) (lf 51133398294557) (lf 51133398294557)) (node (lf 3326211) (lf 882798990016725030) (lf 3326211) (lf 3326211))) (node (node (lf 14698373275) (lf 136352529088632) (lf 14698373275) (lf 14698373275)) (node (lf 565315) (lf 7600959383852160712768) (lf 565315) (lf 565315)) (node (lf 1892551) (lf 9002677717688710758412) (lf 1892551) (lf 1892551)) (node (lf 3195205) (lf 8707746006181656166450) (lf 3195205) (lf 3195205))) (node (node (lf 1335331) (lf 79173159387152) (lf 1335331) (lf 1335331)) (node (lf 42336231399437) (lf 981902374833176662) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194349) (lf 8117540246923703418892) (lf 16175194349) (lf 16175194349)) (node (lf 3473789) (lf 118760409858116) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1106053) (lf 864780748316999696) (lf 8707809067571555745862) (lf 1106053)) (node (lf 1053937981793255562) (lf 7084360458003596869660) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 990904631520952460) (lf 882810539720867852) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 66528306159701) (lf 93468420816916) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 5167521805) (lf 107214061666350) (lf 5167521805) (lf 5167521805)) (node (lf 64324987412501) (lf 819750795330633774) (lf 64324987412501) (lf 64324987412501)) (node (lf 9076798002144061571270) (lf 134155384815672) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 114852675792889672658288700) (lf 1062947375842476068) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 83418980840616371454885892) (lf 1080973874818842696) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 68723839311931) (lf 8855419039062914973748) (lf 68723839311931) (lf 68723839311931)) (node (lf 1827035) (lf 311304) (lf 1827035) (lf 1827035)) (node (lf 3408159) (lf 801734195918815274) (lf 3408159) (lf 3408159))) (node (node (lf 103914386137229) (lf 783705508321542160) (lf 103914386137229) (lf 103914386137229)) (node (lf 1026930679425286276) (lf 9150548936441364922432) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040960235) (lf 765688906225369100) (lf 16040960235) (lf 16040960235)) (node (lf 3424597) (lf 1062957271447273528) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1409359877) (lf 79173158985744) (lf 134154512400466) (lf 1409359877)) (node (lf 1351139265865875468) (lf 7527109337371195686940) (lf 1351139265865875468) (lf 1351139265865875468)) (node (lf 8781650092016033906830) (lf 882810540257738772) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1117027414004498612) (lf 9002857866071852417044) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1140973579) (lf 864791194952532022) (lf 1140973579) (lf 1140973579)) (node (lf 1098981675319574676) (lf 981880382318870574) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 14564384969) (lf 1098986074036666436) (lf 14564384969) (lf 14564384969)) (node (lf 2056431) (lf 13153894436) (lf 2056431) (lf 2056431))) (node (node (lf 1761431) (lf 113260637421646) (lf 1761431) (lf 1761431)) (node (lf 8389107741) (lf 981884780365381686) (lf 8389107741) (lf 8389107741)) (node (lf 1876163) (lf 891820483057057800) (lf 1876163) (lf 1876163)) (node (lf 3506479) (lf 8117414162626811232298) (lf 3506479) (lf 3506479))) (node (node (lf 516111) (lf 7896026197850478526480) (lf 516111) (lf 516111)) (node (lf 1646665) (lf 9150666034429723279432) (lf 1646665) (lf 1646665)) (node (lf 1080994218402152652) (lf 882782497342423052) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3539297) (lf 107764756545596) (lf 3539297) (lf 3539297)))) (node (node (node (lf 4764803079) (lf 89620667334684) (lf 9003074078436385194076) (lf 4764803079)) (node (lf 16174817455) (lf 7600959364060951412764) (lf 16174817455) (lf 16174817455)) (node (lf 51132995624981) (lf 107764957872164) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577781943) (lf 8117513229723985657876) (lf 16577781943) (lf 16577781943))) (node (node (lf 1187857) (lf 927843788759089210) (lf 1187857) (lf 1187857)) (node (lf 1107989974220161174) (lf 8043618184630142189620) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9224371956933029675210) (lf 16376127604) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8657969217) (lf 990907372917112868) (lf 8657969217) (lf 8657969217))) (node (node (lf 6107144219) (lf 117660831416406) (lf 6107144219) (lf 6107144219)) (node (lf 1564855) (lf 927843783457488954) (lf 1564855) (lf 1564855)) (node (lf 7852564517) (lf 1098993765584617480) (lf 7852564517) (lf 7852564517)) (node (lf 3473723) (lf 9003074050948594499626) (lf 3473723) (lf 3473723))) (node (node (lf 8191210140627507527822) (lf 9150449830861283524624) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 129206509478091) (lf 1117005965339295822) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040943791) (lf 108861046964236) (lf 16040943791) (lf 16040943791)) (node (lf 3375481) (lf 9002983988851651575868) (lf 3375481) (lf 3375481)))) (node (node (node (lf 9597722763) (lf 918829992434565166) (lf 9597722763) (lf 9597722763)) (node (lf 102816485367955) (lf 1080949679992766492) (lf 102816485367955) (lf 102816485367955)) (node (lf 102762974726248130400518164) (lf 105015306289202) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1153058410315284696) (lf 93462246801444) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10134659219) (lf 927847087293972544) (lf 10134659219) (lf 10134659219)) (node (lf 103916399648939) (lf 8855337974269622157364) (lf 103916399648939) (lf 103916399648939)) (node (lf 8389369941) (lf 81366276538376) (lf 8389369941) (lf 8389369941)) (node (lf 3326217) (lf 120952453529638) (lf 3326217) (lf 3326217))) (node (node (lf 85835946946058649289785356) (lf 6862891436130552741904) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1614019) (lf 8855337980866691924032) (lf 1614019) (lf 1614019)) (node (lf 16175128777) (lf 76969572335628) (lf 16175128777) (lf 16175128777)) (node (lf 3162439) (lf 9002902918560800620594) (lf 3162439) (lf 3162439))) (node (node (lf 417827) (lf 8855419019271705673744) (lf 417827) (lf 417827)) (node (lf 59929625468997) (lf 1117012562677792858) (lf 59929625468997) (lf 59929625468997)) (node (lf 1990771) (lf 9003074034455920082956) (lf 1990771) (lf 1990771)) (node (lf 3383707) (lf 7969939303522319876164) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1597573) (lf 918823943845543952) (lf 115462277578826) (lf 1597573)) (node (lf 2885984269) (lf 810733700471226396) (lf 2885984269) (lf 2885984269)) (node (lf 1062970472097415308) (lf 945860934504169484) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 68727597867061) (lf 7305712375291212873748) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 112709673787531) (lf 900827139937992756) (lf 112709673787531) (lf 112709673787531)) (node (lf 64325255864357) (lf 837765196524503086) (lf 64325255864357) (lf 64325255864357)) (node (lf 9076798001593970114710) (lf 945860937725395004) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1056879) (lf 111055640920100) (lf 1056879) (lf 1056879))) (node (node (lf 10537312389) (lf 981896882039767116) (lf 10537312389) (lf 10537312389)) (node (lf 4094124061) (lf 1116991671956865076) (lf 4094124061) (lf 4094124061)) (node (lf 193520221224992) (lf 11408850952) (lf 193520221224992) (lf 193520221224992)) (node (lf 3260709) (lf 7748434245155675324458) (lf 3260709) (lf 3260709))) (node (node (lf 6936696433977169445004) (lf 7379508356586416799760) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 56630687948871) (lf 1080969472007602240) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040943819) (lf 93467883945996) (lf 16040943819) (lf 16040943819)) (node (lf 3539287) (lf 14093533240) (lf 3539287) (lf 3539287)))) (node (node (node (lf 2483134469) (lf 783715955829489692) (lf 129757136912476) (lf 2483134469)) (node (lf 11142112669538808283150) (lf 9150422815860589019164) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 102158438002440724053245970) (lf 972882532805312532) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 136355885383860) (lf 8117450179329202356244) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 3154239499) (lf 100066497560630) (lf 3154239499) (lf 3154239499)) (node (lf 1499191) (lf 9150666020136072118318) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 1004418178912763974) (lf 1794139) (lf 1794139)) (node (lf 2023647) (lf 1062957271447273508) (lf 2023647) (lf 2023647))) (node (node (lf 14429642887) (lf 119857706909780) (lf 14429642887) (lf 14429642887)) (node (lf 106115557138589) (lf 9150548930943806783542) (lf 106115557138589) (lf 106115557138589)) (node (lf 1892547) (lf 990899676335603720) (lf 1892547) (lf 1892547)) (node (lf 3309875) (lf 8707746001783609655338) (lf 3309875) (lf 3309875))) (node (node (lf 1319055) (lf 7084387473004291375120) (lf 1319055) (lf 1319055)) (node (lf 48933166948361) (lf 963882476215369804) (lf 48933166948361) (lf 48933166948361)) (node (lf 130307833233612) (lf 7231970430594467725324) (lf 130307833233612) (lf 130307833233612)) (node (lf 3285391) (lf 8707746011679214305340) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13355901063) (lf 1080971123422527516) (lf 13355901063) (lf 13355901063)) (node (lf 1974417) (lf 9150485866255372320796) (lf 1974417) (lf 1974417)) (node (lf 51133264076869) (lf 122609640030244) (lf 51133264076869) (lf 51133264076869)) (node (lf 66528305946681) (lf 9002983966861419020308) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1224996691971784716) (lf 963877535123947578) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 66524816023607) (lf 7527136372163099492404) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956382669815962) (lf 1062972121699680338) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17248952513) (lf 1062968266563715108) (lf 17248952513) (lf 17248952513))) (node (node (lf 6107389979) (lf 1117012567442522202) (lf 6107389979) (lf 6107389979)) (node (lf 11806492703664705601592) (lf 1116994970223018042) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1876165) (lf 1099008059235991560) (lf 1876165) (lf 1876165)) (node (lf 3375425) (lf 1062947375842525234) (lf 3375425) (lf 3375425))) (node (node (lf 4362346513) (lf 9150485859658302554128) (lf 4362346513) (lf 4362346513)) (node (lf 8634058124478226456770) (lf 1117010363385823316) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 8855513644349823500462) (lf 8707773006888699510796) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3506553) (lf 108864805060676) (lf 3506553) (lf 3506553)))) (node (node (node (lf 11476787339) (lf 95668451049518) (lf 11476787339) (lf 11476787339)) (node (lf 8929043885775664726162) (lf 9150548916650155622428) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12618104419557713788998) (lf 1004410480989077554) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8255135803) (lf 11408850980) (lf 8255135803) (lf 8255135803))) (node (node (lf 12013723795) (lf 963877535526600768) (lf 12013723795) (lf 12013723795)) (node (lf 138001394393259) (lf 918833288352202804) (lf 138001394393259) (lf 138001394393259)) (node (lf 8389369885) (lf 1062930883167813640) (lf 8389369885) (lf 8389369885)) (node (lf 3522833) (lf 1062952873400696870) (lf 3522833) (lf 3522833))) (node (node (lf 85837127663780156267462668) (lf 702640712344371216) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1613893) (lf 918839882737614912) (lf 1613893) (lf 1613893)) (node (lf 16712081637) (lf 9395535884) (lf 16712081637) (lf 16712081637)) (node (lf 3293511) (lf 134152364916786) (lf 3293511) (lf 3293511))) (node (node (lf 56628540137479) (lf 1116971880747565072) (lf 56628540137479) (lf 56628540137479)) (node (lf 12249124504285601153036) (lf 107764957872136) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16577896691) (lf 882786895388770324) (lf 16577896691) (lf 16577896691)) (node (lf 3506559) (lf 8117540277710028996676) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1204363) (lf 107212048072720) (lf 134153975529546) (lf 1204363)) (node (lf 7315218445) (lf 7084369465202851627036) (lf 7315218445) (lf 7315218445)) (node (lf 1504245711217672206) (lf 1098983321835044876) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 112434676557187077582389300) (lf 9002812830075578630164) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 112710479126669) (lf 963877534721294388) (lf 112710479126669) (lf 112710479126669)) (node (lf 64325524299797) (lf 9150449847353957941294) (lf 64325524299797) (lf 64325524299797)) (node (lf 66526426882133) (lf 14966882372) (lf 66526426882133) (lf 66526426882133)) (node (lf 974959) (lf 129749620293668) (lf 974959) (lf 974959))) (node (node (lf 810733704834072708) (lf 112163273277516) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 35738221977629) (lf 864791189650931766) (lf 35738221977629) (lf 35738221977629)) (node (lf 843877) (lf 1062947375842476040) (lf 843877) (lf 843877)) (node (lf 3211559) (lf 882798990016839722) (lf 3211559) (lf 3211559))) (node (node (lf 8117414155484147122316) (lf 7896017190651223769104) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 127008023060679) (lf 9150503904843137646664) (lf 127008023060679) (lf 127008023060679)) (node (lf 15772246187) (lf 801717703244398604) (lf 15772246187) (lf 15772246187)) (node (lf 3178845) (lf 16375513144) (lf 3178845) (lf 3178845)))) (node (node (node (lf 4630814725) (lf 878301993364799516) (lf 8707836095766389784658) (lf 4630814725)) (node (lf 11745452175) (lf 7600923335263932383260) (lf 11745452175) (lf 11745452175)) (node (lf 1089990970752647314) (lf 1099000914557960212) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 7986667575) (lf 9002902902068126203924) (lf 7986667575) (lf 7986667575))) (node (node (lf 11745239183) (lf 981891933365026870) (lf 11745239183) (lf 11745239183)) (node (lf 30239992635415) (lf 7084369478396991160372) (lf 30239992635415) (lf 30239992635415)) (node (lf 67626072694859) (lf 14966931530) (lf 67626072694859) (lf 67626072694859)) (node (lf 8658067577) (lf 1098987168514752548) (lf 8658067577) (lf 8658067577))) (node (node (lf 10738647188) (lf 136350381572180) (lf 10738647188) (lf 10738647188)) (node (lf 103916332548252) (lf 7527136375461634375738) (lf 103916332548252) (lf 103916332548252)) (node (lf 1925283) (lf 13556596744) (lf 1925283) (lf 1925283)) (node (lf 3522871) (lf 118758665027626) (lf 3522871) (lf 3522871))) (node (node (lf 1269903) (lf 837748703850086416) (lf 1269903) (lf 1269903)) (node (lf 14564270277) (lf 112158508220492) (lf 14564270277) (lf 14564270277)) (node (lf 7584210991) (lf 9002857861673805905932) (lf 7584210991) (lf 7584210991)) (node (lf 3457393) (lf 115461338054716) (lf 3457393) (lf 3457393)))) (node (node (node (lf 9740205138888510980100) (lf 810743601377476654) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 32439284441139) (lf 7896125283639350624284) (lf 32439284441139) (lf 32439284441139)) (node (lf 48933972254741) (lf 1564710) (lf 48933972254741) (lf 48933972254741)) (node (lf 13872528070710259286072) (lf 3758407716) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 10805715085) (lf 1116994973108994106) (lf 10805715085) (lf 10805715085)) (node (lf 1405189058732695604) (lf 8043645206227906461748) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 8389369947) (lf 666609712007053320) (lf 8389369947) (lf 8389369947)) (node (lf 3195139) (lf 1099008059235991588) (lf 3195139) (lf 3195139))) (node (node (lf 14698127515) (lf 1117024662070427760) (lf 14698127515) (lf 14698127515)) (node (lf 12953559201) (lf 9150666026733141884986) (lf 12953559201) (lf 12953559201)) (node (lf 1892455) (lf 81373255860236) (lf 1892455) (lf 1892455)) (node (lf 3506497) (lf 8117414167024857743410) (lf 3506497) (lf 3506497))) (node (node (lf 10805813393) (lf 963849490866536464) (lf 10805813393) (lf 10805813393)) (node (lf 8634058124478159274122) (lf 119855089664084) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 202317723713644) (lf 129751768203276) (lf 202317723713644) (lf 202317723713644)) (node (lf 3375485) (lf 7969903274725300846660) (lf 3375485) (lf 3375485)))) (node (node (node (lf 13624500363) (lf 981891932828155950) (lf 13624500363) (lf 13624500363)) (node (lf 33538930286643) (lf 1080949680798302236) (lf 33538930286643) (lf 33538930286643)) (node (lf 119311441748167) (lf 1062972119552196658) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846250171) (lf 1098971775351734308) (lf 16846250171) (lf 16846250171))) (node (node (lf 14161436819) (lf 1080971125838446656) (lf 14161436819) (lf 14161436819)) (node (lf 9224227824150620029098) (lf 927840487606960180) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725718491165) (lf 3758391304) (lf 68725718491165) (lf 68725718491165)) (node (lf 3293461) (lf 13288128550) (lf 3293461) (lf 3293461))) (node (node (lf 121506572230805) (lf 702640715028725776) (lf 121506572230805) (lf 121506572230805)) (node (lf 97926681115943860034904130) (lf 918839885421969472) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16712081609) (lf 1098955282677268492) (lf 16712081609) (lf 16712081609)) (node (lf 3244363) (lf 882808885621522488) (lf 3244363) (lf 3244363))) (node (node (lf 1400875) (lf 7379481341585722294300) (lf 1400875) (lf 1400875)) (node (lf 130306960629963) (lf 134153237331976) (lf 130306960629963) (lf 130306960629963)) (node (lf 16577880275) (lf 972858889278357524) (lf 16577880275) (lf 16577880275)) (node (lf 10939760707) (lf 9003002007648207601732) (lf 10939760707) (lf 10939760707)))))))
set_option maxRecDepth 524288 in
private def p28239 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x125a24ac5110929124e288849285970d3c16542cf869e0b3a13dc1f304f509d60f9827484f307cc13c421383e2084a1d6c37107590ea61b883a8874b0dc41d243a786e20e9a1edc37307b50f761b983dc887f0dd421f448f8a22123a248c51109210d8e1a58362a287172c82f44d78a1e135a269c50f09a5134628784d089ab143c26a505786e6415a887c375221d44060f89100834307cc0d0478b808a1e2a8a0c5550c5d1c3e38781b08e7b1f5439e513f82ba065a3e4c623070a1dac3e4513d847e01dc107513b8dfe1f2289cc0c7018600a21c2c36707093bee1a78647025a0b3a71ac6d10a31381e703844708c211747194e079c0e11542288e349c0f39342348fee887b0dd421e4e059c0a381c2348efa9c0b11542288e04a26f0c8c278911ea26b074c1869133829a05ca878c4551fe11e4e364912f08661e643cd87ef0fc61e8c3c990f1034a11ea898c6c9095213c489281d50f5e05cc385c7630e15447e0ed911ea25f055c33b912d8866131285cc1e3027d172604590b902e1171e2e485c70a8944ae1a7812d059544a636490f10cb2449e3d387d38faa1f4a892c1d509e21462891ce3b1ff611247fa51219cb23ffc2299044887b181c21e439f8a2219341cf84949c5f38bc7e484531f7110f607f843ca23f1b4428c90a90c6d130e0a78433098544761b9859f0a89446e020907a8723010c1c84301869a0c0288cc1b3037a04fa88bc1bb039204fa88ad10d03ba06f40cd511381ea10fa888d1110896110c75951119d9a115c758510f8a1e144421c426783de099a886c1dd027d442e1ba80f5087944261ba843c8ddb1e84376510783c6051a838c371077a159c1d44729a0e21ca2882c0b304790c0e1a68302a20705740ce51018b3e01fc1084dd78d7e185c3474dd58ba6173c2a2438186ce0e026e4c9d3011629326e0cdc11baa37241f28dec9bab37046ea83e31b9537561f48dc19bae37541f78dc0a1ff1b0434750fd869a17e42fe8304a1f70fac1f38ffca1f306cc87bc1bd02811dae3d0876aa1eb06cc0de8146a1e741fc08646ff8f421bfa6a5c5590c5d34de6a58d5508a234da358c6af0d620e7421350f189521462877c6cd0b7e43b63d487c10f7e178a875c5bf069202cc11d50e98fc21f8c3dd435b8d860d0c0ed832506b5439e2df85a70bc10d663628358a1cb1b3428d47338fb61cca871c0c101c143860a48feb0a9a40ea0a4c5470a923fb20a2c145036a0522220c0ff08810b161a382c4a1bf00cc1c1805f80be1d9e3758766a1bb00cc0168dc2a14f0d0c85350db80660e0a86cc1ed03de3c5286bcfe707e6376a86ac07507b1434e0af815b07b143463f78728a19f06e40e580e0a19b146c0b890cb8f4a1c0e3f18702a1930794863c12f028d431636685bd0846430e2f190c1a0e21e12055c5970bad029e0538011015542fe03a83daa16f42f47f590b71fb942f685e83e707ca377a85ed01d07e6374a85dcd4707ca34fa85cc1ab01ad42de1f683e51b8510ae28980cb085542d66988d4707e633a2859d0b31fd60fc46ef50b387de0fd46e150b19bba40dc1f98fe8a15f154c856c5930b6542ae28d90a98ebe1eae3d687aaa14f076c1ae50a58082016c01450a3825a42860f28146a13f19dc0ab82eaa13b0d3433f85c70d79426e287834d0d021af20d0c60701fe09da0cfc19f036606821cdc56100a60e6a84cc1e301c1425e03090958e2a1bae3ee86eaa12701040c7811ea123013c03146dd8dba1d92847c68308ce1892846c1dd0285422e051817b030e073a844c2f5039d421e14e86850c4942160ee81e506710e3e0118011071d420e2a6803d08d20e1a1c8c40707214206302868104f11c360ea81b10a321c343f787a2a0ff1c5c37ec7b70df941f633086670d7941ee03980a2a0eb199433686bc81e30dcc2cf807f07b503be1b783bf071d0016002800320f5016e07880ef039d0006059805b016a0002215c5d5085541ce28985d5085d0e3610e8e7c80570dbc1c64001a0ea00c4732855706de00ac0009072a0b707cc153905aa0f717cc1334777825a04fa003c513085500060038005000215840fd83990e421e843bb50798d42178c3f690718fde1ee23bdc7db0ef51dbe1b783908dbb1b743b7478b86de41c23bec01f023d1b86370877c8ee304bc0e746e38dc61e2a370c6e10ee141de1b7838ea0eb00cc0188eae8e3f1f7438f50739d760eec1c750718aba0e42837c031005a35da836c0f3023d1c763ed871ca0d71c743ed8740a0d303d408f506781b61bce3d485b98f821bca099c133026e00a22dac5b90a5616d2832c135026200a2831c12b025200a2830c0b301b10fde2d6808f07ed417e28783cd085506be0d781ab0cea0bb4348905d8e921fbc3ef463786860d6a318c6370a5a18c24efc9e50946277a82dc0f30bfa09da82cc1dd025a051a82bc15b02be0f727c2c6a90d4e0dc41b9842e9d0741647418f849eb7415c7ad827f05223a227adcf5b05023a927b1cda11ae20a346df4e839d063ab41408f62a0b34164149827f05223a42355c6ab0d4605741804e83850a0a5c7414f859f0a416682c8289053a3a0282ccea1050e3d627c2ce931ea20a347c250579ea63a641438f80a0a3010c82850558082047a66fd05319be00b40188d5899bf414c677803719bd414e017803500763382828c3fd0721) (q (ReplayFast.packedGroup 6 0x1ab484082ce884310843c3c7870f51427e12f909ea43303cc1395217825e125290ac4ef22d9484e28c9211a1b61a3a0d7c201035d437e36190dea41f0dd41b984d0a4070804875920305d9483631f82c4a4170f4c0b284d4a4131b040e885a70116422a5aec6750ce62d72903d19502e948163848750a4071d2c395516d8b4e45b2900c0410145477e1a691dea3ff436c28c517b817207fc8ee4b17864647da571c56b0755269658b89a515c6076c8bd51fd825a050a8cbc20f0416167c8cb49a584a62692589c1dd03352c1e3ca87a69517086479449a5962e2a2c57189a503ae45ea545cb17162626945838a8aa3f706cc1b14b1384aa2c4a8d2c32f234947e637991d08f371e6c3d251f78c6e05d4384875ea3eb02d406b51f3a3620e128f8c5bd016a422a8f7c12f092d471e0a691c68e531ca42f051ed82b2056c01451c78636471a8f5c4c5088e1a2a8f4c5fb2215479e3dc85e0960f1b340ec91d9160e451a8ecc5bf01661e8c3d490d10b721efc87591d901ad46fe3628325237d479632486bca3c70f148f0c5c50841477e33d83010c03180435e51dd8b8a08ea8edc1e12205476610f85e0a2f70c948bd51d78ebe1eac28e51d58cfe0c0a8e9c0b30b7e422a8c1c3272305474605980d6a39f1ad412351cd89ee1b0c28d51cb864e468a8e4c14d238f19d417651c58b2a08323b8c5110ee1470e36291c18c6e1a443e38758a37f075c0479166a317045c8c551bd84020bb28bec15f22f9453e3ae87bf229d42ae0ed90aaa377076c18390aaa2a7454c2f04a8b84922a2a8dcc08b235946de1839162a36b010c01551b383d246c638d876ca35f1bcc28e51ad8166080406b90eb2357434437851a9838a04fa8d3c0b90845469627b9162a347074c27b90aaa3431a0426b516383aa022c8a391630f5206ac2dc80d6a33f143426a515f8b7a457a8cec0b322cf18dc8b380d6a33706841825199a2aa17828cbc16709a91c3e381870ea32b1c2c3f55193844a365a8c8c1570cee0bb28c7cd99044a3d228c6c157098d462e0898028a31306dc0e28140a30f04b416851858d8613cc2d690dfa1be146a8c1c6c50c6d46060df80e0a2ff19cc263517d879a13528b1c1d522c545ee58390aaa2f30f34215516d8d8245b48a351778cea1f542df820122a31ee4868874922a208ea0d7c6750d2206bc3ef90d1047545d63e185e2a2e70f342f2c1670d0213522efc5e50d2e177a8b8c1d322dd45b63d287a90f8e1efc8b6516f8d9e18da8b6c69122d71a6c2f051698b7608ea8b3c6f50ebd45963688636a2c7451c8b0d0cb02e942ae36890ab0c6d457e05a8420a2bb03048a1515b829a05d28acc0750151455e2de8395084545563b087c4a2a7453428e515183560bb2896c14f0ce644b28a7c5bd0bc545363d587c2a2971e1437851498b8a08f237bc6f70bc544a62dc8706a24719cc26251058b7a176a87dd0e90d21439e0e28146a1bf1a4486dc7c70f49433637980d8a167105c20883cd0a1142c63d887a2a11f1b943735067a0ce451a845c0d70bc21bde37b87c4a10f172c21647c98a9a1f22583c4ef160d41861ce84948ff31b0c27b85188fef1efc2f047f58ea61eba115c72504551fce007801b023d17260e885c88fdf010484547938c761e4a3f1c4a922511f860ea90cc8fbb0d9c86f47db9c0e448a3eac6c121cd1f362a3908e8f83153c84347ada16642c23d0c3ed21f51e761a4910486b30d0c1ac476386ce436a1aec34306b908ee1a4823a8793075c83041fd83d607f20fdc1eb03f507e60f581f8847b0d2411e4237869208da163c36b079108e61a382c683eb0d2411c41e983d207d2134c1ef04d109960f7826486af0d0c1ab435586860d521c1c36707050dfe1b3837e870f0d9c1c3443786da10da1ccc36907311d863b187608ea71d8c3a9473f8ec61cfa398c7630e611bde3b186f683631eb40d847098f5a1c223c4c7ad0f111d563d6879c8deb1eb437a400d8eaa003238dc7550e351bbe3aa86ee8e731d5439c46e58f421b923c6c7a10f191efe3e087be8f0f1f043c3472d8f821cb2393c7c10e4d1e3e3ea878e8f2b1f543ca47c78fc61f823cdc7e30f351e0e3f187828e971f8c3a547258fc61c923d8c7ef0f611e663f787988f231fbc3c847858fde1e123a4c7ef0e911cee3f7873a8f6f1edc3e347458f6e1d123bfc7cd0efd1d0e3ee87428a4f1f6c29346db8fb61b6a350c7f50d411fc63fc86a08fdb1fc435047b58fee1a823d9c7f30d411ec63f686a08a4f1ec429347118f6a149a373c7b30a4d06c638881b0801b1b9c00646e58dca003236fc6df00191b6e36d800c85d30d1417442eb868a0baa176c34505d90f2e1b583caa27b07c489e4e3583b638d21c8c36f072144760f8911ca2270dd4889514783b24392853c6d1214d434e1b990d2a1ab0dcc86a44418c0e1102841c367210542060f99080a13f0d1484f50bf86e642fa1cdc369073545162ab80ee848f0d44123442f8a2610ba105c1f10415083e0f8820e841b07c4106505186e64142267c50f099d0e2e1b7838a87bf0dcc1ef43d986e60f621ebc37307ad10a62898428884f144c213442d8a2610b2166c34f05990b461a782d088730dd421c4305869a0c1217fc34d05fd0bf61a682fc842307c4108427383e609ca13bc1f304ed10ee1ba843a87570dc41d544978a22) (ReplayFast.packedGroup 6 0x7a407390f294174a7408747399926314c08681b903821ce46048197050e0aac62f8a0b0572302a39ccc53021a1ce410a8c6698db0ae416e4c67a562318a39cc2ab0e7130b62ac84031837164c2db4739869a306c6168c25050e2b341718738985b0d341a5829b159a0c2c56d4c1b98f2317c1a6834f06960a1c10a873908a611a461682b9183530b66168223191130b697d8c6d18ce15649524739a562308a388c7610fb109a613487390e21306e55e830b157d305e2958bff8a7618b2505c34d069e0d2c55e8abf061a282a5fec5550c5904360868c528f831c740fd410d84ba04342a8854f0a96303c96e8caf19560a9497d8c1b1921043695c87c1193a00fc0868bfd182e300c074845317fe32743e0810d17fa300c95c8cc3182d2ff66168bfc998700fc9674bff97fe4a3a619c013003e0292616d2b9185a114c6614c2d807e30cc15081e90e321bfc3b59083185a05ac0884c8d80320292619c03f19b22ffc0f487190dfe1dac087838702d630b61f080a697ff0d341a7827d052a09d42fe8c8c97fb2ff46168c97044630ea5fed2b9069a0d3c5fe85fd054a09d25fecc35007e30f497a845103d21c643b5838707c2325c61d80a707de065461c410d8f8230cc62f8c85019e327401f92b9052a07a438c86ff0dda332c96d810d17fe114c5fe4bff98be00fc067829503d21c643768ccb0ed61bfc5ff838699b3038c66c4bff87c20a5401f92b9069a0d3c5fe8bff01d217f4087827b02d6004c971c01f0151043695c8469021a2ff296dcc5f007e033c14a81e90e321bb46658bf2a59f0a8466ac1e908aa03a48794ccb809a017264bc351069617ac12d4c1f88fa0e4c21647c1869a0d3c97392190a760a8c3e08c0f1922332c60dc21518c51f061a7834d243209f401f87c1181b4b3c3e547c1807e0d3c1a69219054609f4973852d0a7617bc82d92b9192e305c60f8c0d08a21f040f48c1b0e321dac1c383e10b6d333e29692e299970d341a892da992f0d3c1a69219054609f4973852d0a7617bc82d92b919964bf4667845108c6187c64b8cd30d0a335420585b6a5fb188c6674ccb869e0d3490c827d007e07a438c876b0dda0a8c973852d0bde14d482d92fd26020ebc32a85870bd6333c64987c119954c061a7905b2572330c2288ccea5fb0d3c82d92b918be0e1497e92ff809a018a97ecbfd08a22ffa086c0e902194bee1a683510b2a4b6a97ccc0f042e318a97bc00f20ed03be2aa80eea5eb0a5c1508c28a5e707a48d88382a5e30ecc65952ef8cd6161a66cc0e9069a0d3c95c827b0bfa3362976c29703d1017e019805f07094b5e01992d6a5d71bb484852e98ab218b429d85aea5cf0d341a792e581e609ea971c53b0b6d4b862ac862ca5bf00ec93551f3a3e607a296ec34d069e32bc9558c74a5b701cc10952d98b3e01fc10952d78eda1bbc03147758b1a0b1a371c6e30ee94b562a7828d03d14b4e05c81b0a5a346cc1c352cf8e3607a2966c06d0b1a0f2a965c19506794b262f585b4a58f06541a6834b06794b162ae8390a58710243b752c18bf618b295fc03b02194af61df92bb8aae0e2a95cc34d069e4ade07f860704f54ad6021876ea28b01148a252b3838e06e409f52b1869a0d4495152af869a0d448e247378be6039c9578267251a1cda957c2d72277043489d8622a55b063c19c52ab8bfa09d2954c30d15a54a9e0c89054a54b17ec31a4a0d941e28341878a1ca54701cc10552a18ab610141c55287838e06e494383bf028d4a7e01d928ea53b41fc0f452878aae071c0dc9286a5370d441a5825aa53311fc885529788fe0ef494ac56707554a4e2fa80ed086d4a460e381b9028d4a3e87981e8a51b1bfc086528b8c461edc38b52898be6188a943d077008a04fa942c5fb22254a0e379925ca50316fc2f0527f86420d6293ec3450cea1ec293dc6cf22cf075c8b3527994222bc418d8ac88c03181430052778cea1a4293ace231f3e0a8474c52738b7e178a37cc6f90219478605c91e0828304bc0a0527189be19cc36181d5239a0cb4908442183b202d4210851ca4df027c0ef819ca4db00c42a7829724d7018c84ad09503d10e06026803300c61d9c1c0526982ce1a0426952138d86484a933c0bb017a00a2932c14d0cea0baa931c6c309be146a930c4dd078a406a92fc6d124b947d60ec91f4a4bb076428e51c9865e08048e4525b89ee05d292cc74b0fd90ace30582b2a4af15441c250a580e607c4852525583aa053c2709161a2c21462929c5a70d25494609c8496a04719cc86f4fe18c76197207ecdc10f423f841f9902281f303f407c81cea49f13cc27a84dd14f5493627984f509da29ca925c34d02ba073a924c15d0605491e0af83d109a949160ee90c6a4871754065842ca41b049c9065241861648fe1009190a47b10ac06585d52202091a91dc27d24323a0a91cc2ed247218da8b2c1db04020c2c33b815722ca0bb491cc74b0eb148de03992358b2a083a919c1db22c948c633b8157245f1d24176518d8cee4632916c28d1e491c8e100830b045a1c8c39390d10eba08ec34b863693670b4c4d9522b8bfa18ca914c1bf227a0c0a901c6772405479e3d891e6a44f02d40e89225a39a488e37980d6a3e31b340ec91f0a437486c0b08272a44301340fe521b8342486c13a521f8b3a084290ec6730d21486e30284d2a103))) (q (q (ReplayFast.packedGroup 6 0x34a64ec56119394dce08c9200a40f3e1c69183b31f253ce67998f390766345a780c0fb26e50d660e9832706b134860a79207243933e677e83b31e0132266448cf905163482988d37509a905e617782b082ef05dc0d18178a5eb4bd492d4e8785de0cf24d4c9a905aa2652598cbe117120b5c5984b91948e4c445c84df99d7e37e41478e86a6db01c49b653839776169c5df53818d92449a9bfc5a716fd4df62d385a917414dee7628eaf076e34129bcc167060901963b38064a6ef3224685536b9a0a4dac7574cc38c2e330c28e537582ce057c19f448780ae121c1d5537385e209e29b8c6bf0c2e1972928c00f24a14dbe76582851d114db60c080a2a6bf076c9af536b87663aea02fc04f00bd4da617a8210a6cf0e5423e536581e609da9b1c195014d4d8671a90a926a54d7e36891d726a54d7600f80a2a24f12ac893851ca6b718f432f535982ba0c02678c073014932f66788cbc8e6f0a6439b4c0b851a302a811c4df20454b7e14a92dea4a71b04929525b83aa496a8bbc31922ed46760eb919c8f27128c3c9438588ba0e1299ec56326794cd60ec9334a6431384990531580764c52965c5590b61460601c92ca97cf46045f352d386924b4a9abc1e5027d478e05c91e2a6ab075c8e8512d89ce44b2261c4e709854d462a89350a2e30c8c8b84c29807e30a2932c31b24c9491e2819246a307074c8c151cd83aa47328bec50322f94d4e3688356a10f03048435351807e0e0a9a7c33b06824d360ae8304a697010c1fe9158870b15341db8384a69313241ee534780b6047a9a2c5630aca1af2636c28118d90b1631e82c4a687057c2695341852a0a6468545378a6e14bc2c3533f837a06d40cc533d8b1e154c2a2533b8a0610fa7b7c569075138fe02a81ce83bf077c05e81ce87db0fb414582a11eed0fb61f68e4a9c2f385c146828b1c7d385e70b82a11edd3f8630082789f7b128c7f04fad9f5a0fbc1f28fbc9f5b3ed41f48faca67317342a253378d5e001a99ac0b32446451a58bc1d50da22c5a999c5a70d821782998c0b50b7a108a997c5fd0c594cb603e84cd07b94cae0398210a65307841b153278b7a443a990c14f26414c960ea8172a6470764931532183aa05d27f0c6c91fc14c7e3d78761214d4c762f98266941700ec505531b831e446a98cc4b30c654c5e2ac92daa62b0a540f453138ab2352c29d85b0a6231b2492a530f85de0cfa986c02f21214bde97b83a6a617063c9004cdb8076336a984c4550c454c1e288851307720e9237dc6eb0df54a3e01d80e9251d4c162288cb6a6071c7437451f3807e47ca980c073041d31ce9808281052231ca980cc81050e31c2630c44b07c63182935c031009a49aa609c04320ed301e60392a51825419e0ec9066a5fb013496bd2d70ec5335e13b83049983330425c8cd6a5f7095c2d852f58e161fc2974c5f10c4531ae112821718d547762ac91dc99bb143c66e52e78a1e1412971c1db0da20d748548e34a35f02d40ec91af01b14b760798278a5b716542d852d1a29a1782967c4b30c611ece32c87d30f650e66029856107314b0e021855b2585449e893865ea5970f9c1c352b98a1e29cc2708bdea54b143c289929d80fe167c1ef52518032028a915c50f0a260f641eb80110a561dba220c5110a1e11028fbc2ef067147762fe8634a38302e48ee51b383aa43b428d51818a22143c26f84ef17a92f9e288850f17b2136c5f3510f8d9a43b48a350f38cee496484f47dd809a1f72857c6ef212133f6288850f19cd33c62fd910e99cf03d421d444186ea110266ec1930a11336e15081e899b3143c289859307ad1a4e361869299ab29cc536c4df14d9334e34081670605332e36286732381330e893865c997b03e48844ca58366460264ec05303f5325e10b8d1899133224146828f19dd322667882a119f9321e2b383a898fb0bbc8804c7b8a9e3352163c2c70751319e177821098c312e45dc4c3d8b2a16ca61dc64d0a890b1e20c82c6987314140af850c986f057c26b4c358012018a1f6c28d1c310b1e035858907da0b1a618c12f092130b63289250985300dc0188ce6854f0a9c9154c2580824b8c08f4c09981207a2601c71f0e292c6626491128e73154401f81e8821f314c086834d06961ce40878c75181e30bc01d828b01ce2c646528c03181632bc612871303d2152c655866b0bd6325c19e809f25d1309662f871d0e66099c29181fd009a2fda605c54f0be607a41338c098e661c4a601c10d18ea317c5f9c2b919052c6624c81c70372050a087c73918a6043462f803f0aa2043c6048c030516039c60582b903d21c4c38e873304ce148c0fe804d17e5043e0878b1908ca118c2258457187a30d46118c369633043c58c845308be11a49638cdd19a6336c611c5550bf619ac3164b19a58e30e237ec1d323ed043e958810f18464ac46448c60821f31e40878b190dfa154401f8c6696331bf458c8c31043230ec20185eb215d2c662a8803f069a0d2c3b4838707c64b2c61c47698aa200fc8d946fd851a0a2c61e410f985a043c6128c5f16320ae4614410f8aa200fc62f834d069631ec14580e716320ae419e816b032a043c64386fd07c61da41c34b19869a0d3c1a88b1904022a3a63dc551007e0d341a5833b067a09f40ca8c7b07c64b42616ccbd043230b461d8c7d1913154401f828b18cf) (ReplayFast.packedGroup 6 0x475e19b9328a3331b1ca0d516f8d96076c85384ab23ad1d2e18582010d9e16fc3a5823b034e06ac91c474b8e5643443a5875705da068c8b743578d9e46641ab41118aa2114c947410b8222000c08551b38d9a46ca923c30f14fd291627884db14891e4e26d8792a34f17148d3438580660e12136c64b04d9456633d93588273194409c42698cfa491a0f7c1ef04d12eb6074928c97472e8c8ac849b1759519e7ce8db107e63e1aa32c21f1e41518e3648518a8a70fc46d854279ad6509a8acc4a917472e9c2518ba29b27464ca298ddf042e3b226c8c40122b135c66b88225043e39ca6b8cd93043235ca4a4c94912a610cc49e4d6b9ae2089c10e82231ad535c6a268d7104323642a26c225289905a603d82f901f605a22ebc5630bad51863ed8e0708be1114728545f948213845c3545da202103aa2dc4e116d951661f18dd2a8af085c79452f38aa200fc979545588aa3712a22cb77064629726fecdfd288a380a6fec45108d237f28c7c075080602a27a4d18f1e915146a28944ea8a7464c7a153db8d9a4f6a968c6cd25a2146aa28ce6f043e35ba8c9d4510432464aa28cd77043e39daa27ce9f1b66085c791544d843e089c7384ce3a89a338a8c7d18f1cf6087c6bc544d843e089467d4f499e9237a410b8ed68eeb118c1c3406d80da1dd222dc44908b64112727c46108b2111c727508f9b763a9c10b8f2c9a9f118c2258d4e80a7014c847544ba0c642e2712c4451da538867108e2908a23892505c45314155126a24846908a63e92a24cf9108aa3e22a23c05303d601b4847544588a63b4a312c5f10c49510e7588df708aa3ae2a20d1ef096950b6186942c99c7338c10c8ce0992f33b464b8d08a31f08648c750978062425c0f450479d6e3cdc10a8fb6927f418c0a34933927e128c49940658ec600cc032503f9e9208547e647c98f923fe480084471fe51f263e4844508ba411a3e4d04d08a240fa01ec03d08d21f2207fc60701fd50fe2a581e89e3f3c7c10c8e94a87b013c0268efea86750cc51d8317167950ee79c938504324daaa1cc4af218d50de7638f41043240daa1ac4e1177150ce191830b145950c62548a5ca85f1c0c3ac9232a85b053437e542b827e0514a14c12f0969509e6de8f31042e3aaaa12cddf1f8a086c7a15423862e2cfaa10c0f90875507e00a80210151507610091c0a83743b49c54e379c9e114471b5419829e138499247dd8aa21f72a0bce17229b45342ef41f5840207d2a0ac2b905d1504e08c82b4a823076c854c6d10a3a42a4919494b893612a44a5540f879a10a28aac6cf0bba45548b7540d836a0714070540b8aa616caa04c37106de0f023fad1cd0fea471aa02c3e71f294dc630e921299871b246614fe3936e27426e0c1bd038a020483142eb858a06a417547a18c2a12a4277921281fb370407e87a107ea0fc47f147118e224dc20fec05303f926dea028971063626da9e8d3d1238d501e189831514955016187832712dd0a6e14d8e4aa807076c28e54018f8e1a2a07fc0ff087d26ce9b5829713533fb480683b31a9126464c889a9139d26464d982d905ae26424d9c9b313494ffe08c910ca7fb142420653fb84d61bac18053f98c2e186c4f353f78c7626ba9fac315145947fe27b91fea25f2b745638adf225e2b6a9f9c5fd04ed4fc60608428a7df02f402c53ed8a964b7a9f5c5a516f92bb657884df15d94fa66a18fe70766401a5d2c4e109e22e92832c55727712d062b483a4803b007400c800f20ca016218fcb97148e0c6c5a0430986120c7c1908a3896530b645944c61a0323f9c8148c6120612dae25584a316d54f9e2cb83daa7cb01c403781cea113010c05146b98d761ae49e693a321114f8e007801101994f8602a83a8884718ec1ca842308f94f7e2cc820ea7bb01ec0e753db8bb6453470b53c1a0c64f0401453d9823244529ebc17b01514f56007801901514f4e0f881f311f24de446353d1a0ba49da9e7c0190751466e09082cea32f49a48cb919aa19713dc865925aa79b166410653cb878a40729e4c5a70b522bda9e3c63120994f160ea814d27161fd41745359866a09c49ac53c3825a441a9e0c115027d4efe29a853b0bad465627e91949baf1afc0ea8dd6a77b163c2d84dd7865a13dc30b8dd70a314eee93e867506361f7c34753b98ac6161a9dbc58f0b654ce62e89338a76b09c418053b38d7e185432e53b1802e008c05453af82ce0cf2247c37506e2123a9d6c2d726b509b613682cca74b1b0c9d253ab82be06629d4c6150d1d4e9e06681cea24f07544b841a58c7a4d6c12f91270f9e069439d82c4a74b13cc28a4dd78f4e1e943e987c70cba1a646eb53a380ee083a9d0d10909ad4e7e5d98ba90c362bc28cac68f232a05ca9cdd39b15664e7630e89a4a737185c30a8a86a3ff47fc93b539982be140c26a539785de08329cac6c90a394e4e8ff8692a6ef049c23d50f3868e43ca865d0cb0a310fb61f68ecb1bf60a3c7444c8999124dda9c8c6c309de14629c7c3231f651bae0de82ce80c3018436fc6eb0dbd456e0ea831722b54e3626a84cf02c244223e8c7c70fa14e2e366851c9c2f1b3428a4df99c2e37e2211c1ad0845425684a805ca71300fc1c35385a70a351a9c3cb2716de0b5c5d751538d9a454a09cc13905a13cf62288f3ca70b3fac1d9900a81a70764255851d0de6)) (q (ReplayFast.packedGroup 6 0xdbc1b88373127a1b34214892324c216f448a840d0b46422aa7dcfad02be24e4297853d04b2027c49e89150b6616a426e9036a9e30dc41b980b3016a53c27d6cfad29ee2272839c0cb20e553e618186a323ad53de0ee8119033553d62d1840ca9e722e46168934a9e3248c83988789f5b2514195854104fa14bc31a8945241e24e4011853d06de0dcc26f8fd3293253c47e88fad122a49bc40f8ea922da086449e8f2f049a083aa78c6c309be19cc2d186911d521fac14b876126a64be447a54efa36a00ac0cc54ed83c20cdc0cd417982f20ad2a75c1dd24954aa61938a0c8613283418492a8a75707749d554e9861e1e82a73cf9f1d960a447e354e58956129c5c554e3825e12c40a140fd8b6603f2a70c14d09ea0c5c0498164a9bf13c40b24e459fce40d42348e44a9bb392c229902ea74f0c3c93b4df789ee075486f4c099bee3022923c58f0b221af270dd3e5274d37fe72b8dff051a386a18fc31f248e28d41938b60a48f0c3492354db87ca3e52a6cceb31d9a114c6ff43d5818a0f5272dcf89088e3e4272ad4d91caa117472d54d988be11a48264de397e6378c2288deaa9af083c105859d060153560c9811ea9a712a45bb5019a65e0aaa5d6d01907ce376a224c44917590f561ea8006a9a30ffc85651f38aa247caa67c0c12969124e09786450962124a8abc0b50942455c3c39482a99b0754270851aa997515c75254c98b5213d4968512f8f3244ba9cac1d9272930266048eb8a947132407f547983ca1dda2cfc07f0b3e083aa24c603087d501e1128e88a80b132421f53dd9fa611a47da53b589660512690c4eb1a414c762e583a308594be636a94bc8aef082c0628576a58f14ac29d8634941b2834184940714554ab6569830b15c947961a6834b255907de39981eb0be6039c29386db03ee4c7289dc51123c90bc627990de834f180413d40e98be203a489d40db85e209ea06ac0d5034e036a0d2c4ab0d9a0692957c1bd060146e6362814f09d61bf28a6c0b524f543b633d93b49ed3020c8f84f37a29a451a175c31505d53886105807727b932be2df8cab8d9a43b4a414ca983a246e2650d4491c41320e6418de099230f841b785af216d099e076826699073fb41f9903a98eb15cc2bd854498c714fc29885b6989f36c4a028f86985f103ca3c8416981f07cca5d82ac9817089c6b74b4d864a0c2c5a64c099bee3da41458e3a97ef0fcc7644bf3888a11746f24abd8b5216b45f14a918b5216b45f845af8a7a14bc2d749fb8a6614ac2c346b383e2091a132cd711e6e3adc10b8dca8007000c62786b303820d3c1a894c904ca3244607810f031e4ac455e8c630432080465589fb29464b1c65484d509c22a42001c003157b317c132810d17e631d2001c265021a043c0018c7484cb313c041822525f24abc6554003800653246488c4f04ca0aa46578c0b00622fda132c34f069a313c55e82811905000ea648c9104ca31d40018c8284cb038c1a6834f256e09cc1518ca101d230ba001cc4f00060d341a780e7050230bc55e82a9195e153c6048264a993313c111821519564abc63154c78e3a07e2a51cc0f2946043a606ca5d09ee2efa029c1eb00a518962a78c0d0c494e4e2a985eb0b611f3e36193928e77156c85642eb85aa097c31e86750d7e185c17587cf0cb50bae39d874905d5531627b81d5242545ae8b5868ca2c30d442e986bc82cb07548b0416182ca0582846c12f2119530e0ee8198a1ff14b4a3447d18fa243faa5fc167234210f4a5f54c182ce52fe3408300a97b07941b150618aaa18d2256c645095a4182a5dc5310a8618b23e8c7d10cb10e2e1dd838a82c305840145337837a071499b84d6892f109c21486b5038a125aa5cc09f081d46860b391a0a77317a49dc54b78cf219f42a254b58b96001aa59d41b291552c6060842ca95f011483b54ad8ace0e9261dc47f09924d2429d84388c93192461d54a38082528aa55c075014952a613e92f284cb17cc1468264a94f01bc03a8006a94b102405354a3831e463aa50c04103223642133c5f504cd527e2c483caa93b1c7491052d989625202583d38b160e11f22bbd3cd25b2001a2b6c5770ada151270ac015004202926fbcdf705420a3470a549b8c9a125290fc2f7243d37de6fb828f1d094e7e9cf939d15d2185c5d35499a93225144b3861b115152669ce89410c2e22729cec6152739180e30185ff0d7941762268eb09d9f114476742eda0ba0bb2a4bc6bf0cea471c82e868ea92b17e42fb86bca9270744197808b02e9524633984e50d15523e0eb948d864a18da908c1d7061618da8a4c6c309de187433a92110a2902e605c9148a917154c2c346438c8619042a254898726490aa43c59526553e9e36a91d69f433e847d384511f1552163239186a9071b3492e439d873a490a634c21718d152063228494a8ff0cd4924547d808651ee2ab9076a8f3164c1ef54778ad61af2a3ad0f9033151ce209840f28e3156c83b4423894a108aa37c11702260d4489c81cf02b6462a1d3c055074d51b60eb8636a0ff1b1c2f144238b7a1b1c2f187bd0f861e542114109807607a483f8108a8d714e4298858688471e242114bff8ab22ffc2d854698a6a161a9b3c63b094a4d9aa0dc5290a6616c29acc3a507560154003528f83a20cbc0458d2080570114015528d8b360f5a91cc5910b61) (ReplayFast.packedGroup 6 0xd439b484b82ba0bf21abd50b29050c26954830885130dbc1b893e906e20a2413e83571a863b14803855125e60f84011801706e6013c84b80cf1095225e13582cd05961ab4957484b814a2eb21abc36f05123e2c1ba836f1fde0dcc7ef9409004614f41ab8537055e21b412a8253041e243c40a8f350402243446584b906623ecc10d933486af0dbc759836f1a6a0dc47ec804f281249b40a28ffb02320aa49c7884a8513502444b8541004e0dbc1b9837506ae3b0476688f7116609dc745825f121a12e476a82891d4e23eca6c890891f7009c00b94d485133a2c14488fb1db123dea048357112e3a6c47b94090a6e0abc12a82531202205247fc18f01450d5ea04889706ae093412a825710da0abc40a831d120a23fc2e294ff120d241612a82af04ae20540eb88f706a923fe059875f0eae1bd4868823b042e53fc8fa890686af502444b890f11fe402429b824b120e0c7440a88f7229a16f4112835691ff502447f890127862052480c0cf2146096a47fc541004e09dc7b98541004e09dc44b852f051623fc31a8dfe91ff22cc44b825f121a0a1c1468027002e0dcc1ba88fb1f9e408482084b929aa412a47dc5410a5e18d247bc2d305b222cca42891091eb16fc2de892d2012221a478c6ad0d4619ba0fec56103f923b61b783751c0e3fec475ce5708a64102464c1d90da214743d787610f5216e43d190d10b0653fc36880230a7a0dbc1b8824d041e51b44648875120e23ac9aa48c9804614f4107836f06e247d446488eb84363ce2464c86d04364702458c8c5185a253a435d11f1007136427b84df100521261a3834910c5204612a82ae8f370dc41b993f0855f0abc48246db89325182247c1d901ad0abe15786db1092136426f9508855f1b0c29b886b091e204405981d90a361ea42dc82af0106035a247c79b055f0abc2d1836f06e61044247479b855e1b6c424809f091f16b447642af91ea1b6c42488c909c623ec26f88b10d861e6c29b886b06920abc3da87b10f561d543ef851b0a2a1a2c0d1844709890abe36d88491192138c47d84df1f1223fc361879b0c72543424789010a2a1e943e38691060e0abc2bf88ea919323247c488ff0d861b6c42488f12a0a160448048f191ea136445886c30f3614dc43583490fd21f7c3d587b10a2a18e4247c4990936123c47b48c991da3e2447f86db1092232427188fb06e653fc93088f09193232425b8504a41f07648f5d2230a35232646488faa2cb16dc85b48c98a6e21ac36d884906e60dd461b86af06e2109c47885c52342232429b88ed09e61b0c435912d863206ba7c4c53710d60dc41b983750bb244b426c8f8927e223c48b288ed0b5e4f2c47d91a122ee23228b2d12d09b214dc43585bf0d861b6c424879b0a0623ec47a85e125a24f6c3e187bb03461d543e391eaa25b176436d884909c623ec26f8f8906de0dcc81b94b90b5d3e2629b886b0b7e2044702c1d925a11e6e1b983750cea483a36dc8b10db6240435f950d0a6e21ac1a4837306ea075427b879b0a321e8c3d587b524fa483a458c53710d60dc41b985bb0b8a109c478479ba2ca128c475950311ed1b6e27b81d50d860dbc1b9837511ea1e6c8d088c9029a0c6c33a86db11ee126c28c92130f461e943a4870324ca4c9412e810108aa11a477d8f8911620ae4702479b91ea0dd447d879b092623da3cdc4f703aa1b0c24d912d0f3614629d8d3b1216d53fe1b8837329fd14de1258536921b0dcc1ba88cb23422432a8cc5a724ed200e40184e31049545e36486cd12bd545681b8fe92a270f9480d4537849214da746cedd1d1a0a1474e55118b7a454aa87c4f709de2142a86c37106ea18f431d88b1185a23daa85c7a90b7247d2a84c4e311f5541e13582acaa0b140c47d88f50c2a52428ccc22723e9459625388f48a6f093429b47fb8956466236dc375092514de47f900911e220441ba91650db623ac8ab88f7092614da36dc585075e1b340ec85bd0ff60d94480950311ee18ec251851d08421e9c3d187a90f2a1e142dc933123ea013c035802d00c61ba447a86db086b049421a847aaa070dc41ba9501825e12bc2485165a01223c447f881122ca2412a7ec31b24ed53ee28184e2a9e316942f050098baa4022907c8c90ce6468447d5165816a076406c85b90f52451c99191cd09b223ec2718848a0130dc41b980cb085d0abe07e9009094e45941d785410a5e0abc2c0862d096a0dbc1ba91aa855f0dd42499165055d46ae81e8ff708a2412a157c5410a5e18b41b88375185a009c1b781dd235644840cd949902ba09ec15751ab8a8214bc316836f06e20dd408c8d372932404c1d98ffe871b0e347e88f2f04323aa21c6d1ab071a3b6a8d5c21504463d2a8b2c4e309de136c4ad500981fa45941b7837120123fa41d98d44a2cb13bc42e4fad8cd64502271c15f241d093e27c84e312b503f6428824f1f5a057c49c80fd103e0dbc1b9840f122a13740478ddc81fb093c7d6815f1272057446a80fd04a623d207ec36f06e6459443c8251081e14bc29e836f06e603f448a424f9f5a057c49c815d11aa06fc12788f52356207c04f891509ba0c2c7e151ab8da2020ca78830b22cd093e0418fad02ba23541b8837329f6207ca7e824f10f208048d5892329ff172c21351aba3ea46ac8e054fd9f5a06fca7d881f29e20764041815f1272)))) (q (q (q (ReplayFast.packedGroup 6 0x136449885150f4e1e8c3e987b10b8a223c9d6853680d3231401a885d01ca00f44588345120201a427184d90d920b9c49885150f461ebc3d887610b8a0b9444742e7806a21741b98375186e1abc1b8842680d3256c462803510ba039401e88b1128a0d1436484db03da1e8c3d787b100d21d84172c53704070b5c9a9406980d2223a0f6c6c910b103961b983750ce219dc61b895a806b1504297862d05c200f44808027004614f41b98375029a00d44a284f10d92075428c87a30f4a1ebc381876101ca19c433b895b09ae06f40f68537055e084c101827b05ca23d40b942e586de0dd417382e51e263c6c2288f16840700d40f68537111e0abc01e81d512021b244a284f10a321e8c3d7876101ca19c41b983750cee256c26b81bf03664344101830705ce0d8c7c291c11261080e0f682af006a00f44a284f103aa240436485190f4a1c0c0a6817303ef0404a3c41ed807a00d40ea89010d92251427885190f461ebc3b080e50ce20dcc1ba867712b6135c3d28703226a040488c40e583aa1b2445883450f6201a44478537061a18da034c5c50b7e24c4a7f8962806b05aca87831b0cea240401a9499298900d613e81d5006a07b44918807007a1afc3f5806910f214dc07285bd03da24f429b831b007a1afc0a6825111f6207a072c31b0d7e19d40a683450fe24eec38587610ea6184c0ba8e9b06b21cdc9324069863619d40a6834506de0dcc2e287f10fda1c2c3e38175129a53f201ac1ed100e0c6c01e86bf0cea05341a2836520121e6ca7f8879103e24f40e880b30b7e11ac3f893bb0e161cc43a9861302ea3a6c875823d24ca01a401a80e5040607dc37c446b92021c320f6c5410a5e18b43f5803d03da0dbc18d861506ea38bc0b582e108d60d4c19e446b82d614bc011853d06de005c1b982af04aa16c412980a3082107b62a0852f0c5a053433a803d0d7e0c6c30a94970d1e1f7c3a492650fd21c243f2878f120204048ca846f08d605dc0e880ed007201a40f6836506e2085c6858ebf0766246e02780608fd71fac33a891b123d1fae27d87ea925b05ac76044fb925a13fc27d8944925b247c27e89148fd700f448d891f122a1afc18d86150d1e1f7c3f587490ec2460c29b91c910e11b7e36f8062923700f448d86cb1022545a48dc90129c123d60809356900f00f41b88375100d23866e190971bb1221e0ec9395011e47e2416c4db09ba245240dc43326ed201e31d863d29e51e162de85bf1036402440345178b7a1714441403d92ce240401e891b0a2e257c4a084ed1c2e1ea43df88f52a2e53c228bc517128200f448d84ed12020dcc1ba878512ae468447089670d864e943d287c7105a4e9c792482d92ce00f42d6891a8f0b00f448d83710a2e421c496894109da240412c82af1c6a1e8c3c291e32041145e416803d12362504276890103b2145c3d485b9011e4744443900923ea24b2345c37306ea135c61c84ce807b1a2c01e951712be23d43d487bf0bc200f44af85a712cd1a2e4a0868b12ae136c01e951710b3240428a468b8d1653ec42c468b92ce0dd41b991a111c200f4a8b890106de2eb201ec90106de0dcc1ba803d234223844b386c30d16140c42c8bad83aa0c6c0a691ff219625362d1894c8d1700f44b386c306ea0dcc8d088e112020dbc271885903aa0c6ca7a91fe807b53fc4a0890100460dbc1b9895709b600f44b386c30ce62eb429b82af185e10342d192370d161fa43d5912524ba216404f882c8d171b0c4a086910d160c1c1978319273a2164470815d29f12eb64b3803d1282255c26d890106de0dcca7a88ec929b020c208403d9282255c2a0852f06ea18b44b38509175a00f44a68433205e18449ce90cd823243325d6c9671282136c480836f06e6027c20885a31e4a23b636183251c6a436c90e461186de0dd47f28469205d00f61ba86731282136c480882d26461e9c3d1878f0f3244cc262814b02ae23845d688ed205e0d344a0853d06e20dd49ce86110c3a0cd401e944103ba1dc43569228807b0dbc1ba83af1c8600f47f24bad928224040808bad08d544ce99187a50f8e19cc361894109b60dbc1b99133032210442d18bad0d1544ce4a0836f226611542298feca26725041b790f79c96114471850cd86ea390a84bc4511bc1410e8218ffd08a2413a810c251110d107e98f9402872b1e8c3c287a70f2a4d9c1ca81ad083d22c61b883750c7622c27efc33310953f6612a896306a614dc447890104a632bc41a432186420b649a9489186e20dd431d863d11213f2630b89069f4b49247c5c6a326513e260ec90cc9e730dcc1ba87b124fa19cc43391a110fd3cd64989009111d3c9612c82ae9d830f84297853d06de0dcc2db93b09d370c6c8994e5b84aa16c272bc6c912020dc41ba865d1f7a22c631e88b090f70dc41ba8863185a21ea6ffc2fd05fe06cc3518362851324041444dc7a8021e92648c5bd22a924d672d845d088a3e92484c1dd21ee065a480c9010942126c484490b86e63242480c499120224d425484a7129a16144854c319f9211147dc4bad82324e72484c90909325022488c5bf12552436323866e920f3a8479282171b69241633986c50d1d24061b88375186123ee04586fc91ef08947534891912230b444f48cb9bc6371a459c2a906811c7e15c871f04cd1cd629b88788e3f1cd438f81fc8e6f) (ReplayFast.packedGroup 6 0x18b401a803d12020dbc1b98375004603947f6902f0896114c81c90f701d61afc10988d1234201a449385090f4a06443e384110b465242109c02312020dbc1b8837306ea53fc2148427092e06fc2dd86af09ae14244a481910822168c9ed40eb86e20dcc1ba88e51262468424b895b0866253a072c0d3007a240430a893120121e6ca7f888f106a32bc4b1402381a61504297862d004600d401e837306ea233448f91a10c2a13bc282903881a700d401e837306ea201c46a894523421afc49c86730426034c172892281a70dcc1b780d31fba034c480803d128a0dd41b9803511aa468449c84df00d21e8c3cc917f0ce6130407586bf100e084c3d885c30b821ff4011836501ca184c30685270dce1d943c6837f072a10da072c5410a5e18b407240d3920200f44a2837506e600d446a91a11272137c03486bf0f4619cc40382130f62171443c85c30b821504297862d06e2106c20e824f201a00f435f80230ffa0d94309860d0a4e1d941bf8387230200cc069824b103d093e1b783711fad084e1a183490e69080e011803506e60dd428191a1119901a636485148047008c03485410a5e0dcc07e862d203d03f61b7837306ea3f74228901681cb0dcc80f402380d213b401e803506ea0dcc01191a10d92240403483e10a8214bc1b7862d0d1623943388615049e3fb2011c02329fe0f8407289270a0a03f20f6c433205d03f601e86c900d224042a0852f06de18b449886150ce6093c7ff40e5878a01a41f0803d0a8214bc316850512b6185481c402380d200d41b98375004623748d0895301ca25241b7837106e60dd424b892b078a3f741bc9503121d039601e8069004603f42a0852f0c5a039207ec61512c503961ba902e804701a41f0803d0a8214bc31685af004618542d2903a80471504297862d01ca01a41f080350046005c1b8837306ea23948d0850b12b6242c0c880fd12624fc405240fd86e60dd41e2901f1c82115480b40e580d20f842a0852f0c5a16bc07285a901f903961f084fb09f2039442e40fd86de0dd48214069928a0dd41b9803511aa468449c880707c200f4011836f002e1afc2d6892d00d203f40f682af04b20bac05290b683db0dd41b9803511aa468449c8807007a1afc2d6892d00d203f4a7f892303da207c05a91be83db0d0ca7f892306ea0dcc8d0893909d219cc12888790b8a1ec43ef8325243903f642883e10b5e242c0ca80fd064a3f1207ec93d0ce614dc43c83490b7e479a034c5410a5e18b41ba8373006a23548d0893909d2214407e8213066a526201ac203006a21440f683e1007a01a435f85410a5e18b448084f305c652642d682e7055e0cdc07e85051f161a2a173d3a721b638d2171c3e106de0b8c2d682eb20010b8e1f086751202093c2d6837305d6409a127c4f307ca371c9d2421387c214bc29e836f06e60b8a101c1ed00d21504297862d05c200f401380230a7a0d941b7837106e60dd430a84f9040609ec1ac853704260b9c01e806903da0d6415783e10a0a143434586a323ae07b41f0850d00d200f430a85410a5e18b412742eb8a5e14f42db42e7a04a41147ff90131ef63d3478585f501da0dec1be85610b1a511a127c3e10a5e14f41b7837322ca009c1b78375032a4a9c18c8e2e8407093c17384e304050b9e12781ed07c2009c286868b025a4ffc840424f83da01a427c803d0c2a0f842a0852f0c5a14f41b78373049e0b8e8128fff07ca16dc827424f83da0f8428241ed83da080e01a803d00d2214430a950f0d7e19d410183190f421a3c0d1c1a305d9080e01a803d00d221441ac8537040220e20f6c1ed09c601a401a803d1202080c17180fd1272137c12788b905d60b9c44e8337055d0b8e271803d00d21504297862d05c2009c011853d06de0dcc1ba861509de0d64890824f0a6e09ec1098f7b1e9a0b8c7e9818f081d080e27180690a8214bc31682e1007a008c29e8915122e20b430a83590a6e084c43882011e9907b61b9837503da141461b86a3007a01a448a8359055e009c101812d23ae4202101c37306ea07b42828c370d4600f4034891506b20abc45a82eb23ae22620f6c4d9007a01a435f8675068a2404281824f0406136428181ed007a01a41b8837508d618e48f7446b88d6185435f8675068a24043d9446b86b214dc1b8837306ea11ac24b8517122221d2235c81106b319d40ed94e885cf0c3c16b936083db01a401e824f05ce185433a85410a5e18b41b7837503da22f418c82eb0f42227c0ed8119055e0cdc71742e7807a01a435f8675068a2404101c80711720b9449182e70ebe1ed42e288790a6e0c3c101424f807a01a435f8675068a2404127880705ca248c17387b50b8a21e429b830f223d0b9e3d5851485cb2404804879b29fe21e440f893d290616fc858424f80d200f430a837106ea30b415b86bf0cea07b44a3815706321e8434781db0fbe14dc3a491bd10f507b6034803d06321e4c31d86150d7e19d43d0868f03b2076c3ef88250a6e49f43cd887f0b8a249a034c37106ea01a4616894f007a25140f6879312b507b601a885d06ea01a41b98c370d5a461a072c4d909c6093a034c069006a2174072803d116225141a2837106e61b24172895b09b607b43d187b10b760b9c213893085cf1714447830b0a6d0b9601e86c9118a00d442e80e511620d1448084e305ce)) (q (ReplayFast.packedGroup 6 0x523c3af86f523ea21cc23d9143015a459a23dc31504b511ae18a81db10d1107e445887d062a21a4041841b083e46e441b441f90fa0c5443486c506ea106c2a18025031e065404f880528da137c3ac911f0f8e241443b843f1c9d0de6990887d04b221941bc915a86eb222c20d831510d248cc3ac87c70da211ac41b841f0b4607cc0f884f7049e0dd433882fe88d711ac20f85310a7e11ec04f82570b6511ee20d81f1299611ea24bc5bd03b6455223dc41b1b7111bea2b8db888d70c5412d85eb083f106c20f8ea488af095c051444388360c5443486c5237221f412c886509ee50b220fc41b083e10de10c8fc4883f07c4794841b862a21a4192888a878f187443b43978a8614c431a439589d624121bfc5430a624c621bdc4f521550c560f983152256218218ac315072a0dec432839710be106c44588370cea05341298805078e1c243f4837f083b1b042d3868c878f022c92d4397872e4be41bd886504be0e540f9853f04aa094c44083c71d224b2c20f8e8e878f22041ca85310a7e0f1c14a841f0b62107220fc5a7111510760f9802103e2387478c8217261636a21e3c1f30a7e07c47ac8f0f25960f1a1cbc39506f621942a181f303e222141cb885f04be0b547ac8f0f1d02352c1e3c2191ead0e5e20d883706f621944458675110a095444086c7062a0e54298853f0b62169c34687df0e9249941cb8e6905723a7a1cbc315110a095444086c7072a0dec432888b0cea169c34687df0e9214c429f85b108360e5c1e3441b83e6046419b82aa872f0dec4328021002a20dc93291c70572085c1cb8d8c878f52ec7d54315860e0dec43281f3062a217c156888b063620dc7d394ba862b0dec432831511150e560f9860b072a0c1c74182ad10bd0e561ca885f1116185c442837b10ca07cc298853f1df6218412f8255110216c42d383c59eae0a5c7474395872a20dc30581f3066e0ab21d8c1f31c260a346fa439784a6028a1cac88b06f621940a6860b03e621dc27e861d10be0ac408093250e121fa41be837f84aa22021bec6c12a310dee0f981f106f60cc46ff437b9116217c0f981f11fbe20dc2a180250a62005443b8635023e041c30e81f31c3e382c8958861057238a212cc16704b10de6278887686eb219441b830d21550dce2e7824686e308042df91510bb90dbe35686a5066247ec18043658d924d6a1acc01728950d162ea93e686870ecc01982b903fa4bac390432186020bf4176c59d26010bae33186690d790b9670387db0db623aa171d3e905ca0b8c1d88d3c85cf005c33d867f0ad9014e2b0805285cb34c4171c3b5076e3f5a157c45d088e3fc2144c45908ae110c7fa425983e607c4340830484a3074c0e8880e849f13dc34842138402097c787420383b2474a0f7c6d1083d07b631f881a802f080c00b824f040624041b9837503b607b40f190a911ca0c1c191831d23422174454815d023253dc0cb809f0a09005e10981ef002e24041ba849304a220d44a7896322ae32bc79a42518406093e48083252821084e12b82031202084c46488348427080c480832510d6080c3688901291e1d7c3d5925e84070abc1298213040620d43c289011006169c9ed4213855e14dc1298811105224f40ec8883002e4be418386d51202258c9c887a90b724744045885723ae009c452914911b9080e00b82af25f214dc1838901195e21e490a888e83df07bc1098253055e24040ed8202842707bc40a8213120214dc157886d04aa32bc4874213920220540ec8203a1520c9448941ef8b0a005a0f6c30b215104966718c9681fb1d0c38a40eb8daa1b4c12d403d8c8e0b4201ac0b30e1e524a013c3332651008e13582ca802f005c011802706e20dd46168035007a18e431d889111ae034e13582cc804f00f4364890101a603f427780690f4e1f4c07586588047240401e80d301fa13bc03487a90f7e1e9c3e98035004622b431e93b305ae14dc157886704aa1f5446e4023920200f406980fd09de01a43d487bf0f4e1f4c3d586c900460dcc1ba91a1004e0d1c31e93b305ae14dc15781250f6a19cc12a933312a5049612a8516804f0dd41b991a1120200f406980fd09de01a43d287c701d61b2445f86730d1e009c1928536804f00f436480fd01a6240427780690ce60a243d5802306e20dd442488630b8a1ed431c863b2882540c45e4017920200f406980fd09de01a43d787610f4643443d387d301d6008c01a8541004e0dcc1ba827d064214dc157801704ee049443188ad234222fc938883f22f63f7a092c63d05aa4eca00bc27d004e005c1b98375025a049484084cf0406135c08f9118824b240401e80d301fa13bc03487af0ec20c8415785370f521efc3d287c70f4603ac36481250d321a6c34e86731e7209543ea8952824b0cac34740fd81d600f448080d306ea0dcc01a88e52342256c26d80690f4e1f4c72b85410a5e18b41b880fd118a30b40f6894e81fb0b5c7ec82ae81d700f4364802301a600d4480836f06e20dcc1ba86150c361864307949911ca22c48d0895b09b601a43d387ab0f2a03f41e380eb118a0d1c0928451097e3f5c20d87b4824b0dd41b9803511ca468406985410a5e18b48158611219a1422075c37506e623948d0895b12020d941b88c2d04d6253c219900508f63dc41cb812503dd039623d81a92245008e06985410a5e) (ReplayFast.packedGroup 6 0x93e0b98201112508ce0ab9202845b023c2d4908a84071b3410141a382e60d240f986d124661d7c3ab81b10b821ec2060c5bf0d9a1ca4875403582e607c420f803504023ca201ac0350466030427788d2818300d420f858d018242ac46340c18182107c0b9853f03e2080479781a327263cc20d1c1f1083e05cc1008e7103e63c440b582330a8600946b585ab03223834073828b03463854203933b1e4e282c79541a383e208cc2d68d6b0b4e027c12b8918818300d420f82330b1a05cc01081f1002a03044228841040219d43a588550346115c6b541a38cea1b149d381a3238503061278035083e08cc2c6817303e208b44638201029a472479787510e9e1d24384872d0fbe524c1be880f11fa0304128422d806a107c119817303e2460c3af87570eb21c2486887490e4a472411682b3043e35ac10c8177283e3aa420388d31d46117c88f42b382e608cc8c187570eb21d248e487c70ebe1c240e98035083e07cc01080150d26182c16080a30a6e0acc7b18892858308cc20f91c30d3600d412b915511b5030620f81f1002a0304a6791431b2214ba116c24f006a107c0b985310a7e07c479791c1119e0b04798822d0b62318c8ae8536858300d4119802103e200542d38d6b11b6028c6c894ce849f1634119841f006a093c0b9884510a6210433982012482055c3a587510e9e1d2442a87550e5a1d5c26391c10c1a0f0ca67884c849f00d420f82330b1a05cc0f8824f11f22364362820127a250b41128e70849f00d420f82330b1a05cc339814f049e231c10091c90ea21d3c3a487090eaa1cb43ef9493098e0df440783c311fa533c128d1c111dd093e0a7841f046607c436281d30dfa5134665403583e607c417e815d04b208cc01a823589ee08d201ac1f303e20bf40ae82510106093c01a823305fe19c412c841f0582095c23542c183b6470a128c619049f00d411986c503e607c417e82ff0ce2057412c841f00420054051860d1ad61d643e38691049e08d626f8852806b07cc0f882fd029605742d98259083e08cc2c681730692008400a88f9115e21142758235101e028c128808b006a361415f8da0846b16340f981f105fa0574422823304b223e427585b3115e0bfc338841f0c320b042d7841f046616340f882351e62169c12b88fc846b16340b9841f04660d240f9823504ae23f436085a70d223d842fa87de858307cc0f882fd02ba507c041858d108a08cc12c88f909d616cc457814b05fe19c420f81730692102c7af8f2f1dea0b0411a86c325e9186620f85310a7e07c497d9426883f08cc2c681f303e20c94197841f10962112119c58d03e607c4481823306160c8c471884b10b508ce0b9858d120607cc0f886190402238c17e85b302ba052c461885b03a6186c45382d304661d7c1aa461b83e607c40b986190402238c17e82ad181e19ac87a461983e607c47728f111e3a0ae489588c28c2722ac2e188de8c2319c4339867527a508ce0b9834903e607c41698f511dd63c7415f82330361183e3ab90d10ebe0d2405981d70f3a0b0c0d8460d8d8a51b48c188008beb0b043d842b383e605dc34981010565170e0f98efa8b8318e48cd45b383e607c417f82fd0d5a1baa2d7cee51cc2086477b458d84a607cc2c682ad25f252ea2c6c2550b1a16cc2d788a28b67150c0f985311d064be431745af82e607cc0f888090b5e1a8c17f9177112516be99491a51075163697c854303e614c4607862f1d06229a2b6c1b506c514de420808b101914be63194268a3307cc895441b825e4b621cac6cd0b7a1bdc8fa43759c020a0c747417382e6106c1258249101e09344138375101a09641ca8823060e42ac26f883086eb0dd440c85bd03b60c2c8aa85a71061106e20d817306ea093412488ef11fa14c429f81f10b62240c6c985a71ed1106e0b98519083614bc36892330eba1efc29b80ad0d6616ec2f14537a4661d743df81f124f6020c8c985de8a5f0c2c28c441b85c20d4c297824d083602d436885310a7e07c48b380830a6d150624c81468a3305cc28c8541060e0e5412688da8a8305cc28c852f016a1b448b38083049a14f6298853f03e214de2d88d928a5f0dd412689288a331b441ba8519215648cc8a788cf04b2249426f892e8a330dd41838395119e07c428c91f1043a088c73b451983e2086c1108e768a2f0c1c8b344fb899e146a27cc4ef103913a640e84e589524e42271ce891d320a0c6fd44cf89de23ca260d0ab09de24ea25fc1f303e24d3223dc47b10a6136c427447b89c213c449b446b88d621544b091b912a111ae36785a710b625640a786fc888702d4904441f92060c64463441b91fa0c2c46d43c7926e213c4798943011646e21cac1f303e20bf417f81bf0d5e1aca1bcc1d719210dd606585d50d650c56884934282e70c54434817310de106c85584ed10ed05ce0b9837906ea0c541ca887d04b2140c19d811927550e56445839509ca21da1cac88b062a21a4362841b08d618dc3ac87c70ebe1d540b98375120a447c1ca8865066a0f1c42f43959116055c891844710ed05ce4458375062a20dc19e8259062a21a420d887d029e13ac2358543004a07c443b843f2306110c665875f0eb2087c11287090f8e39e40b9845507290de620d831510d250bc20f88370106106c1bc441f862a21a404f88050106106c445841f0d8a))) (q (q (ReplayFast.packedGroup 6 0x23e419a86c3118e055c8de83c98ea21eac28d43b1893204640a2436ba37600d2178c035060e0bc4855884485e300d419e825909d605cc0598035060e1b1439b42e18c160ac2166c1f11c2a318c6c9428f8b5a0764178423d860e05b2115c08b2449084e3728719287d05b627990aa81b303642f5816d03e607c46c982c307d9054e6b78db5051a367a06cc15302da07cc1098f591d4208ac14582c301b1084e0a981f304260b0c1d8828f05423a02109c5310a7e16c4109422b83e2241a109c153042616aa0d2c6c10b4a4a020a9c1a502a6003401a830702e607cc01081f1002a08f415b8efb059a0b2c4ae86ad037a0c1430982330456255470a917d014508f60b6817303e607c41e4823d1182097c100836b052e39b211ec3c905c211ca115c15302da00d41838173040208f4875836b0b461cac14b822a88e705cc118825b04fa00d4298853f08e60cfa23ac6450cdd0f260b98231006a14c429f825b06c20f2401388db08e716c411e80830ea90f2629880210a7e005405185b1047b07cc0f8823d052e0a146b683979cda087c747423d82da0dac11e8217062b087c76f423d82da07cc1cb8daa834b054c01a817303e607c40d282d905aa19641b083150c2e0a5c14282991cda37cc10082c30a3208f46b6808b10790c5629f9393034a05b41b581f3062a0e5c74882191ef90e5e0b682830502380c1618d7e86d707cc0f88f1b050239fa18ac1f10106364a161c0350042005447f41a582da00d40f9802103e200540d28f591d42241c14580a3031e38a20d2c17302da00d4118825b034a08041b08531004214fc00a8617042608f405185b10b5508f601388e2842705b40d2803503e6008400a8217051a0a846cf88ff076106960f981f11e1e48b47374153806a0c1c0b9834903e607c441385bf02a620ac36381a51046084c40582cd059618e435681bd060a203433b815724b246f2109c1a51046209c0a9882b0d8e05cc2df816d006a0c1c118802103e2005416a863d21e6203412d833301463f2441841a582a620ac12c880d02e607cc0f8912b10160b54109415382da09f40128015034a054c4788145023e051401a8543004a07740c990c70629054e01a830702a5069601a83071046069411e815389622074410870f02a508f62e1880b02da00d418388f1097e16144068813213e1d343ca81dd218e2074410849d03d90696413880102e616fc23d91b283470b540d24153904e054c418416d84fa0e5a06cc1f31c06387c1408e2880d71604415400d82e6003403586cd0b7e430a035c00d03460dac497915f266201ac99384bb097a07640b980b3195e0e4c36681730b7e0d240f984990bc641e43e187b90c7211cc96990d1024208f416182cf092a22ea035c36b001a068c0b986cd0b7e45d40b9892f03b202cc37a80d701b21b343d5851b29060d248af933100d60fac1da83c908ea126c0d8816d0a021e7c3bd949f259a03021e4c0b30b7e49cc3dc90d121d608f496686e107350dae41881a3801a00d418381a302a613e4855415382e6203c0a98801239a1ea43df87d48347076400686cd02e6169c8e980830bb214f20a9c03502e60ccc3c240b98e06524a006c00d04aa1302006c035060e003440790ab09f220c2006c4fb120624bc0b98035060e1b448ce92330ebe1bd41e4802d0eae43443c490ab282217148f091a7238202e41f5806b001a12ec30c400d876a013c1b58035060e48cc3b086d103b205cc059834903ce1fc4239839b0ef21dcc006877f259a054c26d81a30c1e22da27dc173006a0c1c36184fb282248cc855919d0ebe1d5c27984ef09be1bd43c490d1079200b44908619a3c2469c8e083b5259a42bc3c044fb83b200d4183817311de13ec463825911f2498c81187a30f5243442dc91c1043e47d227dc6c303b213ec0b987a321a25072260c78d10aa05cc4948035060e258436184c111fa0ccc19b88db114619d410091c10e561f1c30c893a8983258401a830709811e36413892912c2022c91344eb82e602cc422890311f20744045814f09d6035c89494928eab00d40b983330eaa20c43c2d17710191d5601a833303b205cc8e891ad0dea238c3e187d48e9f154c2d8474b80ae38fa3a1c4eb251d1cee27990e48e6f022c8b3473583ba44640cb40c9819200a2396c32321551ca60ec87a08e43025404d868a8a7314e42b3805900511c5603893d68e230754a64470f893650422b4c56928ed1c3616c871124fd005e00b8c748e17005ca5b4649802e19220b0c01702c11bf600b91ec8c87005c32146f9802e51ba37bc017127d1bae00b8dc0803b005c00e46e7802e4f0236dc01726711ae600b933c8d67005c933469d802e462a349c01721491a4600b8dd48b8f005c2e3468b802e418a099c017026500a600b80288a8b005c2a2465983e644ac45746358c8a538c25882a90cdd186e4a589328c331874277868e8c1b13dc88745f5843208946c045c19ad2087c72e45b389c22c5a2d7cee9042e36322d5c1f128a1115e0ea845686fb0c641be42af88b20aba184c3530611031e0638058883f090420f458d8da2500a29bc0c92639036e07d80da8a5f04ac883438b8aae0e2a263c3fb0e7511ae039921e87ab17341ea445b802e08c40b9913888af1b0c8ff441f8b321ae2160c5fb19790ace230845a84a314fc0f893931b25) (ReplayFast.packedGroup 6 0xb0e0ee9474846f190c33742139d160ae473341e781de1d2c1d441c9a49e079a0ddc4a315d506c62508bd68213158429340ef97f604241d7823701de3154018839b0a2212d432a9117058633f48a283c70a9e07a438b87b70362188c0dd82e1193506ee1d993048363084c2f883b3196d04260d88cc70a1e141462a839b07c24bcc084803101de32c42a781e90e321bb411b82c32122326a084c23701de0ee46688c5500620e6c2a781e90e321bb48488cb48013002408440ef98aa0e6c0d88cc70376445c07781c905d2329c97983e125cd07260d88cc70392143c335850927fe18c2077c04501de3312174c3af05d20bc465c449d89462c0224ac407236906ee0e481bb0a8111ce2ba8544877314442899307077214a497b44418062495c3b383f580624bfa1cdc39b07ea323c2208c81053a312a220c39b07ea323c62582a1088111c600f821087eb445c1cd83f518e2072435b82d120b50fd61cd83f5050e312a1fac3f505160e6c62542cd876a0b321fac39b07ea110661581b119ba331a1fac39b19010f1e6008cb1076632ea1cdc27d07360f1c220829505020fd4613444187360f1c13e8c210506311c1fac5fd20c10f1e1e38c5d053230821e3c295052e30fa1cdc6b703920b440d88cc707360f1c14b829119ba32621e3c39b0362331c62e829319ba31321cdc1b1198e416c66e8c73188e09fc626436f857207f21b5c0310c49099e15c826686930a0497943478ace0eb2166c471059a1b8c94942bf8aa20a5415f42f1998a0ed45fd42e98a22144ca5642e1993e0ecc5fd42cd88e20e6a161c5110a260ef4a5642bf8ed24e2215ec7390aa246c49c4425994d6128c5384237839206ec0a341b18362096411b92b884b3136c28784f109de29ea11bc1b10a1e13dc53641cd8b7a1b348af90c10bc1070e05a85bd0b4e422a0d8d1170232070c0c781b109b208dc27784db17ce126c0e68417082645149528f48839b144c2878bd3039a168c2f58bed0b7a454c0ec909913e108de0e18cfd031e0c1c12c84df046e0af43dc87c50e921d84919830703921adc5849393171a14ec19992dd16b20b3c84f8b34857b070c0c78cfd04b208dc2f585a309be144c5e88be305771b3488242598a1e144c5e5851117aa070c0e486b717be1b0c12c85a3272617ac29d8bdb0b7a176c3dc87c50ec20d6c5c3833316a64b7493e82cf0c7e2cba12cc1c30a1e2f7c3618b030a262f2c2888bd5031e072435b82d1165e0d1c31f825917b616f42d390791916316c60e8675050231ac5a982ef18fd096612a8581170e2f740ed84a30c761c32127c4a317c9070e0e184d9037606740d88be7192a020c937850f0a26093c27784db09362f4c11d81d9016a096415d82510a390aee36486d117de3e9c5c942598d5206ec2878b11063a0d8c5c9424f89b206ec64a86a9049e137c12c8b09063a0d8c5c64259838653da128c7a90b72123a127c6a90a1e2f7c19583251606475c5c3423b93c213bc4f84237847608dc9528c6b18b6087c62142379982089411b423b983a301460c82190972301a11bcc510972315a0d8c1b10a1e08d611a84ef09b62f0a11acbbf09be2ee20f3c1e709e250d20f3ca6109b629720d8c1b1197e0f8c64f81e7036232fc1f592c3182906c666c81b08453003c64642138be217cc651844118ed079e0d88ccd07d232fa0d8c50f0a26435491581b1195a0fd460841b187de0fc460e4175895244920aac6b50d4e17442e680d10cdd054631f937682970dbc9fd82cf0d4615b2074c6c30fa103666f782171e9d034631586290a8903060c4907a80d70a64074402582ce1a0466983010b3e06848d0400d80d6003441840158e2650fa006c06b01b2229c0358035001a075c0e88903066e216a006c06b02e608c401a800d11c6096419a833104b6256442d814f0116240c01a8307004a1d7c3848014804b00d4183946d0d9616044b2401582ea139c1e3400d80d603640b980b3001a00d410080c1029605340aa815702a2216c4ac83371206005437885b921a21d7411d86972421005601a8337120605cc10087ff01660c1c0f392330eae1d648688725046e005439180d1045200c40268212802b150c01280150106023c48e83cd22fa140c1709472818305cc10080b3046a05cc1a481f30362048406082cb118503060f880c105760afc771423582e6080401a83070e5e1d440d7c23b0d3646f2060c035060e05cc1a481f303e20ba4770875103620af4787406b818201ac0b9823104b601ac1278817104e169c36081730b7e03644048035060e0cc419b880d046a06ba127c8270b4e1b040b985bf01b2202401a83070462096c1988337101a200427f81ae80d70954407835b0ebe1eac03581db09d1030606c803502e6094412a82c3066e0ccc451824f0b4e0302161c255059a036401a823505860cc40b982f110aa236c04591c9240a456a178c035060e45b2161c03511460cfc41d86c10b4e09643a188a0846b008400a80a3001a14c429f84d9046a0f3472d841284a3094416142e188e61342128c4cf0d8a00d41838173233a020c12842c3859a0364006803502e607c4178836b04b2140c1e6917d067619c416188c704023d02161c2cd006a0c1c0f981d70d8a18dc8e187590b461f1c209868f05860b82239c6b122110dae0b98035060e0dac0ec88950c22)) (q (ReplayFast.packedGroup 6 0xa2467d269087a207a466c3fb183523264298a0f064a2872463c317141d0c2e1858323145d22ee45d8778918b1a049d048c3a11e230c6cc82151af1230e10d82211cf5230627b8a50917f50445bb43ad9e82085c76342cf80320eb2135c341067a0b3c13548bd899e18b245dc71519491f3e27b87ce9173514c7cd48b781021bf40b1833c916b0d340e7489991323422458c041098122be0189094902b063c40a83408d271a4c5d28a58915b136c53d48ab80ae04bc1d64885910a39a2447c88f0432088c772489991323462454cf1d1d2608647c145af8b5e39a2135c26b0609229e4538cfb043a3402453c2190446344a452c27d0c61205615188149147377c76482211f891b866bc86e11b7522866bb82231b71227e29485350c5920fe41f86f680d700bc035489d9d763b141da8d04913308546964895852e47ca449cf43042a3f12448ce77043a3a92130c26103f9223e72e821d1cc1222e79182151f05221677482151ded220e7998eaf04323faa440cd170432341242ec59d0419216642c885d14560c64525487f821e21fc6348c5890ff087c1128c4080a70da402942cd888e0b3243ec59d05d11afe7e686bf1dad21ee7629033044a376a43cc2211b6521de11182251b5921d61128f8e90e73a646d882251f3921c6683822519d521bea2794651ade08646c7486d9742293427b90ab16c921ae097865290d3136485545419032215c1a6854110ae0bd40f34867a7fe2072432c8591419218e2b2865290c3078c37390b890bf0064643485d86160c9451c485b969a2cfc18c8b7e90b30c8c19783171689215e106820b0a664f3a42ac85516e60c6459e4855864a0c2c5a44853863a0ca41958a4a8dd31ba4392c725052e392a428c193081d213e0229470909b01ec9b4484985de09d429d932a908b16842a248418aa6209241fc041028920f668f8f6d07663d9a3f6c09d012e0d620a4c54d0aa2052476f467b860a19ec3f6483b9bf23024644805f1bf230241d98c888dcf046c373483985b20b4c51448379492283c16a8a1e8e2b010438a483584d60cf2418c5a7204520b635a86a70cdd19fe33d867f002d20ae2b3949a900b0d3417482f185e22012414d0331a8e0edc7f548278cf60c12411c6ad10451e763ce8500904b149c2d848198b3a2062411c5a10f95208607b86f0903f1a049bc481d89d202a240dc53f0a6216c240cc2f70419205e2739108902b0c1419e48138116286a408c0ef0755203e00f80cc859f1ab417982ce901b12bc846428b9d3e0a2c713480b97222e52232c4650bc120262f084692241201e2c888058cf61512326d13b0c9a1512401c4f71425200631e82d519851ffe26f88ec8ffb11a46f547f1938e279416b89ac847708ec26d84df13cd1fbe27790de8fdb19fc2a247eb83ca13023d9c5330f651fa622984691bc903e607c91088fbf35746b384511ac11f6e921929c8fab2f9427b8a708fa313bc54047cb8c9e192c2a247c5846205cc1a8820505ea1a2c0e747c382c213523e0c2110a7609ea2cdc59b05d11ee691887a285170a2c7ab47b59caa3fe23d9c53b0ca51ec632982e88f4316542a2479f85d20c1425e86528f3b0bd40e7479b96360b545b84793836e071430c813e8f1b173c34891590421123602b848c8f0b07740cb47818126023c4b9477f811628ea3bcc13b027a073a3b9c0f1216d1da6039832104151d7603880a28e971d743a58a3a8ebb0c941918a588317062c0c181ce8eb31d64192832314e51d665c6832f14811ba63928dfa8a3f1ba428f87c08eaf0a5494f47558ab216da3a8c1dd0ee11be637c8fc68e9b3eec69483b31f5d1d2e1978b728e87004c37844c589d2029223cc0f3005111de06f80dd039d06a63d387a30f2a1e6423b84790d3206a4262472f9356275c16b89c08b8b0b5c4d244218b8a1082395c3411d0e0ac2392c29505323b2a344c6890d0e40ea391c54f19b51c3609984908df30a8471546f1897a09da354c6a90de2374410b8f3a8de308641128d948dcb1c2c26a46e3869a0b9c17441bb895606ea370c2230d7f08846f443d382c20f4c04046bd8daa19ba35bc16300511ac6358829505023862358ce2305163d4a354cd751d7a087c73a46979cfa35ec10f8eda8d2713dc26f8a528d1f19bc32082768cef128456e448d891a2b8a338c6b301c119660db91a883eb16fc0fa463799a603fa312c12f03ba13ac09f4619822a046c22d414b84d60cc40a54613a23a165420842e189fa0b82308c45b048d099e14282668c1f06fc86990570b9a10b2305d12b0c0704e421e46018982178e0bd81ce8bc317842f18e5108c638ca2f1c44b089a38ea2f0ce371cb1176e03d81ce8b8719d418d94c48b5707840ae8333032d16969be8b9d0b5a2ec21ecc3db07b2166c269456d8a9e0a2c94487cb0e364c522b4d4690c5903be077874a8a8303bc2b442eb81de0baa29ec0ef1c35149e07792468a2703bca24451181de53aa287c0ef20e914060778e20834f03bc0d344ff81de458227dc0ef284113e60778fe089d703bc37c44e981de4f92273c0ef0c05133e0779494898303bc9a341df81de077a25fc0ef268912f60778600897703bc92544b981de1a4a07cc0ef01f10f1e07791de877303bc3f7439b81de41f2178c0ef2139016e077805a85d303bc35e41cf81de073a170c6bf2751) (ReplayFast.packedGroup 6 0x10842b881b904ae49442f5942b0b960ea4a1d48058f26091a0dcc583036a06e413e83e104ae12d4a15812f174a1d3600192f318a5108612b911b285506e613e83e1036a160c94890f5218e204417189ea836b077412a81b5068206e21e8c2191c1d09ae4d2899715ce108454241b984ae00342f485ed036615e42b8826b078e0f4409e81b503ba06e42c182550bd624fc5e984f922561d0e2f685eb0bd221e425a88d31d06269424288590e9a11fc411448595820b5c56a43c7878e25721e8c26b036a07742f5893f0773051412b82ff97a64152135c1b5049a07740dc81b30b0617b42f48257001a0ee436b8bb90e8506d60da88bd0bd6364a0dac8bd05fe15c42bc81dd037206d40d9858304aa17b42f585e917ae04f419e849904ae029c183800d100a19ec13586ad097a0a943cf8545108a1204242840107a21194a1d8693223e2da25ebc1dd04ae22f417f85710af206cc12a800d028a0a8c5eac67b067927ae5d18fe725e63b1245ec2ff049a15c42bc81dd037206dc0d9858304aa17b42f585e904ae167c4f5841112b62f5409e833d117a05e25eac2570b3e0c1c0068145022a143443686e50a2607246308d45076e3fa24f5ca2b254627ac0bc4bd380264d7217fc1b90bd217b417f813d13d60ad2411ce2b1d4a3ebc0888fbe85ff15c42bc81b9036e06d417f83b98bd6228217fc145022a17b42f585e904ae003436b83b900ea0bfc5e982ad034e208c8c34bd38bda17a44f54bc3814202643454bb9827212d25d6c13b174b13a49004b9381e613e25c8c81f0b3e46823c0c7811b910b3e1ea82ce969b35242288d4088a740b42298e488e871da43a1907a850f31241438c6e967f0fdc1e190728eff1dfc4e048a7a982141244cc8a711311ff63fe8d62853b0a747c843dd80f20f72597d1f31d312ca60478093282225c258ec24d0b3d2c5e9248cd3251914f628687ac884b03bc27481cf0a7a0294212840c9603095c00688050d5a4922575c32f063228da571d1f31fd5255e7c392f31d311086364842091533c7c7c7487990f2255c4544a7b837e016249ac9351f4129ce69382a119e527ae2678bfc93bf27ac4ef4a6d855a4b9415a49eb8952126c4f5449d934a12a424e4905920a3e1a17fc257001a0d3440286ad108a12f417f4a61855218c207ec2df01fa07a2529ca530126023c4bb4a5394ba022c4ed448b891603e24a3c9471ea5292e02284c08daf24540a28a2b00e6078c41f448d83ca1b5c1b1442f891a10ba51cc1e50ded172e2e58257294e4802517c18f006a1c824a1c1f1111603444a14a2b83e2010403992b10d160ee2514c04d24d9287e1b0881905d120462b38810941b0a8c8fb42098412091a24ec49d1349282e472820c93e3063c05349ada46a230a4b3cc3d276e091a4afc5d512bd2596112904892c73b14819896184323cfa4a2c945207e088c10c8f2c928b251476b495f8196091a4aed1d50a89256e2f590b692b352bc20843159afe0c5473f4957843a088c73748fd8aaa19843338824911716642ce839a8c07180c95b487991163a7a313c62711fa21e474f4955a6fe2dea4a9c0f704f521de022947a8c4f23f443b8c0a8c4305e499545218c4e148431046fb8df6042a4a8c29d1f01253e039894d84824f7a4a5cf211f3a252610c8e98928f3e7c1468e98928b39ec10e8ea69287199c26790609283169c2ef441d8656169c20e90e90bbd03ee07d8302923b03dc13c49198daa4ca247ecdad1d2608947c148b991723e1a456c4f109de22b2451c53b12391b865d08b65064e293235fc6bf11461b8214dc29d05351be637c8ea491ef37f4a2143eb91fa24641f548a3844e23da450c8a3114208941138ea4927f35aca12493d9d861144765493992723ae2223c4471b8924e675984471d6124de22e84471f6124661f8945891db06f448c4185831a06140e7480982c2135a2f0c1890302073a07bc0f711d9119640485e108ce1192498c559104924be9a4853b280922d607d80f7116a09d22cdceaf17ee35da1ccc39926a1165e2cb859a925b4b8c56d492b899210ea1f5cdc307d63f72494c32f06462b92493c34f0c8e149a492c59d05d5184e299852b0a76184a491c0d1105920d615a88350561248627884ef14b11b7621686db8d6a1abc30486da87331b741cc491f8896410248ec52d0b6124660da81968dc71b4c371436b852e0daa48bc3b521211cde191873680d711540354915836e439a275c1dd09d520860e388209227095c9de47f983aa1fe2488c12d27fd05d63648174818f04ac063443f89920fe429583dd003e14b421f490f86663e9247dc32311f5242e5be8b7f0c2a2dda3b9c3e10ee5241e86b9032920b536c7ce484584ae00344224903a9a62df2374c6e924e9240615e8fe691ff00d434e878491fb406c6ee83e71fd1119622784651fe923e688584d691eb0b2c16881f30f951e6e3cd82d3165123ce16c82d5163923be7ce8f8707de3e6a476c0fb039d1ace01a86b282c7007c0b18cd691d753945b884a916d1239629d859d10c60ba2422c5c71089238e2778b7e9013448440490f10bc1237e92688dc8363129c25581b091bb303427784f114cd236e3618dc70a35236627984ed1719235e09784b1028d193632682e888af0c6c22b40a98082046405448d5812a026c01448d3899e4502468c11b022a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22b626e84f317bd0a76148829c90c70a6c96e8e828d0f07c434341c38d82070a40cd23b05351fae0788b16850f206414347b18666476a104c6c52919030e0618208848b1664122447983e611e23d0c1f10f411e7e006825712751e3600c88b68f030d343cf47438e1623e2343c78d27bd1806020860088070d2c3f5435186a216d42018409081612bc24c83e1075e1d0c12481e5246e0d8c45186a3271a1e044a88b9f16ae2e1c293823b0d0e13842788be3195e2aba3c0c49907c20ebc9ec91152492044c13c8e83168a2e1c5ab868716151d0e1a885b50816003412d8553077a4ef4063874317a64b6c3088247008219623a1cbc309d644521a8c3bf06a1182e45192390db21ec2293c8ad19a90d462da8b2306a2079445183630d4a092425785b507fe461c30585090a4e1d0c5364527804a149a355c27d171d182e451873502324d943558527a38a086a1a8c3510b6a103c2c9939286a316d4257825b07fe1e0400685750aa60d44451874f0db214249de92db0a4e091c43181bf0c161fa23c0c25b06a21e0439a4bcb852e3dfa5cfc95116892e3e14d93651d052e1e7f692f31d952d5e7f492f31d8d04ce0de81c502652d265598b5717ca45dc5f04b459f5e4bcc75246fd8dfa067259bc2d1038a091a599c94d05d10c4618e831106562d12591c40f04eb164c3a740fb84ee03ec13a4b0b951a2c5465789a689cf03cc9b284e704e5231e22e8e2488df0bec174421b84362c2c23743098612231c5634b1d811e25aa496cdaf23e635ba122c2452745172e2e5892c9617088410a8d96843735dc73b821b1d491bc63788f9e8aef126c2bb4b0183b226524a8c95129ce0a4e14982971d492546a7389511d312b0e0ec9126900f201c1814ac186125042512ca2514e20b5c520487f90fe34da505c6eb028d26de07b8272861b3f8c4db89bf061a25fa4f5c1cb0d76001a2e8cea51a523f1c49b8ef28757001c21485d1075525764ae8467089a390a4f0c95d20561154723495d9c9640bc227903892b7394c8258455207924de2a7926a8e1b03d4386416182c21fa2480c9011d89247e018805c91e7000c9788bf88c93192490b48e590565204a4546fb89462c2a02cc0590051018e37d80628fab1a6c96847d18faa145627887d084a3094428a480f926e30c2260c7f30982203c08f48e3977a128c5db48d388fe10f2462d35f15b5065e0df81b7032d22f65e589e1170e0de45ed4313a4f20c4c9fa8a5886270cb41898b4881931b2436186cd17e1031606280c8834f03dc0d348b5a2223b521b6cecd08a23b62099c08102650d9e1b3836d1fc9139e3029248889722d422588bc855f139c885428985120aba45ed05d1d7122d676e8ecf1d6921fe6a78d33089a34ea31bcb0909be2c0a144c28910fe118c31b487f8512247c7fd487b89b613bc5884445977e2ddc1878b4a855f46ac1578fff088a4112439d3dd1c5921b6815903908a23fa242bc4ed11c506c60d88ba28897118c2258ed28df322d413b4637889a3fba14fc637256d093e1278bd885371be414d8ecb053e37ea370c6e110d91a7634e910c898b061c2624845862e0cbc5a4481984fe0a44622447186624be217dc59d05f611c40d347e98e16135a086c58102191b8e2f486e28fbf1fa42e582d905a62cca3cdc79b0fbd1fa62e58b1f05aa2e2a3cdc7e928aa37323c0c113022e05fc22d877886170c2ca118a3c8e87059ca60826f11891bc67c384511f2d1b5e51082d714ad08ae0ec822a8bb713bc26d8bee8b97269456d82d7158515de59b82d3171d079e07781cf03ce0314014453781de073c03b8028890b2c8c5b282d7173d01663458058884b1f2c8c34421809e4fb21dcd26d19050ea619e82a3103d0bfe7998f3d1e8909ae08c8734836b1a2c886410d821a17ac0da8d9283731e6c1d441b58bd6160c0da81b9021a0bfc12a826b096a04e424c8b1d12b62284439830728222df44798ad685ff4a4487a90c710220b8c5d1887a84d704340da82ff023209542c181b50372043417f85ed0bd609ac09d84b51b260ee41a8834d18be000c450857710ae0a8c6598c79190a0d0c5fc43b984ae00341dc85370dce0f1e03b85da877303c43b988a1060e093440c85010a820bd4286886d233e4e149b581c9044a377217fc5ed0bd617a412b800d027e1ddc959812f1b2623942bc8571049a151450584cf02f109ae12b929121ea431c40882e30f022e8c6ed410d8372095c61980a7010606d42c182550bda17ac2f4800d04d60bfc1e38117031e04ec25a8cf1014a04e400c94a709d2321c086943b07710f1e0da858328550ee643c8f5b075312144d242ff84ae06d40dc80a70b06172a135c1452522431c36b90590232063c46986f1128a3a0c24e41b98bd6160c0da82ff285606e420b841103262c7449f41b985fe160c0da8257001a50ac08b81b90bd217ac2f6818f02f602640c8883f0d3a1a2c2068499096a14dc1e18139075215e42b8824d160218c491d826b287610946298c93042a31921d4ca2b047e167a17fc5eb075206e42f48583036a09542f68257001a10841dc82ff027e44643bb88210af215c41e3867b06710f1e2b885790bda17ac2f48257001a21fc09f91190eee20841e38742884306d42c184208373160c0da81b90b970464a1541b98bd606e41d4c411163a364a0dcc1b50b06) (ReplayFast.packedGroup 6 0x2fe4d98946817707543fd40038176000c14384b1095e02fa143c0bb01ba000c95882870ef222ec12592a3246e4c042cf81670a560b042598c1327f90b0625a82870176000c95880dd03c604ec25c83bd27dd0a1e12982870176000c039894d2562092c176850e850f02ec001828705820aac15a85fd04964c04295862c85ff54545ab42c1850e02ec00181e322321ddc06e824b26021da429d86f8850f02ec001834104964a8c9808c1702f102fe12b89fb04964c02054cb8d166a0b5c5f2406d965a2ef416b8b7680cb2ecc5b982d7165501762118b69164a2e9c16b8904800702ec02e80650082463c09d85530b3a03740f180cf00da09f408a8913000e02a49ea881d20e2317c0018c5311e6154418440a984fa167406e825707c2025c29c80a9096212cc2cd83a511e61d32054c55304ae161c1de93ef10362182036c041231e1674458906d0fe6309462f800323ca314c4f583e120e223cc97987dd050e2fd2032c05d0aba02ea02ec1e3017603742ce80bf058212c4259866b05fe09f4870813b0082017403280a880bb0b0425984b1017e04ec05d80410b3a078c02e93d5070e207202ec1e3017603742ce80bf058212c4259866b05fe09f4870813b019e0f8404b806d00924fbc02e94ad0d76000c62989eb20be0af4457840119ce21fa036c27d21c2033c43092950a864dac885806d287a22ba036c27d0ece2d3415e405d817e02ec06e8779058212cc0f1859d096219ac17f827d0276033c02493ef295a10641f090e1110601b47658d0500ba24f42318ce709963b1a036c3e1057a1ce438987190ef61bb448f8d171a9201b42318d3f0802351217fc0411162100c3f982ff070f4a5447942c184a602fc09d80bb0b3a03740f180cf05820ebc1de838727de10dc13e82a9006a1b9c03a84e918be000c629874d0aa249ac85d44379162309462f800318a60f841a087dd11310e1e16083af017e04ec05d80410b3a03740f190e105fe09f41c380a9903a02a462f800318a601d493590bb0e990e1e05f80bb0b3a0b041d781e301ba0bfc032c3e104fa4384067888300ca4bcc68242ff916230941a7834d0006314c1f0834110324bca160c0bf027602ec020859d01ba078c12b90ff058215547d682a90b0e04542b3853909d223cc3a58c92858302fc12b8bf728d604ec05d859d01ba078c87082c104fa0bfc9f7886109d2317c62988f3061349ac5fc42ff83c602ec06e80bf17ee0b0409d804105fe4f5440e80a920e21aeca5342ff896a11fc05f825703c602ec06e8bf7058209f42ce90e128d60f8404b86e700920c24151838705fe10dc4418215127910de21b8ea4870f033c44182bd00ba3412184c2ad07c2033c5ee8309089621b417f88830432118c81d4309a1c20e1c44142c191620d341a088190612324a05fc253017d017e6048c8900be37e205fc0bb0b3a126405f84b30b9615542ba82c12032155488c82a50d521c46a0f8bd48d5352ec3f642c1817e12cc24c80bb0b3a172c95981e3027e04bc06e82c1025244643bb914106824fcc87e86a909c60c22354c4e31045172e0f187770d5200d415a829b0fda1434429880310e6172a354c1e3027e04bc88c8777010615d41a082b103e61fb4286843d060e095c23286d9067a237c17988cf0f0230042dd88ef144a1c4440540bf83c602ec2ce8499285619ac0f192b3027e04bc88c88112876078c09f812f04ae02fc13e82b103e610f43f685a50a1a119442240bf8dd202fa2cec3bf28f9157612b85b510361fb2283cf4504323b2a070c55d295d02fe5088ad5226e2ba205dc1e301c202fc05e80bb281a42e487190cf194a126412b91450d5207c49d182450b3e48d43b986e70a6614ac29d859d08223eb428789fb04a612bc3a1910b0392141c60046a984ae433c0f180e11b26166c5da80bd0176503485c82530aea1aa440d86e68d53154c65283410d52201e01a88068d530ce410d459b8aa619943368824877314ec96e414990de04943548149009e0ee42cd4149824a09940a48064980321b46004bb583c6038405e80bb281a42e412b946b04a61b9c1a0821a88472e6c5da8bbb176e108c5de4c01a88a22fa35bc13b03e2016c3bc86b70a012fee1138d0097ef04e4a4284b497df03e49df881697bb0ea428447c180f603dc17c87c09673447c57048c9876638f2429c85311912b8e7548ef51f6a11046954ac5a52a0b8a04ec097013a1a2a18ec31d065228ea401c80309e62f72401c80315ed0b4e16982d916711bee37d89a49017447c40545c58b8a2b121c3c05d070e0af4682484595c63b223b3cd39043234521c3cd491a0a0a3468e405d80660e1c3b3805c8d63211452c83191459138e35884e2906b20d41a04bed841a14cc2434be7824a09941d986a89683091c4af8b4092631ab4351893097bb13d450e4bd79e8e3f2c10a8ed48cef19dc56a460ba77a506c3054b9f8c7a4fda53dc4d714f620225c7c2191b3924a610c8f2691b30f8428648c99252232242bc8d910ae2dda5c3cd771bc20a846af4b17864a470a262c0a700821312585c1190a19193e32784fe85071ac46fd82831d11020687a8915010124ee49d89a495e7227c96087e89277128c4cf48f991f22bcc2778af691f313b42798b08868f0d1c1e04619836e071430c8142916f406415a487b8dda30d231bc87b0c6d)) (q (ReplayFast.packedGroup 6 0x43e40cd41f386320c94563402b83e600ac0a2407780ee10da0f9c34d03ba00ac08b82fd03e60464001800d122a416486382e7119e0ccc0c7878d0b0219fc2c2832112be058c43b853b11460f5a1a6c1dd0056045c17e81f300e608143d883218006160412d42fd8006003437b41f38232044c015815d000600340c992f9290a07cc173847b022e0774001800d040a1bda173c15d09ce0bf20f9c6d305ce0c0482d868e805705741a68003001a12c40f983210226045c3bc80c50056064c45387eb087a4684282402b83e6000c2598321022605741a68779022e116c015813b098a1ec4086825a848b109c1228428864307cc00181dd069a0c8433680270cd6126400683df027e15ec33f81c512ce143c374824128fe492447c83071672172c9e49363206d0c863368027000600341ef825a83e70774001800d03e60c8425d8bc30b56172e1a6800d07be096c2cd867f0a1e09046c943df8cca1b8a190c65903e712cc0ae834d0006003408981170ef2116c06283210a0606440f984b30962045c0ae834d0ef2044c22d8003001a03141ef81191096521427341f38276077494e81f3078e48d42958958864312cc258811702ba0d343bc811308b6000c00680c507be04640ee91030642521427393650a7607ca1efc18f032651cc03c859f119e0f7c617852b295d16de55a8be3195e279a2d2c2410bad07060de81c10f39163e2c78225044636122c7cef7044236322bbc27d261e0a6a2b5c5a70d8e0c641b8c67506e115a62df85a72259030e2a286910185157636a890c8a8717c498445398eaa333c2c792e10ab214e4175453f838a13148c445398b2216da298c01f002208143084111852a0442297c55525dd14662a7803125d914462ab850b877652ba274c3b725fd122609e84888917000c0898bd28913000c5d6447b8006096a231c675063637da1f2ce9707ca3a7a0acc1bf02b214e2225cee704323bf221bd21f048a0ba2217c1c5085d06560ca88ca88470af47fb43e98916073a08ec11d008d0f560d0926924350e964d686be87173a5443a8dae870f0cdc15a437fa43e2cca1bccd5b1aca08646ac40158e3a00521b6cfeb1fba0fa47f4435987de544a1a7c5550ad10c2637980d485830a8c83641e383e21a2c0f141f38276045c08981dd03e2078c00c807709d61ada0f1c211041e116c28841df88ba47ca031c02f00c5071e52a8973149e0de451d419597e6108c6e6409f92aa16b404f41818d3e4e020a4d41b25b6201a094c95d13c103e655e9382817b40dc6ee82251d8d027e2d48b96812b23b428088ed0975017e5488bc90b4e2f1202ec36912350126244856b0bfe194a001c003012a044c08c805d038e095c05e80350092017c46a93ef25220ef404d4049817a00d40018095022601740e3834d069e095c067805f013e4ac446a804927de16d41c590e118a620644578898817b017404a8003031e433a04dc66b05d9025602e81c72171017e867805d8006078c094809b00be046402e405f800604a404a809b028a017c01a835880bf000c09481950302027c02f92bb012a026c0f18257019e196488683590ee204ac29f81f30a8651ac94a940b01f219ac23282b121c20c2202fc129000602f401a818f00be051205ec0030252025404f809b03c602f202fc0030252025404f809b03c6017c01a80bd8e421a741ac8867017a180202fc57d09660ef4094859d03c650e400180950136095c0678307031e06543bb835904a607cc2a1860b00be2ff4158405f8a8607cc32c877709661264a1c83af06fe0b0487087df00bd04a600181e304ae033c0948119022e044ca0690e3194a19c40a381df20e207c42a191451f5a0db4a35859b17ce05221b6c1e3281a051c00181290232044c08b86710a863eb48a2825721c614642988ca503be41c412980cf075e1614257860b029307c40a442ff8fbe127425485768253078ca06813e80bb044c517860121261aca001c0032522092c02e409d870e0db449c405d85fe0e9443b82ff074a000c0f1852f028e431c094812d281a2b1482a825304fa0174151905b0e96174202ec00303c6051c1298129281a415429790c7158a245425c825700ba0aa401a874b013a0f5447e85a51f890f5612b89fb281610da02ec00303c6051c1298129281a41542978915097243d4156805d11e2205202ec00303c6051c1298129281a415429790c7158a04b448a825728d643fca5986e7013a03e403a83ab00ba24d43e493870b5212121d2c00302890bfe00181e304ae051c48a90f5218e04a4a0682530afa161417f83bb26960e4422593f1074a134423d861b20610bfe0f18003028e50342ba812d028a010448a88b104a6431c29783af078222ac17f81f3054610f482d8479013a01d499b850b051207243ac8ae285ff000c2ba81e3028e0f044558915281a0514458827d0b0a15f412990c70a5e0ebc12b8463055247a401a86e7013a01d41ea940b266e142c0e482fe88c7078c0018147281a24540a288b10a5e12e486390f5055a118c388809d07c209f45ee828912662402231c1e30006431c0a28ce7103e0cf2225d40d013a4ad2223c6990cb50f5e20b83d6886f2e8c4a244239bc6111a1d2c6d917dd0e1e4638938861320ec44d42eda1fe450202fc05f11890b0695980f908c902ee2df80ba850f40046ab83b32029) (ReplayFast.packedGroup 6 0x304c438914504aa17a42f6824d107615e42f5857104ae003420983cf0b3e15143ab84bd056224fc12b800d06760bc49a74871a28a10741fc8659296921ae6a486831a8d0db61ac836c90cf12d429385088eeb1c2c174454d8a9a1dd2430c84509f2007c10580f68c67223c44242a58bfa0a94319464f8c9e030a42ed02d1d923e7472481111fd5082e11f820a8de71bcca41484b801e006417e4497a962125a348c18f0289171e00685c682e708c40b98690908b09049e645c78b8e096a420c1dd078e078a41dc583257520960ee91190331208e7d48e9d051a3d5240ec737035623ea40dc92111822ea23abc555099e1512071c0e30ead0bae9de82eb17fd10be0c78488869710bc77c420d841a0d2c28085330a7604b44354817a7922bd42d68b1490233a541f98e9e90170574199819a8c831e741584497a486096a20ed2bd021908a60018228878b19043374269956a2044547880b0006261c0ec88171562169c8d28a0300562a4c18c867522da408c8c284d9155e2a9c1348497153a3e9c54383d504be169c3a783c50839125e001898703b22ad418c8675230a2a9c8d28a030b4e408c5578269101605cc24b917d0cf2005a40bc58110152046a42880b9022160c405481188f62ac4001898703ca202c5599439155a128c4089482902b03bc643480b95422acc255880b15622acc00189870d924974408c7a90f7e250455a480b84aa000c4c38ab30d9249743d78761153a0d6c55a4497956a2aac19285a7092d1fb62d392d08fb7163c6b442b38fb60acc7278e4a8fd70de410f82251be11f763ee825a8ba317444cb8ad515de453457347dd8ba6091a3edc2b312b6392c2268e4c8f8326745828adb229a2be2217cd8907e63c12087c10f085d1e7608789528b37043c2cd4321821e0c821f4c10f07d10f1e08783c68a7f043c29f4539821e14e21bfc10f06fd025608780948f1b043c3e0477d821e292a3bcc10f11611dce08789b688df043c23742af821e0aba260c10f0981069e08781a68ee3043c5c9418b821e062a29bc10f0a6d079e08781e685f7043c17d4751821e205a343c10f123919a608788108cc7043c4a1464d821e222a07bc10f01ed061608781848c57043c4124629821e24c22f0c10f0bc1165e08785968b67043c3264599821e1de2293c10f0ea111de087847681df043c07742eb821e0baa289c10f0a25143e087850e8a03043c28044fb821e13ea27cc10f09f1133e08784ce89ff043c3b844bf821e12fa25ec10f09790e6e087839a80b7043c02d42e9821e0ba20e7c10f039d053e0a785b285570b5c510426f8a1210044044143800601cc3be9373028507c629384e109e213dc5ef4143821e1dcc3be8143182e4cac00181f10aaa22dc198862d0bee01cc844837f021a1b620f8c7730efa050c60b932b00e602840f1833504de0aaa0a1c10f00e607c431584ff03ba2f0c01581190d0e050c492821089ff5214001911b028a19a4331810f09fe166443e44ff821e18ac314807303e2083c068869109fe11bc23582aa8efb000c31892c7265600ac88d866b02891dce001807303e2029c0ee883f0cd62ff4318853b22b24caa3b7c08b14a91d66008877c8eab4be412d474d80560cea2e7c5cf12450bc635682f08e8721c46a8418183021fea390c08b23e91c4600189c28dfb1ba495584e288bf117422f8e4a87c7043c47e435986b240741f19036848b490c2cf824487fb0ff4a55431d863a2b541918a108d1b1a3437e8ead044a3f5237ec221044e3b7a346cd7f1bde088c6df468b821e1a2a223c4470d191be698181fc8a871c5c3db85428077153c150803a8dcf152c935410fa50e043a21fc3f9087d0d360018990821f043c1a643d788fe52b21a6d0cf0699043e04183d7021d087610e904688cf11fc23345cb8946518a233c92b003e30ea128c6cd04a1113e4dc8b55195e2a4a159c5cb0566119c227904086d3232467a4197a202167ca6087da82130da40844095832e025210ec21d044624a210ece73043a3a8a2f8c8931d910f4672483d11bf500be2f88dfb005e34121a5d3cd069510de5a58bbf086e2eea371d3330b4e1b0487d469599c22fec684442f8b3e140442e93cd085e0ba2223c695088d1b4e2039362887f10fc3b78011002624ba363c04f24d900ee01d8723253e21ec38c46bb8006029a224c00326c50f4e38c803b054211220e5c02107a5030e01080c280ef072c03b41c1837e07022d2c5990b4912261eb848889d300cc27444c587ae131235bc4ed11590bee35182fa8d67000c51544b987ae12e2217c6b5085d178e0c383d70bc51aa60ed800315850ea61d4834088a70fcc229453783e214da1a5c34b143d0f4e00c83d28d3b00d437e46998bd62392349c3d717491a3e2b3935885f71abc17d468b878e083a338c04520d111ce2be84728ca7521ca2e461ba1fe09da305c29125e515a636085688c03156c46643ad875a3772283c507207517c6018803b19e9179e36486d116e1175e941848e8ba3265c0458a108b970acc4ad44e785023dda25dc01100ea05821d3c95f074e2d02165cffd1aa60ecc8084135826a0b2a21bd177154d0c4e18986931f950f7e1db854925ad0f5e1eb800325350f5e2c1887702190d36086929a8643154ca0d859b0b0d0c4635d86a70d6a179c42041f3862207cc95642e783ba))) (q (q (ReplayFast.packedGroup 6 0x45ca3d82f10226077400181590b6a056c183818f0f5a364c0bd80bd02fa03e49c288290ace121c29b417d85e205ec2778bc713ba129c65794111552092442b417b97422e6c4e992151739056e2da8003022e07740ce80a500e617c20acc09b022e0bc408981dd000600340ac818f1786073c22d815b0d0e4e8c3a785f082b7000c3aa4159822e51ec0ee841705e2000c006855306421d3c96d85931415026e0ad811703ba000c006809b02b21bda04dc1bd02be05740be817f05e204640ee814717ee026c40c86371f85056608b815902ba05f40bd81190276044c0f989190fa61a1c420893e83d70a2442782b2821307ac0844021804212ea29fc0030a7d05660de8158839700440e545e98022208a185c567061507060d981c08b4b17a42d2478d837e1e323fed4bb15e512ee00c84ba82b3056c0ac45ff88be1ff21f4c5ff07d11e360d9878c90e30d0419e82f305611d5e25681f082a7054c27387571afd219e04589988457024c3de40b9845647340d580b90f492126045915f229647d241fc5bf0406381404184d90f611a6e19781d509ee169c3f6869b1bed1a560f2942a897b12f434a8225044234b21c7c38f243d208e00f80730c2117c62f8889104462a2a148c295052238aa405c299052e38023fbc09903ba0bf23f5c8790cae25123dacef903fa3f5a2e2d12b0c964b72169c2d30b891da61d78ac48b8b2c8457082d517290b4e16985c487d71eb485683ea842f37b410b8f4a8eaf0a146b644c1a7c613023a6c7b51caa38e42309000881f17a43ab40c589ce251a016c0391852340c0168d7280fb14242074029818a00a403e80068e8343443a481ae8d631d34411461b80064c6a03ec07d039d0f5e1de83d688f30284023405b806a446c039817b030e11e40148769047e016a2a1c8b70c6113a62a1872284ff13a41c2421583ca00d413f83130dee01cc3588ec51f82085479f4313802220fa13fc27f062607940a3812b04fe432426ad47b15890c4e0078145008a4324562427f862609fc484448d8b6a2282203c87715890c4e358861b03ca0d8c351848d25f2000c0a2891521ea428c7cc90ff1d4e1d04181879d1eba0a0446180410146029c03a83e125e63ecc0708407055a13541894741a2361a1c3a786be8d63079486392f90361186e12481e506c61a8c35890a1037a0c0c2cf812f25f2000c0a2911b103606c4a5f85091daa08846f3427f8492428c08c92f90c624e7c089848d000643240d88f991f9e186c7bb827f132e2bbc6578a84800b195c15c82dd0e821d1c39986ed000a4bfa265c54f052e195c945851880ab11fc67384cb252e01542cc45658cd60efc10585670aca5102274c76d0dde13a2348c5670d211f9e2b383fc87c70f8c5ff47e5803e14c413c47d38aa60ff23decb1d01a51d6e00183508e9b139c74646d3876e077a34fd20712ad1a461de84868d0f14cc29583fc8d0312fc1fe43798fd60de470082171c21197e151936489cf0a5c273458786e6096a1fec2f10b0d0e46001947d077e00342ab839107fa4b0c8288145122a43d42ba93d90d661b94328c1f1071917d687691d508e50ff6006947d0086155c369936d07fa17d483d94a50aea1b940f894368beb51f41df86908b2f0bc412d43fd80860ff204bc09700e601bc3ee457f8cfe143a297cbd320f61842294c04d0dbd12b619f93750d02482c8cb44778bea16ba212c003001a14a4299842484170bc4297413183c2202a060c2ef265601cc424853b041609e47808687002604c423b80c0893f1d341a0403f8cc2165c3ab4039807200cc01f8ce086bb0d743928a7286bb33fc9a08cee86170ef429741ed83da2b7a0d7c14d040206ba069c4ad147a049c0698a5f0616127c52e430b81a6297c18581270d96000c4ba81d706ba1d6c3e9863b0cbd0c2e18584ad14790c2e09382d705b2288c509835301a6297c09384a328220c1c44b830a81a712b451e80d3024e15fc52684ad22de28f22bfc57f095b1a7c093ca65290a29940938a3d0ca216144338a4c824f288c1788a63000625d40ec8a65095a297c093863f0fca29343de925f22ae2c1c52d8393248643bc50047e58b0a29923deca65094221c452f465b8cb60c9434d91548d3f21cc0f2943914be128c328c25514c6000c4ba8caf0ca1196e2d38b16888f1b043de87d3088e196c3f3869f0fed1ef636087bd0fca45aa439ca4d000625d436484ab24ba1ea43df825514c649cc328c2491401034e1a9857f149a21c453282d705b2288c50984ab0ca2034c185941090e30bc4438457f947a21cc532857f10e121ce51e887305ae04e4511487583ca235a439c6cb000625d40eb835d0ebe1eaca18925c90e3298c256c4ad0f5e1d84001897503ae082453344ad825e000c4ba841b072621cc52d84ad10e22932439c0b5218921c62c68867894e297241dc8e30952126c5e04775887a04e40d0458383ca47f22c0c271104d15e657885a715dd0c2618493948ae31b242eb451399d20ed46e744bd99da33841118ce485e30bc42c1810d07cb21dc0a243cf87ca3a52178c10d0af2160c2b88257001a17a42f6907700260f3c178441d83ba50aa1e7c5130ea212043ba42f18b060bc42bc83cf20ee095c12693e3083a0fe48a285810ae2003488c87e910cd0f3e41d85eb0b0651f412684130b3e364a178c5790b06) (ReplayFast.packedGroup 6 0x3fac7e2860b1d910b9e019866b07c60efc1d78555054a0b9c7f58f7506923b22173c0330cd60ef41df8555054a0ebc00a854904c2229497942619a0a3aec7328e890ec6158415c949d0ec900566988eaf1df23d9401882b9050200543da40338cd60f8c1de83bf075e15547ce8d231f0e3e4c019854907060b9c3b2876d1f2a1c6c2c483691f020a947a98e990e3a3bb408482610e710da61118e9885cf03c44a48f20852711a41b4423d825a10da0e6c3c3039908268bb82688197082404d802b25f20c1c0f2800d033608f45ac89b90b4e07648b684df09b213cc5a993ab00da057c0418bc30386080c0e780cb169d08f610492f90492066c366830704d208f42d38370847b0a4c2db420984124be40f286d5049225dc0ec819b0d9a521413485bf016632bc8ec822d0a3601b42c284d914a2128453586350ead0826104819b049209a4a42816b25f20c1c4f391631952136446f81f116b211c425642098d36066e5f1819b14de000c05c89e283372f8c00189e303b2066c26c809b0d86146c3d187a50f521d243cc87c70b7208245c4845f0a0608f45ed85ab0ce62d5418c8157231a49dc8c891bd0786087c13491f508562f32104c00313c607640cd84d90d86146c3d78761041108f65f186c30336136400189e30f3e020c5e1818b015a483a0cdc19b1712117c04d82e71049066e00189e303b21b4428b806d03362f6c26e851b0f5e1d841ad8be28337145c036809b03ba057c0cd823d17c5145e368809b03ba000c4f185a90bb22f6c5e6815f275602d40cd80830a2d17665f186d10136077400189e30f3e16a45ed917302be4eac5aa819b01062f0c2f0830f233a032e06582688b532f8c00189e303b2498c3d7876106b5136e080877685cf1e7c173445f8006278c036808f049209a40598be303b2111636184f323d510de04d910c881f15ec0b94355942e136c50c4257813619c20b7c45f1c89049e2f6840e81f3155c1dd87e680db000c07c806d014e294c6d840f981f22ddc036829303dd03e609380f91775049e036816f04aa2ddc0938b9b013620349da883b03dd05be12b89db00da034c52981d104aa2ddca2283550ebe1bd49aa85a880db01b45bb816f04aa2eea0b7c06d16ee03e612482690b7e000c4ed80b30bb22efc07c8437241220fc069406d80da000c4ed406d86a6033c03680d314a651140eb8353117e1b4491984990e6e1d7c0a281ab0e1204040b7406d86a6049c5cd82d1013607743bb806c824f0bc45dd83af0006276c0ec8127177a06042558caf04d2092403688bf288a026c5fb8144824f0bc45dd800313b6049c5bb824904d232bc24c84a121922eda093cbbf06a6472c09380d30932128404d81dd02822eda093cbbf16ee195445f8445064e00ac093469d8136203234bc86b1a8919860f28a0a846f1b5411b43e385e20f8a176c2f10aaa1a5c17686610cce18aa34bc2f10b0a4c4a33ed06b05b919e66d294071ee9177e04d911a817313dc05c45db89b246ea2d4c24d04d102a605482f1166102a600187f101520ec4512809b001a1f7c9ff81450932520ca0887a9060e1efc39a8bc300da16a42ef43b18d9e075c045917106461cdc3af941103561c2424c816f02020512054c5db04d216fc1d880a88c2704042e445db8152176c1d8c5a700061fc43ef81d9234a454c1d88a408bb702a458f8b8b0c7a000c3f887df0b7a2e040ec91a514824ffc090812f170a128ca448b068b9b2dc41938a568b8b12a45d4453796e609246578aa48a630534a6f450598721ff428244eb8952126c53b44c58cf219f400b44bb862a08945c7448d84fa218a243c5670fa51166257843c888703cc04d811e84571ef41158866884f0f842da87ac818b251c062936e87ab09d41ea425b86be096a1eac4270b9a1d3a1cbc9e517c22f3c5f2844314e10d4604d8b1286771ae428741b3800606cc0de869322310b9e04c80a10369002600492de85a3026c9da42cf81362092162c09b0e690b0e04d89088567026c16142938932085e04d814483c7026c173419d8a660b3a0c8c58510ed05fe1c883c082fb007c386417b8baa11ba091c26302460b120acc4e702a60c541428396828f1a5c10b8219044a366a08cc5c505a1045ea088b728227076c0ec89ce8137026c0ee943902b2051c08c90f5022e0bf482c857d0aea16141788003001a18c408985970186228c0bd817d093a3a0c19d82050cf505f67cc899105a632ac2dd85310bd20cec35f417b91461b6490c88210c0a08142dd83030326063c1ea8f4913be21bc169910f0fbe12a42ed41138136161408c863103ba50e40ac81470226045c17e90590afa0bc4124817b121e05f4139807504ea3d2424e8819032618c47a4849d0d6221bc27383150cae11645a4417d823218c408b8003001a1bac0c8818f1786206424e88f917ad05ee08c863103ba50e4425811705fa01cc96d817b032605f431382930d1905f624e86be82f707743d8820d0d39056609d809b077a05648a2858505e204640ee800302f618c40be835111420644262840d0b3e17c20bec193031e0ccc280817d1646105a0bec5b51b2505ee04d813b077a05640adc2f108f50566001800d018e13aa05ec9b3240d026e04d82f10326046408992a7022e51ec24680bd0aa64b6c10d40bd8226045c49f84110c2601fc0f1409b8136)) (q (ReplayFast.packedGroup 6 0x8647998eaf1fd608946e1894f002a088c7d7846b0a1e3e1c32a80171fda38c4078856c807f08647998017002a3fac75782251b86088c7d794851f0e3fb414b86550a9e0bbc06092b705463f942748e30802b0bac00b8fed007e14cc2b380151f0d00fe180852b058e08c46988ef9009a14b41758feb1d5e005c7f6854f1f0e00fc14b85191fce1c4c38b86570e3a1edc3a282dd18da07ec15b8f650a46132c30f80f10d0a197c7d742c785d63fac10c8f331d5e4c041128dc2807f34c475780171fda3e1c28c87130ef61c7410c8f33060214ac89e852d05d63fac77c804d0afa0054348803f0462092c0fc82b705723d943c681cf044a370c0ee8bd32656446c0bc8276807f0864799859f041e4c047ee8019058e370a00acef91a623abc28c87130e3a3fac10c8f331fae005464e8231272e00fa180ceaf1a62005c7f683fd075e3be4026926d1f0d0bae10c8f330b2a4e4a10cceaf04323fac7c380170bd63fb42a7829728360bac3e983af1df249ac69842eb84323fac2f5941b04323fac7c38eaf002e3fb469885190e321bb40188655052e153c2a985eb03fe0bac7f38585122e03f47eb8ef906a6013445780cf0b62165c2c382ff92be4f82175c2191fd60b962f5859a8433086475742a78cae0b72152c3e10d750a561628a1a85230814468812702f10a0e68282251a8d0a068af8787228d09ae5f6850084c3519c45c85530bd6534462742598c521564175424586ea3a7a0e5c2950502387203dc07b0b31072615a82b106624ada07ac0f505fe401c7b99029206a3c0c142871e832f000c52b89d716e20ec45d7408d8e5e023436b8a3a82fb17ac96d40eb800603aa0b7d1e9087a0ab20aad2f903ca08540a28249013650e448a90a308061de43be8011074a12740528e830652068440740f19c8a05bc7f684611c61038617280ca81a30904237407f902235ba02cc4a3195d00fe98088a080430ed47c94017805e051402c807f0cce000c00685730042005c1cd803f098a4a142499358802f008402c801700fe026c001800d24a2122c0688c868043155402c801700fe15cc1f1809b01c2000c20d91e9014e480403a802127f90346017815520a901fe02c82f1069d005e02c802f028a0384086855500b201fc2b3802f07fa051404d891521ea000c006801709264a5433487f303ca03c40684017805e155403f80590ace0ff40a28915000600342fd91e9002e4324078c64d0b0d01fe02c802f028a0384086834f00b200bc0a280e105c6026c48a90f5000600342aa948520b601fc216856303920f8c859867b01e101fe1f1807f0736050e2d28d9281e3026c07080f10a7a1b82078c09b042a0aa419f407f8ae60f8c35786631b250166001800d005e1554093809b0b0a050c1dd878b008a43d448a819722360f8c2ba80f123d218c408a805900fe104c3f4850881e300bc48a8003001a1554324817d219214ec07880588393490c2cf8428832f15542c28127005e43d41f181c90c62026c1548197071907261f18585024e050c53092c5127d050e0e58127005e050c2c290c923d243d42ba824907c6026c001800d0aaa446c2cf87e9216e47a404d8245082a20ec03681c9116a25946f34245813614220e5c127005e050c2c290f50aea0f8c2aa90c9122a47a404d8003001a18c40cb82a9023628e41c685090a1a00840e5420b81360d020a1c127013622cc2aa81270b0a0a9c01790f50136050c0cbc4d90c5a4b042fc84d303e1050e2c288a5024e16140a183e3075e065c093809b075e14341f08b44832f34ac77a8fd10dce3aa20a1c02f21ea0bc404d80030aaa050c31690ed063e0c340cb85bb221d065e2aa862d0db2133a0a1c62f10ca17e41804127805e0512078c0c30b2d0296275825880cf251495186be806719ac318402f8cd618c403383e30be219ac178803304fa0ebc611856506160f8c01783e10aaa0a94154885d0d3e0a0c00a406787c600bc611856500ce050c2084067806615d4178830b0cd6155488e85fd0bee18c403f819722020cc436c837e80a716f483f402f805e00ce105866b113d00be019850d077a00bc92180030b2e00cc33586310aaa0cdc2a18b0b0c6100be019866b0aaa1414335855525820efc1b380f10a7200bc1de83af0cd61554316932f182e17bc86c90bf07b642d433c806721ba014c05240ed866e09aa052d02d201603b402786de80a735c486e83f30a92365c6ec8dcf0b1603b4029834a806700bc00185550cd64b0401985b5077e0fac05283bd077e165c0539243024d02961df802f0aaa00cc1f580030b6a19ac1de836d014e01d430780a50c620104a76412786da01d430783d8806715bc001800d0cd6305c093402f805e19ac1f183bd077e0ebc2aa8291054e106401982e7048a402c76483991e0909162a4826125e60a0410c82451e290b9e00a8fea852300bc20c866b07c60ef41df83af0aaa00cc1418fd71fd634c475784211c610a0e1418ec91a0a1524a1e92d685074bcc14182a5052100ce7c38f931d320e64776402f877a0ebc01982e706920da42a48371005e0e0c3b686ef08be0a44979445f9a0a3aec9868dfa86e30b9c33583e30aaa0a9c2f888a10e2a01cc02094d7049633c21b4c34900660ef41df83af0cd615547eb8d311d5e013c2a592df1c620a9c00a434985ce00cc1f183bf075e) (ReplayFast.packedGroup 6 0xbc1de8de121fe362428c804d0e261c740fc82b70212042e6af84690151042600583772532238405440f99b9e002c6bb8551005e36c46f08ce91b120a5c1d9926a81cf357c6c482f11bc2002c1bb922103fa157c6e783bd0fa643fc6ef92991bb223841b585ad057900ee6f0800b06ee376447092e8801735dc0848ddb02e2357c00b8de108c2370c005865501f233a4289803a801706e46ef81711abe005c6f08d770e461c6437f8b870212376c23092bf01ce3694085816b00161c5c3db87130ef60f4c6ec8dc30a421a0c6ee843f1ba603fc25b88d9293d06e60b88d5f0212376c00b8de11aee1c8c38c86ff170e118495f800b02161c5c3db87130ef6153c6e190530b4617ac6d8865701fa148431181d30d8a0c9c29284c71a42374c1e583e10b6905c607a8dc3043200d44504109805e35dc6f08dc3021237648a28d5f19be2e1c63d41099b8637848a283bf28f6357c5c38ce900261c8c38987170e3a1edc084843d01fe181c240848302e2047c6c4855f0ac6488415b827b21364d5c0cbc5ed0db105c66e19145077e37846af87230e2651ec0098b870e2e1edc084843d0902181c07f8ce9001e4a5c6e7804f0e8a155c2a786550cda36c445782dd05be033c15b835304f6426c0b985c682130efca3d800f252e373c8a28d5f0a9e369406585f31bbe1f346ee843f1ba616240848d88814f155c1df838f20ee143c00880a682cb059452a8323215613dc5d841658056026c0ee8b471762538c1878bab0e1e066a06bc32306f502360a6831b09fa1b0c24d808b02c9019633a82e0804708c4000c2f10002179c03281390046000c895825d011a0c740cb80d712be07fc0b8941105b206ea0b8c9c116d62dbc51d877f22c64f1492a84d909ea2cf45b6917316c9035e2e882d913822dbc3bf839516cd023611e800080470004096918700461ad4402808d014f1a1c108408d8002461c35a812d004610dca1986ad0d4a09b4125827d0bd2193c2aa808d063e50443bf408d800204e40d8406580022a645518065282212a41344065825a10dc54c832313fd000603281b9011a4ffc046800100060ca40068bc3090a0c940b6408d8002472c15585cd2346295a000c21b06762a641268b6f000628ec0008485011a094427a80a71bb9000651d80030e5e075c19d8a9916e22c6c47388e90efe09345b7825104c62d9c1868499272a0c2411c87a50f521c0c2dc80d7035602bc00085290152040c0b8430d80061cbc0eb877f14762dc447593950f4a1ea438185b9028a035c08080a9035605c6278817084c72dbc00183950e5d08e651d81d70c7a239c474939506121e9c3d287a90e7a1c0c2dc80d7035606b405780b1000208e436f826301ce2cf40b8917328b509460018b710e5e0c3426c8a3b228e1e943d487030b721724001872f20ce239c47480a911d609440828103015e02c436f433b86760bc45b7433b80061cbc4758cae86530b142ed82ce863f37846748d77126e3622186c77f01160aaa0ebc1d103ae28ea10dc09b0839050e00a86f1165d04a642780ca824f204c4d140cb8bd616d420484050ab64b6c91c84c7002e0ac4065821b262218dc1d640cb84fa0bb406240ab81360fb201fc58528f6010c0228143027e4cfc0a284b10cb2004c0078127000600342ab9295005e4af415883ed015600fca0784fb0db902ae336802f09621264001800d0ea204a40658adb0afe2b0201fc143000651ec0228127028a00bc15892bd0962446432c8043001a1abc2b1803f082602ac2d28249269e086a01fc5630d5e4af4332802f0aae0fec19d86e5007d049e2c28877028a12cc0a18003001a04fc88c812703322f0ca7741278cb21ddc0a18145096210f488c831f03e2049c32a86e906190c7e26992690c0a1e72186ce4720723b1c815830b8a9e13a20a1c58507ca125425892a128f6451495d800f0cb20fe41d58143228a51ec00780110aae4a8424a80030cda143c88c8665001a15cc385850911fe0dfc6c9430191ee1c946504293852626a2175c7d511b50816102837e85cf4fac5cc42cd88c647343d2870309ee456c10f87f4832b1f240ca822501390a162d784770b8100d630082850ab600d402292c3228a17ac3a792db013643d48ea866110b10b1e03982c180064802142cf811a520eec7dd804f075e005c7e3926d1d49094e12980ca8507005c81d421990ee00520fdc09b091107061418ce8823f155c1fe40f580420052078c00320f503762459092806f011422140218aae451406e827d05520a8c1c880211e063e646a190351ee63b1428c82b90e261c740fe850b200d00868a280f10a2200846918d0f1a3a34f46828ce9057200dc0fe8c0325a9008607a906f00423a647328e89113a0012010c54f03d21c643768021122e3bfa010c54f03d21c5c3a287190dda008448b8c6d1ed500862a7802124d503d632b8eed1a46008449b8e9881e3155c7cf8d491e0e3ddc765906f057203c432a80f9201a1be448b40f198da1d1c37694af075e4bfa06fc2850009037604d8257228a01140c8947b0582047c07c8a61122a5404895840301ea3bb47cc8f971a463e7c7a982cd1f25030632f80c4807f13ec304401584323ccc17880150aa64b6a00ac2191e663e1c7578feb044a088c6e18faf007e005498d824b01ba037c17381c101de12e200ac03f1eca)))) (q (q (q (ReplayFast.packedGroup 6 0x1e84403403d802e17ac14985530b6205f4155803d0aba071423742ab8bd6228c9b28144852717aca59425f954a0cb48d289fe84b33e24a41422b9612066c50b91a507310836115800a83eb026c35d41e789be45b20e5c5eb04b106be26181ca83471f840d5920e830b0a4c00a400d8ba600320c0c03b002905467778f8d07023492091cd551ffe0e0478540b78bc20f6a030c185039e4ebc284405b89922c6429d932d07ba1662028c0b700a21f643d782ab00b60a3403086c90c7a197419183ad02ea0e3c19b80f8816f01443ec82ab00b60a3405b834909560d9205bc28d03ce1b2c02887d90f2e0aac02d863d060e02dc24c84af26c219740fe8323089a054205bc28d00c20aac02d8f9880a30aac02d83070ec201449a981e680a31cfc155805b051a01441c780b706c2048c1a484af03fa0c8c1d6920d1f7a097c3eb80f90f5605d2091c12304aa0912091c181034607541b6802701f102de7cc806189520c8a028c33701f20cc41b6814d0556016c146873f024607540f287530e620c1c12a8249048a0d4c1068201035e07d402883231a2244c408283a50736092412a8353048a02dc0c0806084bf0cdc199838f04be0db202dc28d05aa0b5c1c781e700b60a3419b80f90f5e05d4191405b85aa0e3c198836d066e03e40a68255048a0c1c02d824906a5016e3a98731040250540fa400d801a173a001c00300b5125600187dc824f000c0934291801a0a42070c00301c108de00682368927003433041138006044a242c00d09890e5e001839684b7000c12d448380061302240c00313e10c4e006831280530034014422b800608aa23bc00d0afd11ce001852e88e300342fa446f8006161a235c0030f8106d600681b484df00341374463801a11ca227c003089d071e00181c688c3003433f445f801a2342222c00d0db510fe001893a885b003453d442180062e7a20dc003160104ce0068132883300343e14413801a202211dc0030475058600681608807000c45e43fb80062f4a1fcc0030d250fce0018b2887d700345e143e5801a19ea1f1c00d0fd10f6e001925087b300342d943d780064c2a1e9c00d0f950f2e00686248777000c3ae43b5801a1c2a1d8c00d0c850eb600193f88147000c05140cd800603321d5c00313050e9600188328737000c4174399800626721cac00313250e3e00189a6871b000c4ca43838006265a1bdc003133d0dd600189ba86e3000c4de436d800626fa1b5c00d0a890da6001896886cf000c4c043538006263a1a7c00313890d2600189d88677000c4d5432d80062612194c003135d0c9e00189768647000c4f3431f8006271a18ec00313710c5600189de861f000c4f4430d80062732185c00313350b8600189a285bf000c4eb42dd8006262216dc00313190b660018998856f000c4b542ab800626d2146c00313ed0a2e001897084db000c4bd4263800625ba12ec00312d90946001897c849b000c4f9424b800626c2122c00313e908f6001898a8473000c4e442238006273a110c00312f107f600189ec83cf000c4e841d7800627ba0e9c0031341072e00189ca801b000c00641bb85420c2a0dcc0170cdd05ee14581cb048905c62d3816585e202320a5cfab051a3d5a06cc31509760362088c0ad035a307a083c08f08890236088819b011a00ac04d8b47176213bc0838b6f061e447c24c849b122a43e42938baa820f066c0888003176213bc0158b470cea27540ec92f91f4e0594183937115dd023600189d50222066c52a814b10ea2eac0838aef08e22ec40468b46820f066c52a810702ca044497c830703362954278800313aa07643b781770e061e949c88bb082cb066c24c849b21922eaa0a5c11102ca2dba088c19b175e086c52a811116de12a489b411183362ebc10d8a5503aa13c4254811115de2ec430a85c3168e052c593863d0fc5044600189d503362ebc10d8a5502ea1e9438184f1020e2ec4196876f02ed043611182211b95042e522945e821322046a340fd8136445207cc00312fd039e15b94c681c7000c2ef405b8082016a06dc1e50419033e177908505de218201dd4dd08a211a4721400b8076002c1bb810c807736c400b8de1001635dc2a882970076033c67488af009a362201dc03b19d1011e22e82bc8077002c6bb855106ee00b400b8de1052e07a438b87450f6e1c643b58109070a373c6ed804705ba00ec6c482b911a63692023c00b1aee15441bb802d002e378414b81e90e321dac1c28ddb0212373c1de80470e261c7432a82d7090e039c00583851bb635dc0848dcf06ee04448418dd907c242f423387ac808f011c0058d770aa20ddc01680171bc20a5c07e86571bb633a40848dcf077a35dc00b8de1052e002c2a88377005a07a438b874505b60adc0848dcf1b120ae46d280fd0caa43fc2438ddf044636e432f810a808f005c6f0800b1aee15441bb802d052e0d4c07e86571bb607a438b874505b60adc32a800d01f233a40848dcf077a1a4424385671b1243fc6ef82b91b4a088c6dc825b0cbe036c6af804703ce11a407140f981f2376c005817108ba005c6f041718016376c6bb8ce9076e11046c4410987661b1a07cc0f9021219540058d770aa233a46d8802f0d2219943368de11b1200f414b85190e2e1edc3a2803b18da0f5c6d2817b12bd042611880f919d209240058d771b62) (ReplayFast.packedGroup 6 0x7ae1788b3a83af0bc45b041cb85e22ae20dac2f117e106c617881d6835b0bc4587419d8b420daa0c9c7c506790636392880b1dbd04de43888350f020cf205bc137016d052626c88df029203360af835080f301e40664141821a35ca06ac2491549034e1508e22813f0bc406980d509661c445bd81d916fe242c42b809f05d5034e069814501362372069c71116f61b340ec81410a3a1ea42dc87a50e061c440a281010136172406941419206161406ac71101aa2dfc1788b7b028200ac42d921500d905063888b7f0172034a06ac71116ca2df425593950f521efc0ec82f116f603543fd8053153616ec5ba849707260504005819d0d7608a41e58b788283022c10d80d281ab08c423d40a181aa028450740d585e2064a050c09b028a035456a84b3134a1b2424c841b0a3a1e9c3ca84af15ba18ec56d80a102822b5c2768ae5273a1f8a0a0cadb095e2b7424c809b03ba1ddc1678abf0a0607b2050c1410103026405080808283035456a84b3134a1b2424c841b0a3a1ea42dc87a50f061e9c3ca8adb15ae13b404184af15ba18ec04d81dd071a04fc090847d072647448fa8a8315b22cfc57240d5828203540ee809b0eee2afc09f812f15ba18fc0c6841b0a3a1e9c3ca812108fa0ecc0d683af257600520a0c3af0136077424c81410ced035606a81ad831a0ebc04d81dd0836051409f8499025e0fac28e841d059e1e8c01584d90a0644ba06ac18d0136106c1c68ad7028a126428e87a90b720354047838c833b128c31d8b07035a00820c9cae515c246941c6418d8d862b920c5c2f1148d042e085916282ff09541294065863601920bec0a10fed052635b8234826712bc864411d81361e1207fc27d055503ee137850c81ef004c85940ed8aee0fb2075c2f108dd032e13e86fc81870c5c3a0408d895615c2040c09b036901f61f5818a806b064408f40138bd600d41908035095e004a01dc36105d100d6009812f0076004c96485eb011a00d41d0814508be032c03e8409098e020203ec03b011a051400980350742117c2f588a3073e01f407583f903ca11ec2be80c281d74b242f58b23011a004c01a83a1019600ec0a2845f25920ffc04040cb8bd615f496d4035811a17ac0098491114601f401d92c90afa4b6c2d88593078205fc1c481450926444c1d48034811b004c34c8487002617ac32280170cde154c41592db0b6203ac17f837280fb00ec2f5807d066a05740a48559282501f601d85eb00fa11ec19b92c9011a102c9ec408d8bd600ec03e80ed08f501f601d801300fa04e42f588a3002e29b203ec0130bd604e403e88a3007606340c9808d047e4c5c320408da59201f420283ff0326102c009843708f204ca03ed2c900fa17ac96d855b0ca501f618888050075004e009803a80431bcc24740138bd6228c07d80cb039603dc2f584b30eb60cc419b80210912004a010c1e5011a1964a3c879c802703dc07d80cb039617ac259875b066e008400992c90bd609d403e40cb81f617ac2a980f725b609d496480cb08120e2424940cb81f617ac07b939304ea4b241e0819d01fe078406582fc81ff004c964807d0582051207dc0130872005c2f580fb0b3612d207dc0fb109e051207dc0ff036209f400992c907c2086c28481f101f503fe07b80130bd63e9c129850903d503de2f580f708f503ee144801a81ef17ac2a992db06222012065c0a10239004e00985530bd6506c1da88a304ea4e3200dc4231da9004e2f588a30036004c885843d002e0236158803a803702342f588a32212032c0e5801b0075032e0a2808da59217ac451910907fe023406590f5090a135a065c08d259217ac451910928360ffc3e990f50afa0f8a046d2c90076046c2f588a322120ffc09d82e5096a118c1de85910859006e00992c907fe46842f588a30a060ac415a827b067a0d7c3bb4013a5920ffc2f5941b0026006c2a981608077001404685eb00760ef41ea403d83aa1f3a01dc5530bd603ec01e88a300760d841af8f010b62164c96493bd01961dc49b282c902fa073c1248482819717ac07d803d114600ec1b0835f277a032c27c827702fa04fa065c0fb007a00ec1af801f0036032c07b403b81f64b241a0803b08121014167403b807a03ec8ee80050bd64b242d8859306820b24374923927320c1c24c85a3002a03fc01d840316121ffc56d42c9806e063c428420d8d76083207dc5530bd6228c00b803d000a4ef42d8923925b603ec04685eb0eb6249c3238b3701d502362f5808c81970924066403d8bd600f4046c321000900f6176803d075e00142f58015077a03142da83e10d3e4bcc7448d051cca0d0c75d403d877e001601e801725920f8404683af0592001401080ca8593023400b92c907c200f40a283af006a0012155c03d0253005c062408d811a121c01e92c902520f8400b82e3000b031400a895725e63a247628ecb1a0a0014732408d807a04a400b82ab0daa11d42a9857305920dac2c9808d105a0b5e34782e28557154c2b982c9055502362f588a3002e00f416b8249018a17ac046855325b600f42d1838315e22a148bb8f371592207c57642d78aa615cc155c36b0bd64b6c48a846e807b00f415542c98bd6228a149c95f02b500f6851803c82fb17ac96d941b037a0b2440383610c5500f601e814521ea461c0968437084a15f408c864b0682)) (q (ReplayFast.packedGroup 6 0x136424c81e280d303340348097071e4f240a780e50752026c0ee811d00fa129c584407d871e008405680fd00fa0b1208ed3c9071e020c113821f033e44fc26c850315a6451c3dc8b1081cb01a41c780cd2792053c0ec86cd012e004c584811d228e1ea48ec85b9151a039457f828123ea46641e180830332079a072c39d248645e458683931622126c21981a8819b025c06684d901ca0d440af8636823b039426c809701f90396034838f029e200a066cf37071e01a62d38069019a23e479b40cd80d2169c16c84f3019a02840ed865a819b025c03482d9019a126434d82b703c64be421f80e503060b0a072c11d0a7e149a066c4f30b4e4e949ed87af0b7e06e2034c5a70d36025c00981311f8a0c9418c80a103420adc1ca815d035a40cc0d189a5013603341a884af28f201a4281842106f60e643d181d3086603920d6d2f9035904c634d809702620adc1c180cd0386129c1cc41c38b4e505a066c4d9019a08ea0dcc76106ce0d6c17841a38d3604c416882b68343053c04b89190026025c2d38fc50d9a076431886892076451c8ec8249273504c60a780970b4e004c7e2832501420c6404d8f3709b2137c1a8813102be2b3a0ccc50302be095c0cf414f829e28740cc84ef0455066650e86cd03b2451c8b691d90672214a0a7c08b234a0664588814f09c2028499a82ec833306e48d2808b0d9a025c1e6819915a646842f294c109b206848b181a303ee214a0ccd1a5062e06648b141b9a34a022c3668aff016a483c0ccc4f11611025e183809702d6066434d838f067e458c26c880309c22c448b985e515fe0f0c42441ad934a12a41cc4199812e0b8405c82e482af13c40cd409783320b84106836b05ca0c1c19983210cea0a3c11486c302ae025c124830f037206b426f83c9247d06e6170917d03361ca424289a4833306e41c781b90d9a055c04b820d06be0c1c00981c306662b4c1248a8d0b7e02cc11991ad23b208b458880830a362bdc0af84d9079a095c0cc41c3943a06e60ab8097060e169c81181b922da13640e18a19067e45cc40141c3841a0ccc18381b9242a070c1048acc8387092410641b982ae0c1c2d3820d056e0ccc1ca86750fde0e620abc20d03b20b8415b8333071e0b9c1248366812f0834183809705c20c2c15b85bd06660e3c1ca86750dc613bc1cc409783b2055c04b836b142a16f40dc84d90fda28720dcc36b143a0cfc2d381cd0bc9025e18382f3012e2bfc90a8af8812f0bcc366820d066607641b080130b7a02d411681c30106025c57b83a515964ccc8a98cc90cea1efc24c86a106fa18e40dc409782be140c04b425789a2095c20a41c385e6083419981d903862b4c8d682ec85e70834199830706420c3417282f309de066a179c6c3016a19d40ec851b241e437c3d1821f21a24704124830e82af0764106830705e6079c190830d035a0b9433a8157016a1b0c93184df20461e8c907821f245d079e1aa8aff03ce2bea1aac3550d9a07643d586370a350d562de86cd22e90ce612489f885e70c1c199836b143220c450e420d860e028436892330ebe1eac37a82f3067242ac106835706aa53340e9872115f50d5e05090ab09b248cc3af87890bca0f0c1ab84f10732022c1d04357856e0dac8af8a14841b0c1c05082f321561364919875f0f560ce41ab917304190df64d284a900d90d5e05086d106aa53342788b028693049c1b5932103590bce18380a124661d7c3d5821709321632178c249014103963c8879901c90bb61248a8c85cf45dc1ca42bb9b6637bc6be8de91b9633b414b86d2834b1e6c229801482272e64111811301722922089c2ed05e2027c1118b9902261cec3d487bf034a2a7c3d2878309e60aec5c1842b07860fda15dc2ed05e2027c5cc81130e761ea43df82e705750bc65cc822305da2e2c27791470f521efc17885bd26650bc611182ed17322e2c27791470f4a1f1c2818b8322e60df45a1419d8b7e183203fc37700fe0f3c1f794a11d390266129808b0499025e04d94c280e7056c0398099012e0cf41a083e505e609c40b9819c82e3066c5e883570645045e0b8800081831aac06086e881ab08c40ad400182ca1b341a480d514b2206c000881d16e5000600080d5103629641a48165236e4be206ac34903b20594178849927161b3408b91d901a9045e00082f10056126442a811685e30bc410b881a85e30d240ec816521ca1ea42dc87a50e06085c0a2861314b100065d985c5069205945d993950f5e1d8400090a70a6d00061a48165195e2a94124800084570bc411543b585e2125201fc2f1007d049e1788126852b0bc414a40e185e203820cdc2f103350eb61788426872f0bc41cb425b85e2096a169c2f105a5017e178805e812f0bc404b43a985e215e21d2c2f1102d0e86178846a873f0bc422741c785e2071a1c6c2f10df50e2617890fe87030bc45a440c985e203221bac2f1277d0dce178906486d70bc450d436585e20dd2190c2f115a10c6e1788a3486230bc45af430f85e22a22186c2f115f90bfe178830e85fb0bc418642e185e20b82136c2f104d90bb61788b9485d30bc455b424d85e20932125c2f1049509161788244847b0bc411e42e585e22c52164c2f117d10aae1788a0484eb0bc4513426f85e229d212ac2f114fd094e1788a7c846b0bc45e2422985e22bd20f6c2f117d5) (ReplayFast.packedGroup 6 0x9c36a803f0cca0dfc03b807a807f009c36a8475105a00fc00482490b3e0b5a070c331004900fe02b835f007e009a06bc05706be009c01f8017004e521402b806f004e02b47d3833106be1b5400480130392038407881c50d221e740d3884504922f9c1ba86bb0852100406b40f180ae0d7c09f405781e2023c0138009002e4be40408107105a056c02080f308e6116c308805710ee0b8a078c0f1011d03b600980ec81e3005c0fd808081db043405182271d6d039e11f8057058d01860098d92804f039c0308027002e4514040402780c2086c013815b06821e4c00b811f10ee1cac1da406181ce03c410d802702b6002400980170d0e04741a0833d0f26018415182ef12be091c00a83d11b26141c4a584690d760f6c1f08f6f01d901861a0815b00260ac4244813d02361f440308193028d04760098081091204f449f823f078e073c108816702d2041e1568e830049039e0a2800910ee0b8c013815b028a002443b821b002620a49bd822500160b1c07385f081e350a40a2812f0256101c00440ed857e4daa02bc1870bc6015c25c40e78c360f5c4af885e810704e41d392950032319c09a40638f3a01ba02fc0131d4a36dc1128fb6804f0924004802700be018c128869b0519018e02f8009004e018c36681d923b21f4428d4063804e281c34d8aba80bf0024041802701ce026c065805f152a2aec18c92150701017e05986cd0406018c02f40e785b60a348bb809b06e2032e06685aa8107020c004802701360b3c2d584d901960b6c146856906e1032e04182c5059e13641838009004e032c657916d1575032e1628337004a026c2d584990b06032a013c24d05d207640598027036a032408382350136018c04182c5059e16ac183833709b2140c5ae8381273a129c90940638bae483c24c84d902fa0aca013c24d04a602e40da400981e203b4013815b0462045c0b58013002e026c069806f0102009419a80630012348c7788e231f5601340dd87231f461c4c07392b6801303b40b580f1022e005c04d801301a60094040833500c6009c0ad82310012355c786804d24d6147c1fa400981da05ac08b80170136004c069802501020cd4031806f001233dc0dd86031a9900262a7801324d60024704406380de004c0698d091cd2380476f804d00c611543018ed081f7139c0a540278daa009c7d38117004a004ca42809b01a64aac0bd40f780de19643b940ed81e203ec07b824925f2045c07640fd82b221ba076c30709b20594000825f0d8216fc2ee87bb0f8e494c076833101fa0092076c0ed000103f630e817e81ef03c42bd8017002603dc04081170e960474a578f831d563bdc7ea8d2905263edc14b827f058e4bcc1f98dbc81ef03c407d8341022e03f42bd94af060e0474149861b01ee143208ec00102ca1a6c0e340fd82b6005c037833d0e5609c4207880481a7063474f80d31f5503ee00b8001022e004c34b8f0520763e745148ec881e32e9c16f8165022e00042778f3681db05948bb869b1459039655d8a8116c632a414640df83e2051a051c1411b6d023e00988a080df0ac41f68024807702b400dc09b09164154020827d013612241dd80f1014601bc03a80e30552079427f80e5003614b4885803a8037026c244804101e2028c03a80e3055201bc1dd80e503ca13fc13e801b0d461abc157803b8722092403781e509fe004c35d83e107b60334870803b0ed203f201dc09d04d200ec1cf82011cf500ee07682688037026c244804101e2028c03a80e3055201bc1dd80e503ca13fc151830700261aec1f083db07f609f40808083011e00ec3538249072212fc34090e1075e006c20c816109b210c407d896309d605dc38287070f1e1c9c07e822f01be11747358d0b009a0f7a06fc46d1152398c68180df1d0903f6979876725e649ac22540fb84d22404076c19b049e02940ce8314803716ec28481f108760a240a88123088a006c32b8396811f026c02080a300ea01bc1dd81e500261aec1ed83e901f6023a072c0130d7a15ec41688f10b420ec2071c0410136028c03a806f002603c41dd83db03ca13fc1b1816f0d4603ec209865081af11940bf40cd81421b540388331004a0ccc43a948503ca00fc066848902fe06cc00b80ed07f6035c13b9109103e142423240d7804a209c3038300819b0fec1898461077603c4051830502c64fcc1e240a180e20cc4050833307f6424a050c07101420cc4056c6e90049028603883310c6101c6038815d004e1a8c18180e300e209240ae80270d460c0c9808919182e0202047c391081901c604b82c1058e01c40478302812f005c040408f8d4652f2040c29b056a009203eca0900d332bc12a402b8ff2126c0cd4025804a0284034802b06d6055c396402b80d201f401280a1012e05ac01589a50102059425581ef052a0b4c5dc817c805700ac0f9886901f901f601280a100d20b8404b822901ae0dac03e89a500560b940f9816c80fb077404d865500fa1ebc3b090a70eee0b4a040c1dd0136028434e8777071a0b4c0f7402580d20b84124830f016602b44d280250452023c443808d071a04cc0b24025815a2694124806905c2076404b81e505ca0094272819a804b009404082c4804b1e9438187a305c20c3c059836b024e0cbc27b80c3069205dc19084db004902b604b92f880fb1b240ec851b272a))) (q (q (ReplayFast.packedGroup 6 0x1a540ad404f805e21dc374404b85de029a022c655001100de01b8950807f00fc04d87f30016009402284b1252901161c48017252a04e4060403f807e0114012804b009e005c05f404f8096002c027838917ee4d92027c03f008a0094a42905b0179012e04d8759001607ec00980030012195400b8687041e4e7c06c403f804a110c09440298006056a00ec3af03ca0d8c12482150d4e00fc025809b003604ec08a811b096a013c43b847f00260794014801d0a1a014c20884ff01de01e200ec01d075a0524036802f10d9014e00985090a1a13342084029874600a2027c3af042a012c25a813b03ca0d8c3528249288200bc09c8687020e1a2c14f404b875e1a5201fc0250c62254201bc0f50dd100760098416801700dc005809b03ba1ddc259803f075e005c03780f7077e116413e81810152050a005c037007e216419e801d002e0204244800a807f00dc0ad85750afa005c25784b30026065c01f804b009e04740408207091224fa027c017006e056c1de803f018e004c1a082910f2603ac6c9846303661602025c15b037a04ec040806f0e560d041388173026d00fe04d8081066a02b201bc1e5007e12bc00f805306c2012c2848167009e04ec2cc8037103e107c11f82af172100de027801f007e012c28683e100a60cc49678361019a004c1d780cf006e0494142826521c24bf2027c03f00a60cc4967802506c20334027404b807e014c19892cf004a0d84066804b009f0fb401280cf009d012e01f805306620d8406684af003e004c02580cf119e037a025c03f00a60cc49678361096612bc89580570b32012c03b87b32279012e198804b0049015e198802505ea012a029c03f019a023a027c01301b20de414c886e8097004c037801b01f9010e0ea808b016605dc380870301861e94a318310807f12bc00f84990966032401f804304aa09140cd81d701160c5c2984043895e12cc01f80c9075e1264021804b07360a340fe836d064605d431d8317029a1e9ca6f91310f2a021c048810102064d5ca3c812100a211f402e8d2880971264657808b004206ac05a804f247a09a40258a96809f05c45a8804b862e537a021c01f09320924019403f803e126401c85a7007e010c518832722ee07641349511247a29a2021c5a709de010c0ec921505d61854575404389de098c12882210cea0c6430a863b01d100fe2d3832f03aa469422b87cf063a18541b84039833600d43fc87a50f8e02e4126806506c900d618d825304da19d418c8728806701f407c402d84c632bc4fe402799a6167ca5f401f8492007c0138013127e078404d8094804f0cdc199802706c207844308025002e02aa013c027066e009400f801310de036414c809b06f1009e19b8032803f006c00b83870075007624c801f01160074a08831e803b056c001801f011612cc00e84af012612640168027085605d489b83c30f46027c3cc9179035d00b689b8238804f022c0ba91370f520bf41a787bf00a5007e24c807b0d52056c00183af09320214044801f2822062c421884729061b3425984af0f4e007452187950c7610d401391af04b228fc2ea8110804f1b7c025804f160d007ea088a40803b126404c94111492088c089810a8007007401380090026005c001800d81b221bc32b8f48800700740018877004e0034009937b10520066112800a8007000c00486550d0e005c1c48027001a01bc17782110022006400f827b0272135200ec003001219543438017003a186c99582ef00dd007600b80030012195400e804307220dcc2398025031e1ba200ec95f004e003400e8247037e06dc40a82e2803b257c0018027001a090c1718c87016e0e9a001c0270012004c00b80030d7e189c32b868c800700240068027005a08fc00b8081020e19541c4800301ce00749b2839105c500b600b80130fd6141a013c027005a00d400b81fb056900d601680270012195421780170d0e18840168027006a005c21786bb07c20f6c13e859d001a257c8388015030a0af49b54035804e06240168335085e002432a8389002e244432c8062805b009c0fd80170159009e0308027004a005c00486550d0e0e2411f802d018a090417787e5042100b6012848d1d0600b40404027804e023a016c2f90b31009e03080090caa1a1c11f884d0b32002432a8687002e0e24006806f02f20844008801f04f6020ca3d802380264dac00582252709003612480090caa008c08b80131f39002601f8057004e127c13e803f004e056c11880570026005c004800d048200d4037819101ae43840164035a90a0a8c17d850f02890036030947d0029002601f8017001a009ca42815b0012004c1bb90e1006a0ac40a2866d0cca12c406883a7087a03c41d9894b0a0e0f440359004806b005c009837721c200fc13e802702b608c402b82a301ae026c0308039048200d47cc8743021207a438b8745021a31b478482251b1504360098f79044a369a084ce6704260134086403588ee0cf2006c27d007e009c0ad823100ae00240098499001a186412380170ae6085c0a28035141a1acc870802d076e0702016c02d00260e2c084811f03d21c5c3a28c6d1b0e089477e411f9a06398c02682b9021b19f40fc410980263d9c6d182251d0903c6009810881af0f5c217882d0bd101eea08828a807f00fc06b801b00c100fe00b80d700ae) (ReplayFast.packedGroup 6 0x47cc228803c8083008c01b802f003200c4002827d001e005c08390e1085e07a4389871d0082519c1a5900b06863dd201cc023006e00bc1f080190062001413e800f002e041c870842f03d209843898733007242dc641834b0f5a119c7ba8267007900e6018800504fa00dc0118019005e005c87081e90e261ccc38e800f020e10bc13083e1008200e4143883d19f20f9c1f883b304ce400c165805b201d00be00c8031000a09f40078037005e005c87081e90e321c5c3b5874500864d4400c882880873e3c7b38efd1ff2400415c82a6805f00dc021800f0046006401790e10062001413e81e90e261c643b5804480933d9c8008efd04ce3fca022c733005e3e74782801520763dd4133854d205a015481b4043806e0064018800504fa003c01790e103d21c4c38c871d0ed601049c2935080833e3c7b38fdb06de3bf201ccd8d1b9636a46d983431ba1006600b803907c2006401b8031000a09f4a1f87190ed6008c00781070902004401b8014807300e401b80408073006401b8045002e00e41188031000a09f4a1f87130e3a003c00a83b71f323c0c0218f728073003c08383af000a056c12d8361066200e40878540808b00dc17180198046003c0178107085e0062021c04d057207e2020c00504fa4bcc00a403f8cae31b201cc015076e2582011c00f002e01ba008cc83070a241a002c025004600fc00280390036004201cc025001e3d6c012820b0045004600b80108047003c2714011801e054c11280fa801f00dc00880250026005c0078043010201042214011801e005c13e801100060ebc00580230026085c02c40238026012435f81df0d190046011809b0021008e00880f3001e00e482d8045004a00fc13b8273000a008c29a853b0a5a056c11b83fd00e205541d7868d112a189a024c0ed00bd011613e80110072416c007815b01c64be400990e1003a12f4935858e8073004400780170072009401f800502b6006c021c68d052e189a01cc00f002e541c029815a80470a745e58fb88023025c007c023009e003c12480110cbe001c1c4401180460a8c022400f80460a8c2218011007203743ba8017009e00fc01280ff001e0654054886e80730a8c17783b90421003e01c813900460a8c221800f007e0a4c1a34039809e008c151803f07124b74177815b122a473c8c34023828a00bc0a28013004600e400a803b019a002c004801f0caa1aec1fd838907c252a413c403b801600a201cc015004600e40668043007609f419b82a50579010e3018180807302b413e8023002a00e415e818511a6060201cc15b07c211241ac807518fa0d1440240238026005401183af001600e4021835d0e4a034c11284411b05008e01187250026388c06982a1044a36d2021c03923e5008e0a280130046005497991f300861eb2011c0250052000c6c9833106be09ac0114043a16e528c0d240398bfe08943a6402782d6022c013800b00ba00dc1e080350026002c01b8017057615f42c283af02b600e40cb919306820cf4102827d040e0f4c02481950085017600583af002600dc00b857d00b2051435d801b00820f5c1dd807500e5016687086bb07c20204163863311324bf410e4043815224b201cc68d0d7e1f6c25e803704fe028a01ac249000d00ae1248020804f022c0e88003004247442dc87a90166002404691cd0001001e2c28133004201640058145042e04040038027033613c40158039048a075c18b8042805712a424d82c8804f0954006c0350335001e02c800b028a006c85182170266004c003825304de09d42518f9905aa009419886be800f01640058145002e006c851813300260ebc00381b5048a07b40f5808b09463e646f48deb1b1633ac16a854724d635e2003c00b028a040410b813300260cbc27b800701320b240bb87030f4a00aa003c4f7065e07540058145002e006c080891503ca212c8518133000e0bfc12584a30b963e643d282d50e060094a0c8331004e06c2003c4f7065e002c01080b3011605dc01b8701068e003486881ff0b3e45a4003405980b2008402e813300260ebc00585a7002e01847cc8f091aa24134026926d1dad018618a800b042e4694052405d8d9a04cc009800b042e428c02e806103b247648a380630a2a2f92031c4a309522f62030c1fd09460a3202ec0cd195e014435f405980ba008409980590026002c10b90a300c203942518caf00a2019a030ca79195207f202ccb6306da01645ad405d80ba04cc00582170d3628dc51984a3005901768bb80218042056a02bc09b019500f6009902c8043008400485850079008632a802080a70794895812d230e1a941b1833f054604fa027c6550b0a002201ec03d1575008601e82690042014c5044021809e00f40e584a929061ea42dc87a50e062224446808b09e21724010830922c6041408180af01620c1c00e86de809f0d4c01ec013009e08f416d85a702b6015c01e805d003e0cdc7e683190756028435f405d847a1a6c1b4403d809e0b6c0ad8057047a169c00980250c2e0cac02e803d06d1017600f93c680af12ac251832d02660b72027c04f02b6014e00f8216809f02e450382ab03b209a430a84ef0b4e0baa025d479008b00fc8514037808a0efc0098377028a005c07a8037004a0e44450404590ee051401788770aae020403780452772012c0278025100a)) (q (ReplayFast.packedGroup 5 0x600480030016005400080bb01f1005600a800480330064002801f0932002400180010176008200cc009000e0cac30b85a7088e001400f80158012002c00382d500961a6c12e400b8016003601a80048017003400a800b004e085c12a400b802a002400580178956000200ac009001e0594255800d000e002430b8017005d003e00380090c2e169c0098282801b001400f84990006009c03480050932007c0138009000e00340ec8801009609d2006c499001732bc0014007800a004c0158037002e002c0068015000e00242558116801b003c005c005002600ac24c801f0016002432a8687001a006c070801906ca0914166826c803700140f28097003604ec02e893e8033001432a80e100a601442b5869b0059003600280090caa00ac0138069195e059400e80e10019004600c80390b4e08041b240058026004406a803b006e005c10b90e1028a2454014857d0b0a0014011812d11ea018402480ea8047013c013883900b10046009803b028a00dc00b90e1005200142ba857d0046011410b90f501aa065c0088047067a44ac1f2804905ee02a402683d90ea2016a008c03b042e43d40088859004a012402a8462804716140144015807a0064011804104fe0052002c3af1a4600fc0218031000a4bf2010c2310065000e0018020800f08c4003402d846200b2025c27d00950016002807e80c309f408c402588e2009202fc23101b50176118868a80b7001404e405984fa20da02ad0ed0049013e13e834c809b09040104049840e0082023c2a30049011608a80248087001474a4041800a3ada01fc0051d3d00f60028e688073001473d4031800a397a017c0051db1008e0028d088033001476b4015800a3b7a008c0051d49003e76280058022005c002800f020e12040374011806e0f8400880170029004600b8005001e041c217806e800b004c01b8c290022348c002827d001e005c87081e90e261c5c38e8745004600bc6868d1b1a7600641de803f1a6900be01183af006e0044002827d216a4bca011c023006e30a4002827d002e43840f487190ed61c4c3998011216a003c03780371852004469182191a1e352468e801504ce15346a080551a890056008800504fa00546a480471a85008e01b8c29000a09f400b90e103d21c4c38e80111a46003c6878d3d06de347200cc0111a46003c6868d1b06de34ba008c013002e00bc1f0802303ea00c4002827d006e43840f487190ed600e40178011007200dc00c8031000a09f487081e90e2e1d140078042807300dc01783e10032008c018800504fa003c01c8041002e041c870842f03d21c4c85b8c830f5a519c39984670092) (ReplayFast.packedGroup 2 0x6800500020594004800b000e12ac00780031f31003e002800900020594255800b000e007c136800f1bae0912007c005000e0004005800900070b54025824a8003006400480011f32003c00b4001800a006400486550006002c009800705aa0854000809b248a015c2c1832900be014419d84a50021))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28239 : (runProg 6 (evenMask 217) (s28239,get4 s28239 0) p28239).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h22 h40 h48 h76 h84 h86 h88 h104 h106 h116 h126
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u88 (R u84 Z1003 84) 88) 116)
  have u82 := (R u116 (R u88 (R u84 Z1009 84) 88) 116)
  have u92 := (R u116 (R u88 (R u84 Z1014 84) 88) 116)
  have u68 := (R u116 (R u88 (R u84 Z1015 84) 88) 116)
  have u24 := (R u88 Z1182 88)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s28239 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3978,Z7768,(R u1 Z3 1)⟩,⟨(R u22 Z1025 22),Z5093,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1959,(R Z6028 u68 68),Z1959,Z1959⟩,⟨(R u113 Z2953 113),(R Z7051 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z244,Z4358,Z244,Z244⟩,⟨Z1290,(R Z5192 u126 126),Z1290,Z1290⟩,⟨Z2218,(R Z6452 u92 92),Z2218,Z2218⟩,⟨(R u127 Z3166 127),(R (R Z7215 u82 82) u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z459,Z4548,Z459,Z459⟩,⟨Z1496,(R Z5566 u106 106),Z1496,Z1496⟩,⟨Z2373,(R (R Z6753 u68 68) u82 82),Z2373,Z2373⟩,⟨Z3451,(R Z7368 u83 83),Z3451,Z3451⟩⟩,⟨⟨Z705,Z4799,Z705,Z705⟩,⟨Z1734,(R Z5725 u106 106),Z1734,Z1734⟩,⟨(R u116 (R u84 Z2691 84) 116),(R Z6917 u83 83),(R u116 (R u84 Z2691 84) 116),(R u116 (R u84 Z2691 84) 116)⟩,⟨Z3670,(R (R (R Z7636 u40 40) u92 92) u104 104),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4026,Z7811,(R u65 Z29 65)⟩,⟨(R u22 Z1093 22),Z5117,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R (R Z2001 u40 40) u47 47),(R Z6104 u82 82),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨Z2988,(R Z7108 u92 92),Z2988,Z2988⟩⟩,⟨⟨Z291,Z4402,Z291,Z291⟩,⟨Z1308,(R Z5466 u106 106),Z1308,Z1308⟩,⟨(R u48 Z2247 48),Z6546,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R (R Z7237 u82 82) u92 92),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨Z512,(R Z4622 u106 106),Z512,Z512⟩,⟨Z1513,Z5605,Z1513,Z1513⟩,⟨(R u49 Z2511 49),(R Z6817 u68 68),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3505,(R (R (R Z7427 u40 40) u92 92) u104 104),Z3505,Z3505⟩⟩,⟨⟨Z723,Z4821,Z723,Z723⟩,⟨Z1800,(R Z5760 u126 126),Z1800,Z1800⟩,⟨Z2750,Z6960,Z2750,Z2750⟩,⟨Z3756,(R Z7673 u92 92),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4142,Z7836,(R u65 Z66 65)⟩,⟨(R u88 Z1159 88),(R Z5141 u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2135,(R Z6174 u82 82),Z2135,Z2135⟩,⟨(R u127 Z3045 127),(R (R Z7145 u40 40) u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4458,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1356,Z5511,Z1356,Z1356⟩,⟨(R Z2316 u47 47),Z6624,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u63 Z3266 63),(R Z7267 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u76 (R Z613 u68 68) 76),(R Z4668 u106 106),(R u76 (R Z613 u68 68) 76),(R u76 (R Z613 u68 68) 76)⟩,⟨(R (R Z1552 u86 86) u126 126),Z5660,(R (R Z1552 u86 86) u126 126),(R (R Z1552 u86 86) u126 126)⟩,⟨(R u113 Z2537 113),(R (R (R Z6863 u40 40) u68 68) u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3581,(R (R Z7470 u40 40) u104 104),Z3581,Z3581⟩⟩,⟨⟨(R u79 Z749 79),Z4849,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1866 u68 68) u104 104),Z5805,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u63 Z2820 63),Z6993,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3830,(R (R Z7713 u40 40) u104 104),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4318,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1239,Z5160,Z1239,Z1239⟩,⟨Z2152,Z6298,Z2152,Z2152⟩,⟨(R u116 Z3099 116),(R (R Z7177 u82 82) u83 83),(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z4508,(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1447,Z5539,Z1447,Z1447⟩,⟨(R u48 Z2352 48),(R (R Z6714 u68 68) u82 82),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3320,(R Z7294 u83 83),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z657 79),(R Z4726 u126 126),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u88 Z1647 88),(R Z5706 u126 126),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2610 49),Z6895,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3619,Z7586,Z3619,Z3619⟩⟩,⟨⟨(R u79 Z787 79),(R Z4884 u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1924,(R Z5850 u106 106),Z1924,Z1924⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7021 u40 40) u104 104),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3874,Z7744,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3994,(R (R Z7778 u40 40) u104 104),(R u1 Z9 1)⟩,⟨Z1065,(R Z5101 u126 126),Z1065,Z1065⟩,⟨Z1969,Z6050,Z1969,Z1969⟩,⟨Z2961,(R Z7066 u83 83),Z2961,Z2961⟩⟩,⟨⟨(R u22 Z259 22),(R Z4365 u126 126),(R u22 Z259 22),(R u22 Z259 22)⟩,⟨Z1295,Z5428,Z1295,Z1295⟩,⟨Z2229,(R Z6486 u92 92),Z2229,Z2229⟩,⟨Z3197,(R (R (R Z7220 u40 40) u82 82) u104 104),Z3197,Z3197⟩⟩,⟨⟨(R Z480 u12 12),(R Z4564 u106 106),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1501,(R (R Z5571 u106 106) u126 126),Z1501,Z1501⟩,⟨(R (R (R Z2397 u106 106) u112 112) u126 126),(R (R Z6762 u68 68) u82 82),(R (R (R Z2397 u106 106) u112 112) u126 126),(R (R (R Z2397 u106 106) u112 112) u126 126)⟩,⟨Z3456,(R Z7390 u83 83),Z3456,Z3456⟩⟩,⟨⟨Z711,Z4807,Z711,Z711⟩,⟨Z1751,(R Z5735 u106 106),Z1751,Z1751⟩,⟨(R u49 Z2706 49),(R (R (R Z6925 u40 40) u83 83) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3686,(R Z7646 u92 92),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4040,(R (R Z7818 u40 40) u104 104),(R u65 Z34 65)⟩,⟨(R (R u22 Z1097 22) u24 24),Z5125,(R (R u22 Z1097 22) u24 24),(R (R u22 Z1097 22) u24 24)⟩,⟨(R Z2025 u104 104),(R Z6122 u92 92),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2995,(R Z7117 u92 92),Z2995,Z2995⟩⟩,⟨⟨(R Z298 u86 86),(R Z4420 u126 126),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1333,(R Z5480 u126 126),Z1333,Z1333⟩,⟨(R u48 Z2254 48),Z6554,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u127 Z3251 127),(R Z7244 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4638,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u22 Z1517 22),Z5615,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u113 Z2525 113),(R (R (R Z6832 u40 40) u68 68) u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3536,(R (R Z7437 u40 40) u104 104),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z731 15),Z4827,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1814,(R (R Z5773 u106 106) u126 126),Z1814,Z1814⟩,⟨(R u22 Z2769 22),Z6969,(R u22 Z2769 22),(R u22 Z2769 22)⟩,⟨Z3761,(R Z7684 u92 92),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z88,Z4148,Z7844,Z88⟩,⟨(R u88 (R u84 Z1213 84) 88),Z5146,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2140,(R (R Z6186 u82 82) u92 92),Z2140,Z2140⟩,⟨(R u127 Z3056 127),(R (R Z7156 u40 40) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4472,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1383,Z5522,Z1383,Z1383⟩,⟨Z2326,(R (R Z6645 u40 40) u104 104),Z2326,Z2326⟩,⟨(R u63 (R u48 Z3270 48) 63),(R (R (R Z7276 u40 40) u82 82) u104 104),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u92 92),Z4684,(R (R u76 (R Z617 u68 68) 76) u92 92),(R (R u76 (R Z617 u68 68) 76) u92 92)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5671 u126 126),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2547 49),(R (R (R Z6868 u40 40) u68 68) u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3589,Z7481,Z3589,Z3589⟩⟩,⟨⟨(R u79 Z753 79),Z4853,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1894,(R Z5816 u126 126),Z1894,Z1894⟩,⟨(R u127 Z2837 127),Z6997,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3848,Z7722,Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4326,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1260,(R Z5165 u106 106),Z1260,Z1260⟩,⟨Z2156,Z6342,Z2156,Z2156⟩,⟨Z3109,(R (R Z7186 u82 82) u83 83),Z3109,Z3109⟩⟩,⟨⟨(R u1 Z415 1),Z4515,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1468,(R Z5544 u106 106),Z1468,Z1468⟩,⟨Z2356,(R (R (R Z6724 u40 40) u68 68) u104 104),Z2356,Z2356⟩,⟨Z3351,(R Z7305 u83 83),Z3351,Z3351⟩⟩,⟨⟨Z669,Z4753,Z669,Z669⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5710 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2632 113),(R (R Z6901 u82 82) u83 83),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3637,Z7596,Z3637,Z3637⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4891,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1932,Z5860,Z1932,Z1932⟩,⟨(R u116 (R u88 Z2892 88) 116),Z7029,(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩,⟨Z3878,(R (R Z7750 u40 40) u104 104),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4008,Z7792,(R u65 Z20 65)⟩,⟨(R Z1074 u86 86),Z5105,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z1973 u104 104),Z6064,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2971,Z7080,Z2971,Z2971⟩⟩,⟨⟨(R u22 Z264 22),Z4372,(R u22 Z264 22),(R u22 Z264 22)⟩,⟨Z1299,Z5438,Z1299,Z1299⟩,⟨Z2237,Z6494,Z2237,Z2237⟩,⟨Z3201,(R Z7226 u82 82),Z3201,Z3201⟩⟩,⟨⟨(R Z485 u12 12),Z4584,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u22 Z1505 22),(R Z5580 u126 126),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6781 u68 68) u92 92),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3465,Z7412,Z3465,Z3465⟩⟩,⟨⟨Z715,Z4813,Z715,Z715⟩,⟨(R Z1763 u106 106),Z5744,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2731 113),Z6935,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3716,(R Z7651 u92 92),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4046 u126 126),(R (R Z7823 u40 40) u104 104),(R u1 Z38 1)⟩,⟨Z1129,(R Z5131 u106 106),Z1129,Z1129⟩,⟨Z2083,Z6138,Z2083,Z2083⟩,⟨(R (R Z3014 u106 106) u126 126),(R (R Z7130 u40 40) u104 104),(R (R Z3014 u106 106) u126 126),(R (R Z3014 u106 106) u126 126)⟩⟩,⟨⟨(R u15 Z305 15),Z4428,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R (R Z1338 u82 82) u92 92),(R Z5491 u106 106),(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨(R u76 Z2278 76),Z6568,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u127 Z3255 127),(R Z7251 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4648 u126 126),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1527,(R Z5635 u106 106),Z1527,Z1527⟩,⟨(R u113 Z2529 113),(R (R (R Z6841 u40 40) u68 68) u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3543,Z7442,Z3543,Z3543⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4835,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1820,(R Z5787 u126 126),Z1820,Z1820⟩,⟨(R (R Z2801 u86 86) u126 126),(R (R (R Z6975 u40 40) u92 92) u104 104),(R (R Z2801 u86 86) u126 126),(R (R Z2801 u86 86) u126 126)⟩,⟨Z3765,Z7691,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4164 u106 106),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1218 88),(R Z5150 u106 106),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2144,(R Z6204 u82 82),Z2144,Z2144⟩,⟨(R u127 Z3063 127),Z7162,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z374 u24 24),Z4484,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R (R Z1392 u83 83) u92 92),Z5529,(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨Z2343,(R (R Z6652 u40 40) u104 104),Z2343,Z2343⟩,⟨(R u63 (R u48 Z3274 48) 63),(R Z7281 u82 82),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4698,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5686 u126 126),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2551 49),(R Z6876 u68 68),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3595,(R Z7567 u92 92),Z3595,Z3595⟩⟩,⟨⟨(R u15 Z760 15),(R Z4858 u126 126),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1905,(R (R Z5822 u106 106) u126 126),Z1905,Z1905⟩,⟨(R u127 Z2849 127),Z7007,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3859,Z7728,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4336,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1268,(R Z5176 u106 106),Z1268,Z1268⟩,⟨Z2191,(R Z6404 u92 92),Z2191,Z2191⟩,⟨Z3124,(R Z7191 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z437 65),Z4524,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1479,(R Z5550 u126 126),Z1479,Z1479⟩,⟨(R u48 Z2361 48),(R Z6735 u68 68),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3392,(R (R Z7341 u83 83) u92 92),Z3392,Z3392⟩⟩,⟨⟨Z693,Z4757,Z693,Z693⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5715,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u116 (R u84 Z2680 84) 116),(R Z6906 u82 82),(R u116 (R u84 Z2680 84) 116),(R u116 (R u84 Z2680 84) 116)⟩,⟨Z3644,(R (R Z7612 u40 40) u104 104),Z3644,Z3644⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4897 u126 126),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1942,(R Z5872 u126 126),Z1942,Z1942⟩,⟨(R u49 Z2920 49),(R Z7038 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3882,Z7755,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4018,(R (R Z7798 u40 40) u104 104),(R u65 Z24 65)⟩,⟨(R u22 Z1083 22),Z5110,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z1977,Z6080,Z1977,Z1977⟩,⟨Z2979,(R (R Z7100 u40 40) u104 104),Z2979,Z2979⟩⟩,⟨⟨Z282,Z4388,Z282,Z282⟩,⟨Z1304,Z5454,Z1304,Z1304⟩,⟨Z2242,Z6532,Z2242,Z2242⟩,⟨(R u63 Z3237 63),(R (R (R (R Z7231 u40 40) u82 82) u92 92) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u76 Z497 76),Z4610,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u22 Z1509 22),(R Z5591 u106 106),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u48 (R Z2477 u47 47) 48),(R Z6791 u68 68),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3495,Z7421,Z3495,Z3495⟩⟩,⟨⟨Z719,Z4817,Z719,Z719⟩,⟨Z1788,(R Z5752 u126 126),Z1788,Z1788⟩,⟨(R u113 Z2739 113),Z6941,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3733,(R (R (R Z7668 u40 40) u92 92) u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4132,(R (R Z7829 u40 40) u104 104),(R u1 Z42 1)⟩,⟨(R Z1151 u24 24),(R Z5137 u126 126),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2130 u106 106),Z6154,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3018,Z7135,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z320 15),(R Z4444 u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1343,(R Z5507 u126 126),Z1343,Z1343⟩,⟨Z2300,Z6584,Z2300,Z2300⟩,⟨(R u127 Z3260 127),(R Z7256 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4656 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1547 u86 86),Z5650,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u113 Z2533 113),(R Z6846 u68 68),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3561,(R (R Z7454 u40 40) u104 104),Z3561,Z3561⟩⟩,⟨⟨(R u79 Z745 79),(R Z4842 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1846,(R Z5797 u106 106),Z1846,Z1846⟩,⟨(R (R Z2805 u86 86) u126 126),(R (R Z6985 u40 40) u104 104),(R (R Z2805 u86 86) u126 126),(R (R Z2805 u86 86) u126 126)⟩,⟨Z3826,Z7696,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z4184,(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨(R u88 Z1228 88),(R Z5156 u126 126),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2148,(R Z6226 u82 82),Z2148,Z2148⟩,⟨(R Z3092 u52 52),Z7169,(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4494,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1407,Z5534,Z1407,Z1407⟩,⟨Z2348,Z6670,Z2348,Z2348⟩,⟨(R (R Z3316 u112 112) u126 126),(R Z7286 u82 82),(R (R Z3316 u112 112) u126 126),(R (R Z3316 u112 112) u126 126)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4706 u126 126),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1629,(R (R Z5692 u106 106) u126 126),Z1629,Z1629⟩,⟨(R u113 Z2572 113),(R Z6884 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3615,(R Z7577 u92 92),Z3615,Z3615⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z4867 u126 126),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1919,(R (R Z5842 u106 106) u126 126),Z1919,Z1919⟩,⟨Z2859,(R (R Z7016 u40 40) u104 104),Z2859,Z2859⟩,⟨Z3864,Z7736,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4344 u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1286,(R Z5182 u126 126),Z1286,Z1286⟩,⟨(R Z2211 u47 47),(R (R Z6422 u40 40) u104 104),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u127 Z3162 127),(R Z7196 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4534,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1490,(R Z5559 u106 106),Z1490,Z1490⟩,⟨Z2365,(R Z6747 u68 68),Z2365,Z2365⟩,⟨Z3412,(R (R (R Z7355 u40 40) u83 83) u104 104),Z3412,Z3412⟩⟩,⟨⟨Z697,Z4762,Z697,Z697⟩,⟨Z1723,Z5719,Z1723,Z1723⟩,⟨(R u116 (R u84 Z2686 84) 116),(R Z6912 u82 82),(R u116 (R u84 Z2686 84) 116),(R u116 (R u84 Z2686 84) 116)⟩,⟨Z3651,Z7625,Z3651,Z3651⟩⟩,⟨⟨(R Z938 u20 20),Z5088,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1955,(R (R (R Z6002 u40 40) u68 68) u104 104),Z1955,Z1955⟩,⟨(R u113 Z2943 113),(R Z7044 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3886,Z7761,Z3886,Z3886⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3980,Z7774,(R u1 Z5 1)⟩,⟨Z1038,(R Z5095 u106 106),Z1038,Z1038⟩,⟨Z1960,Z6030,Z1960,Z1960⟩,⟨(R u113 Z2955 113),(R Z7052 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z247,Z4360,Z247,Z247⟩,⟨Z1291,Z5420,Z1291,Z1291⟩,⟨Z2219,(R Z6454 u92 92),Z2219,Z2219⟩,⟨Z3194,(R Z7216 u82 82),Z3194,Z3194⟩⟩,⟨⟨Z466,(R Z4550 u126 126),Z466,Z466⟩,⟨Z1497,(R Z5567 u106 106),Z1497,Z1497⟩,⟨Z2383,(R (R Z6754 u68 68) u82 82),Z2383,Z2383⟩,⟨Z3452,(R (R (R Z7378 u40 40) u83 83) u104 104),Z3452,Z3452⟩⟩,⟨⟨Z706,Z4801,Z706,Z706⟩,⟨Z1735,Z5730,Z1735,Z1735⟩,⟨(R u116 (R u84 Z2692 84) 116),(R (R Z6920 u83 83) u92 92),(R u116 (R u84 Z2692 84) 116),(R u116 (R u84 Z2692 84) 116)⟩,⟨Z3672,(R Z7641 u92 92),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4030,Z7813,(R u65 Z30 65)⟩,⟨(R u22 Z1094 22),Z5118,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨(R (R Z2002 u40 40) u47 47),Z6110,(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨Z2989,(R (R (R Z7111 u40 40) u92 92) u104 104),Z2989,Z2989⟩⟩,⟨⟨(R Z294 u86 86),Z4410,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1320,Z5471,Z1320,Z1320⟩,⟨(R u48 Z2248 48),Z6548,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u127 Z3248 127),(R Z7238 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4624 u106 106),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u22 Z1514 22),Z5608,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u49 Z2515 49),(R (R (R (R Z6822 u40 40) u68 68) u92 92) u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3527,(R Z7432 u92 92),Z3527,Z3527⟩⟩,⟨⟨(R u15 Z726 15),Z4823,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1809,(R Z5768 u106 106),Z1809,Z1809⟩,⟨Z2753,Z6961,Z2753,Z2753⟩,⟨Z3758,(R Z7676 u92 92),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4145,Z7838,(R u65 Z68 65)⟩,⟨(R u88 Z1165 88),Z5142,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2137,(R Z6176 u82 82),Z2137,Z2137⟩,⟨(R u127 Z3049 127),(R (R Z7152 u40 40) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4466 u126 126),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1361,(R Z5514 u106 106),Z1361,Z1361⟩,⟨(R Z2317 u47 47),(R (R Z6630 u40 40) u104 104),(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R (R (R Z7272 u40 40) u82 82) u104 104),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R (R u76 Z614 76) u92 92),(R (R Z4670 u106 106) u126 126),(R (R u76 Z614 76) u92 92),(R (R u76 Z614 76) u92 92)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5661,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2538 113),(R (R (R Z6864 u40 40) u68 68) u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3582,(R (R Z7472 u40 40) u104 104),Z3582,Z3582⟩⟩,⟨⟨(R u79 Z750 79),Z4850,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1871,(R Z5810 u126 126),Z1871,Z1871⟩,⟨(R u63 Z2823 63),(R (R Z6994 u40 40) u104 104),(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3831,(R (R Z7714 u40 40) u104 104),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4320,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1247,Z5162,Z1247,Z1247⟩,⟨Z2153,Z6310,Z2153,Z2153⟩,⟨Z3100,(R (R Z7178 u82 82) u83 83),Z3100,Z3100⟩⟩,⟨⟨Z406,(R Z4510 u126 126),Z406,Z406⟩,⟨Z1452,Z5540,Z1452,Z1452⟩,⟨Z2353,(R Z6716 u68 68),Z2353,Z2353⟩,⟨Z3324,(R (R Z7295 u83 83) u92 92),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z658 79),(R Z4728 u126 126),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1655 u92 92),(R Z5707 u126 126),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6896,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3620,Z7587,Z3620,Z3620⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z4886 u106 106),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1929,(R (R Z5851 u106 106) u126 126),Z1929,Z1929⟩,⟨(R (R (R Z2884 u24 24) u40 40) u52 52),Z7022,(R (R (R Z2884 u24 24) u40 40) u52 52),(R (R (R Z2884 u24 24) u40 40) u52 52)⟩,⟨Z3875,Z7746,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3998,(R (R Z7780 u40 40) u104 104),(R u1 Z12 1)⟩,⟨(R Z1070 u86 86),Z5102,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1970,(R Z6054 u92 92),Z1970,Z1970⟩,⟨Z2965,(R Z7067 u83 83),Z2965,Z2965⟩⟩,⟨⟨(R u22 Z261 22),(R Z4366 u126 126),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1296,Z5429,Z1296,Z1296⟩,⟨Z2231,(R Z6488 u92 92),Z2231,Z2231⟩,⟨Z3198,(R Z7222 u82 82),Z3198,Z3198⟩⟩,⟨⟨(R Z482 u12 12),Z4568,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R u22 Z1502 22),Z5574,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R (R Z2399 u106 106) u126 126),(R (R Z6763 u68 68) u82 82),(R (R Z2399 u106 106) u126 126),(R (R Z2399 u106 106) u126 126)⟩,⟨Z3458,(R Z7394 u83 83),Z3458,Z3458⟩⟩,⟨⟨Z712,Z4810,Z712,Z712⟩,⟨(R Z1759 u106 106),(R Z5736 u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2707 49),(R Z6927 u83 83),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3703,(R Z7647 u92 92),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z35,Z4042,(R (R Z7819 u40 40) u104 104),Z35⟩,⟨(R (R u22 Z1098 22) u24 24),Z5127,(R (R u22 Z1098 22) u24 24),(R (R u22 Z1098 22) u24 24)⟩,⟨(R Z2027 u104 104),(R Z6124 u92 92),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3006,(R (R Z7121 u40 40) u104 104),Z3006,Z3006⟩⟩,⟨⟨(R Z299 u86 86),Z4422,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R (R Z1335 u82 82) u92 92),(R Z5481 u106 106),(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨(R u48 Z2259 48),Z6562,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u127 Z3252 127),(R Z7246 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4640,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u22 Z1518 22),(R Z5616 u126 126),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u113 Z2526 113),(R Z6835 u68 68),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3538,Z7438,Z3538,Z3538⟩⟩,⟨⟨(R u15 Z732 15),Z4828,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1815,Z5776,Z1815,Z1815⟩,⟨(R u22 Z2771 22),Z6970,(R u22 Z2771 22),(R u22 Z2771 22)⟩,⟨Z3762,(R Z7687 u92 92),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4152,Z7845,(R u1 Z90 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5147 u126 126),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2141,(R (R Z6188 u82 82) u92 92),Z2141,Z2141⟩,⟨(R u127 Z3057 127),(R (R Z7157 u40 40) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4476,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1388 u83 83) u92 92),Z5523,(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨Z2328,(R (R Z6646 u40 40) u104 104),Z2328,Z2328⟩,⟨(R u63 Z3271 63),(R (R (R Z7277 u40 40) u82 82) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z618,Z4686,Z618,Z618⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5673 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2548 49),(R Z6870 u68 68),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3591,Z7484,Z3591,Z3591⟩⟩,⟨⟨(R u79 Z754 79),Z4854,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1896,(R Z5818 u106 106),Z1896,Z1896⟩,⟨(R u127 Z2840 127),Z6999,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3849,Z7723,Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4328,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1262,(R Z5172 u106 106),Z1262,Z1262⟩,⟨Z2159,Z6344,Z2159,Z2159⟩,⟨(R u116 Z3111 116),(R (R Z7187 u82 82) u83 83),(R u116 Z3111 116),(R u116 Z3111 116)⟩⟩,⟨⟨(R u1 Z424 1),Z4516,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1470,Z5545,Z1470,Z1470⟩,⟨Z2358,(R Z6726 u68 68),Z2358,Z2358⟩,⟨Z3352,(R (R Z7332 u83 83) u92 92),Z3352,Z3352⟩⟩,⟨⟨Z671,Z4754,Z671,Z671⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5711,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2634 113),(R Z6902 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3639,(R (R Z7598 u40 40) u104 104),Z3639,Z3639⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4892,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1933,(R Z5861 u126 126),Z1933,Z1933⟩,⟨(R u116 (R u88 Z2898 88) 116),Z7030,(R u116 (R u88 Z2898 88) 116),(R u116 (R u88 Z2898 88) 116)⟩,⟨Z3879,(R (R Z7752 u40 40) u104 104),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4010,Z7793,(R u65 Z21 65)⟩,⟨Z1075,Z5106,Z1075,Z1075⟩,⟨(R Z1974 u104 104),Z6072,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2976,(R Z7095 u92 92),Z2976,Z2976⟩⟩,⟨⟨(R u22 Z267 22),Z4374,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1301,(R Z5447 u106 106),Z1301,Z1301⟩,⟨Z2238,(R (R Z6506 u40 40) u104 104),Z2238,Z2238⟩,⟨Z3203,(R (R Z7227 u82 82) u92 92),Z3203,Z3203⟩⟩,⟨⟨(R u76 Z486 76),(R Z4588 u126 126),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1506,Z5584,Z1506,Z1506⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6782 u68 68),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3488,Z7413,Z3488,Z3488⟩⟩,⟨⟨Z716,Z4814,Z716,Z716⟩,⟨Z1765,(R Z5746 u126 126),Z1765,Z1765⟩,⟨(R u113 Z2732 113),Z6936,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3718,(R (R (R Z7653 u40 40) u92 92) u104 104),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4047 u126 126),(R (R Z7825 u40 40) u104 104),(R u1 Z39 1)⟩,⟨Z1141,Z5132,Z1141,Z1141⟩,⟨Z2084,(R (R Z6142 u40 40) u104 104),Z2084,Z2084⟩,⟨(R Z3015 u106 106),Z7131,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u15 Z308 15),Z4432,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1339 u82 82),(R Z5492 u106 106),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R u76 Z2288 76),(R (R Z6574 u40 40) u104 104),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u127 Z3256 127),(R Z7252 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4650 u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1529,(R Z5636 u106 106),Z1529,Z1529⟩,⟨(R u113 Z2530 113),(R Z6842 u68 68),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3553,(R (R Z7446 u40 40) u104 104),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z742 79),Z4836,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1822,(R Z5788 u126 126),Z1822,Z1822⟩,⟨(R Z2802 u86 86),(R Z6980 u92 92),(R Z2802 u86 86),(R Z2802 u86 86)⟩,⟨Z3773,Z7692,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4170,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z5152,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2145,(R (R (R Z6206 u40 40) u82 82) u104 104),Z2145,Z2145⟩,⟨Z3068,Z7163,Z3068,Z3068⟩⟩,⟨⟨(R Z375 u40 40),(R Z4486 u106 106),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1395,(R Z5531 u126 126),Z1395,Z1395⟩,⟨Z2344,Z6658,Z2344,Z2344⟩,⟨(R u127 Z3295 127),(R Z7282 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z631 15),Z4700,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1606,(R Z5688 u106 106),Z1606,Z1606⟩,⟨(R u116 (R u113 Z2568 113) 116),(R Z6879 u68 68),(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3596,(R (R (R Z7571 u40 40) u92 92) u104 104),Z3596,Z3596⟩⟩,⟨⟨(R u15 Z761 15),Z4859,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1906,(R Z5831 u126 126),Z1906,Z1906⟩,⟨(R u127 Z2850 127),(R (R Z7009 u40 40) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3860,Z7729,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4338,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1282,(R (R Z5177 u106 106) u126 126),Z1282,Z1282⟩,⟨Z2197,Z6408,Z2197,Z2197⟩,⟨(R u63 Z3127 63),(R Z7192 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4526 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1480,(R Z5552 u106 106),Z1480,Z1480⟩,⟨(R u48 Z2362 48),(R (R Z6736 u68 68) u92 92),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3395,(R (R (R Z7346 u40 40) u83 83) u104 104),Z3395,Z3395⟩⟩,⟨⟨Z694,Z4758,Z694,Z694⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5716 u126 126),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u116 (R u84 Z2682 84) 116),(R Z6907 u82 82),(R u116 (R u84 Z2682 84) 116),(R u116 (R u84 Z2682 84) 116)⟩,⟨Z3645,(R (R Z7613 u40 40) u104 104),Z3645,Z3645⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4901,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1943,(R Z5954 u68 68),Z1943,Z1943⟩,⟨(R u49 Z2921 49),(R Z7040 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3883,Z7757,Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4020,(R (R Z7799 u40 40) u104 104),(R u65 Z25 65)⟩,⟨(R u22 Z1084 22),Z5112,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z1989,Z6094,Z1989,Z1989⟩,⟨Z2981,Z7102,Z2981,Z2981⟩⟩,⟨⟨Z284,(R Z4394 u106 106),Z284,Z284⟩,⟨Z1305,Z5455,Z1305,Z1305⟩,⟨(R u48 Z2243 48),Z6536,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u63 Z3238 63),(R (R Z7233 u82 82) u92 92),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u76 Z499 76),Z4616,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1510,Z5598,Z1510,Z1510⟩,⟨(R u48 (R (R Z2478 u40 40) u47 47) 48),(R Z6808 u68 68),(R u48 (R (R Z2478 u40 40) u47 47) 48),(R u48 (R (R Z2478 u40 40) u47 47) 48)⟩,⟨Z3496,Z7422,Z3496,Z3496⟩⟩,⟨⟨Z720,Z4818,Z720,Z720⟩,⟨Z1789,(R Z5754 u106 106),Z1789,Z1789⟩,⟨(R u113 Z2743 113),Z6942,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3735,(R (R (R Z7669 u40 40) u92 92) u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4134,(R (R Z7832 u40 40) u104 104),(R u1 Z43 1)⟩,⟨(R Z1153 u24 24),Z5138,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2131 u106 106),Z6162,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3024 63),Z7136,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z328 79),Z4446,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1344,(R Z5508 u126 126),Z1344,Z1344⟩,⟨Z2303,Z6600,Z2303,Z2303⟩,⟨(R u127 Z3261 127),(R (R (R Z7258 u40 40) u82 82) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4662 u106 106),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R (R Z1548 u86 86) u126 126),(R Z5651 u126 126),(R (R Z1548 u86 86) u126 126),(R (R Z1548 u86 86) u126 126)⟩,⟨(R u113 Z2534 113),(R Z6847 u68 68),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3572,Z7459,Z3572,Z3572⟩⟩,⟨⟨(R u79 Z746 79),Z4846,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u116 Z1847 116),(R Z5799 u106 106),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2806,Z6987,Z2806,Z2806⟩,⟨Z3827,(R (R Z7698 u40 40) u104 104),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z154,(R Z4186 u126 126),Z154,Z154⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5157,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2149,(R Z6228 u82 82),Z2149,Z2149⟩,⟨(R Z3093 u52 52),Z7172,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4502,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R (R Z1415 u12 12) u20 20),(R Z5535 u106 106),(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨(R u48 Z2349 48),Z6674,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3317,(R Z7288 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z646 79),(R Z4708 u126 126),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1630 u24 24),(R Z5697 u126 126),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2573 113),Z6886,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3616,(R (R Z7581 u40 40) u104 104),Z3616,Z3616⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z4869 u106 106),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1920,(R Z5844 u106 106),Z1920,Z1920⟩,⟨(R (R Z2880 u40 40) u52 52),(R (R Z7017 u40 40) u104 104),(R (R Z2880 u40 40) u52 52),(R (R Z2880 u40 40) u52 52)⟩,⟨Z3866,Z7739,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4348,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1287,(R Z5186 u126 126),Z1287,Z1287⟩,⟨(R Z2212 u47 47),Z6434,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u127 Z3163 127),(R Z7197 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4536,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1491,Z5561,Z1491,Z1491⟩,⟨Z2366,(R (R Z6749 u68 68) u82 82),Z2366,Z2366⟩,⟨Z3413,(R Z7356 u83 83),Z3413,Z3413⟩⟩,⟨⟨Z702,Z4765,Z702,Z702⟩,⟨Z1729,Z5722,Z1729,Z1729⟩,⟨(R u116 (R u84 Z2688 84) 116),(R Z6913 u82 82),(R u116 (R u84 Z2688 84) 116),(R u116 (R u84 Z2688 84) 116)⟩,⟨Z3661,Z7629,Z3661,Z3661⟩⟩,⟨⟨(R Z940 u20 20),Z5089,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1956,(R (R (R Z6004 u40 40) u68 68) u104 104),Z1956,Z1956⟩,⟨(R u113 Z2946 113),(R (R (R Z7046 u40 40) u82 82) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3930,Z7762,Z3930,Z3930⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3990,(R (R Z7776 u40 40) u104 104),(R u1 Z6 1)⟩,⟨Z1063,Z5099,Z1063,Z1063⟩,⟨Z1967,(R Z6036 u82 82),Z1967,Z1967⟩,⟨(R u113 Z2956 113),(R Z7058 u83 83),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u22 Z250 22),Z4362,(R u22 Z250 22),(R u22 Z250 22)⟩,⟨Z1292,Z5421,Z1292,Z1292⟩,⟨Z2223,(R (R (R Z6466 u40 40) u92 92) u104 104),Z2223,Z2223⟩,⟨Z3195,(R Z7217 u82 82),Z3195,Z3195⟩⟩,⟨⟨Z477,(R Z4552 u126 126),Z477,Z477⟩,⟨Z1499,(R Z5569 u106 106),Z1499,Z1499⟩,⟨(R (R (R Z2395 u106 106) u112 112) u126 126),(R (R (R (R Z6757 u40 40) u68 68) u82 82) u104 104),(R (R (R Z2395 u106 106) u112 112) u126 126),(R (R (R Z2395 u106 106) u112 112) u126 126)⟩,⟨Z3454,(R (R (R Z7381 u40 40) u83 83) u104 104),Z3454,Z3454⟩⟩,⟨⟨Z707,Z4803,Z707,Z707⟩,⟨Z1736,(R Z5732 u106 106),Z1736,Z1736⟩,⟨(R u116 (R u84 Z2693 84) 116),(R Z6921 u83 83),(R u116 (R u84 Z2693 84) 116),(R u116 (R u84 Z2693 84) 116)⟩,⟨Z3680,(R Z7642 u92 92),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4032,Z7814,(R u65 Z31 65)⟩,⟨(R u22 Z1095 22),(R Z5120 u106 106),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2016,Z6118,Z2016,Z2016⟩,⟨Z2990,(R Z7112 u92 92),Z2990,Z2990⟩⟩,⟨⟨(R Z296 u86 86),Z4412,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1321,(R Z5472 u126 126),Z1321,Z1321⟩,⟨Z2250,Z6550,Z2250,Z2250⟩,⟨(R u127 Z3249 127),(R (R (R Z7241 u40 40) u82 82) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4630,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u22 Z1515 22),(R Z5610 u106 106),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u49 Z2518 49),(R (R Z6825 u68 68) u92 92),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3528,(R Z7433 u92 92),Z3528,Z3528⟩⟩,⟨⟨(R u15 Z727 15),Z4824,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1812,(R Z5769 u106 106),Z1812,Z1812⟩,⟨Z2767,(R (R Z6964 u40 40) u104 104),Z2767,Z2767⟩,⟨Z3759,(R Z7677 u92 92),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4146,Z7839,(R u65 Z70 65)⟩,⟨Z1171,Z5143,Z1171,Z1171⟩,⟨Z2138,(R Z6182 u82 82),Z2138,Z2138⟩,⟨(R u127 Z3050 127),(R (R Z7153 u40 40) u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4468 u126 126),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1364,Z5518,Z1364,Z1364⟩,⟨(R Z2318 u47 47),(R (R Z6636 u40 40) u104 104),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u63 Z3268 63),(R (R (R Z7273 u40 40) u82 82) u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u92 92),(R (R Z4672 u106 106) u126 126),(R (R u76 (R Z615 u68 68) 76) u92 92),(R (R u76 (R Z615 u68 68) 76) u92 92)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5662 u126 126),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2540 113),(R (R (R Z6865 u40 40) u68 68) u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3585,(R (R Z7473 u40 40) u104 104),Z3585,Z3585⟩⟩,⟨⟨(R u79 Z751 79),Z4851,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1873,Z5814,Z1873,Z1873⟩,⟨(R u63 Z2826 63),Z6995,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3832,(R (R Z7716 u40 40) u104 104),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z4322,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1257,Z5163,Z1257,Z1257⟩,⟨Z2154,(R (R Z6322 u40 40) u104 104),Z2154,Z2154⟩,⟨(R u116 Z3105 116),(R (R (R (R Z7181 u40 40) u82 82) u83 83) u104 104),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4512 u126 126),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1454,(R Z5541 u126 126),Z1454,Z1454⟩,⟨Z2354,(R Z6720 u68 68),Z2354,Z2354⟩,⟨Z3325,(R Z7296 u83 83),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z659 79),(R Z4730 u126 126),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1659,Z5708,Z1659,Z1659⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6899,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3632,(R (R Z7590 u40 40) u104 104),Z3632,Z3632⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4887 u106 106),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1930,(R (R Z5852 u106 106) u126 126),Z1930,Z1930⟩,⟨(R (R (R Z2885 u24 24) u40 40) u52 52),Z7026,(R (R (R Z2885 u24 24) u40 40) u52 52),(R (R (R Z2885 u24 24) u40 40) u52 52)⟩,⟨Z3876,(R (R Z7748 u40 40) u104 104),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4002,(R (R Z7781 u40 40) u104 104),(R u1 Z18 1)⟩,⟨(R Z1071 u86 86),Z5103,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z1971 u104 104),Z6058,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2966,Z7071,Z2966,Z2966⟩⟩,⟨⟨Z262,(R Z4367 u126 126),Z262,Z262⟩,⟨Z1297,(R Z5430 u126 126),Z1297,Z1297⟩,⟨Z2235,(R Z6490 u92 92),Z2235,Z2235⟩,⟨Z3199,(R Z7223 u82 82),Z3199,Z3199⟩⟩,⟨⟨(R Z483 u12 12),Z4572,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1503,(R Z5576 u126 126),Z1503,Z1503⟩,⟨(R (R (R Z2400 u106 106) u112 112) u126 126),(R (R Z6769 u68 68) u83 83),(R (R (R Z2400 u106 106) u112 112) u126 126),(R (R (R Z2400 u106 106) u112 112) u126 126)⟩,⟨Z3460,(R Z7397 u83 83),Z3460,Z3460⟩⟩,⟨⟨Z713,Z4811,Z713,Z713⟩,⟨(R Z1760 u106 106),(R (R Z5737 u106 106) u126 126),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2719 49),(R Z6930 u83 83),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3704,(R Z7648 u92 92),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4044,(R (R Z7821 u40 40) u104 104),(R u1 Z36 1)⟩,⟨(R (R u22 Z1100 22) u24 24),Z5128,(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨(R Z2028 u104 104),Z6126,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R Z3012 u106 106) u126 126),Z7124,(R (R Z3012 u106 106) u126 126),(R (R Z3012 u106 106) u126 126)⟩⟩,⟨⟨Z300,Z4424,Z300,Z300⟩,⟨(R (R Z1336 u82 82) u92 92),(R Z5488 u106 106),(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨Z2276,Z6564,Z2276,Z2276⟩,⟨(R u127 Z3253 127),(R Z7247 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4644,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1519,(R Z5618 u106 106),Z1519,Z1519⟩,⟨(R u113 Z2527 113),(R Z6837 u68 68),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3540,Z7439,Z3540,Z3540⟩⟩,⟨⟨(R u15 Z735 15),(R Z4831 u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1817,Z5777,Z1817,Z1817⟩,⟨(R u22 Z2773 22),(R Z6971 u92 92),(R u22 Z2773 22),(R u22 Z2773 22)⟩,⟨Z3763,Z7689,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4158,Z7848,(R u1 Z91 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z5148,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2142,(R Z6192 u82 82),Z2142,Z2142⟩,⟨(R u127 Z3061 127),Z7158,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z349,Z4480,Z349,Z349⟩,⟨(R (R Z1389 u83 83) u92 92),(R Z5525 u106 106),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨Z2330,(R (R Z6648 u40 40) u104 104),Z2330,Z2330⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z7278 u82 82),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4688,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5679 u126 126),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2549 49),(R Z6872 u68 68),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3593,Z7485,Z3593,Z3593⟩⟩,⟨⟨(R u79 Z755 79),Z4856,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1899,(R Z5820 u106 106),Z1899,Z1899⟩,⟨(R u127 Z2846 127),Z7000,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3854,Z7725,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4332,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1265,(R Z5173 u106 106),Z1265,Z1265⟩,⟨Z2161,Z6346,Z2161,Z2161⟩,⟨(R u116 Z3114 116),(R Z7189 u82 82),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u1 Z426 1),Z4520,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1471,Z5546,Z1471,Z1471⟩,⟨(R u48 Z2359 48),(R Z6729 u68 68),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3357,(R (R (R (R Z7336 u40 40) u83 83) u92 92) u104 104),Z3357,Z3357⟩⟩,⟨⟨Z680,Z4755,Z680,Z680⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5712,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u116 Z2678 116),(R Z6904 u82 82),(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3641,Z7603,Z3641,Z3641⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4893 u126 126),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1934,(R Z5867 u126 126),Z1934,Z1934⟩,⟨(R u116 (R u88 Z2903 88) 116),Z7032,(R u116 (R u88 Z2903 88) 116),(R u116 (R u88 Z2903 88) 116)⟩,⟨Z3880,(R (R Z7753 u40 40) u104 104),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4012,Z7796,(R u65 Z22 65)⟩,⟨(R u22 Z1081 22),Z5107,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z1975,(R (R Z6076 u40 40) u104 104),Z1975,Z1975⟩,⟨Z2977,Z7097,Z2977,Z2977⟩⟩,⟨⟨Z275,Z4378,Z275,Z275⟩,⟨Z1302,Z5452,Z1302,Z1302⟩,⟨Z2240,(R (R Z6508 u40 40) u104 104),Z2240,Z2240⟩,⟨(R u63 Z3232 63),(R (R Z7228 u82 82) u92 92),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u76 Z488 76),(R Z4596 u106 106),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1507,(R Z5585 u126 126),Z1507,Z1507⟩,⟨(R u48 (R (R Z2475 u40 40) u47 47) 48),(R Z6783 u68 68),(R u48 (R (R Z2475 u40 40) u47 47) 48),(R u48 (R (R Z2475 u40 40) u47 47) 48)⟩,⟨Z3489,(R (R Z7416 u40 40) u104 104),Z3489,Z3489⟩⟩,⟨⟨Z717,Z4815,Z717,Z717⟩,⟨Z1770,Z5750,Z1770,Z1770⟩,⟨(R u113 Z2733 113),Z6937,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3719,(R (R (R Z7660 u40 40) u92 92) u104 104),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4048 u126 126),(R (R Z7826 u40 40) u104 104),(R u1 Z40 1)⟩,⟨Z1142,Z5135,Z1142,Z1142⟩,⟨Z2087,Z6146,Z2087,Z2087⟩,⟨(R (R Z3016 u106 106) u126 126),Z7132,(R (R Z3016 u106 106) u126 126),(R (R Z3016 u106 106) u126 126)⟩⟩,⟨⟨(R u15 Z309 15),Z4436,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1340 u82 82) u92 92),(R (R Z5493 u106 106) u126 126),(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨(R (R Z2289 u106 106) u112 112),(R (R Z6576 u40 40) u104 104),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u127 Z3257 127),(R Z7253 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4652 u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1532,(R (R Z5637 u106 106) u126 126),Z1532,Z1532⟩,⟨(R u113 Z2531 113),(R Z6843 u68 68),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3555,Z7448,Z3555,Z3555⟩⟩,⟨⟨(R u79 Z743 79),(R Z4837 u126 126),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1827,(R Z5789 u106 106),Z1827,Z1827⟩,⟨(R (R Z2803 u86 86) u126 126),(R Z6981 u92 92),(R (R Z2803 u86 86) u126 126),(R (R Z2803 u86 86) u126 126)⟩,⟨Z3774,Z7693,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4178,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z5154,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2146,(R (R (R Z6208 u40 40) u82 82) u104 104),Z2146,Z2146⟩,⟨Z3071,Z7165,Z3071,Z3071⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4488 u106 106),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1398,Z5532,Z1398,Z1398⟩,⟨Z2345,Z6666,Z2345,Z2345⟩,⟨(R u127 Z3297 127),(R Z7283 u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4702,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R Z1627 u24 24),(R Z5690 u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u116 (R u113 Z2569 113) 116),(R Z6880 u68 68),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3613,(R Z7574 u92 92),Z3613,Z3613⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z4865,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1913,(R Z5838 u106 106),Z1913,Z1913⟩,⟨(R u127 Z2852 127),Z7012,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3861,Z7732,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4340,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1283,Z5180,Z1283,Z1283⟩,⟨Z2198,Z6410,Z2198,Z2198⟩,⟨(R u63 Z3128 63),(R Z7193 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4528 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1481,Z5556,Z1481,Z1481⟩,⟨(R u48 Z2363 48),(R (R (R Z6741 u40 40) u68 68) u104 104),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3397,(R Z7349 u83 83),Z3397,Z3397⟩⟩,⟨⟨Z695,Z4759,Z695,Z695⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5717,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u116 (R u84 Z2683 84) 116),(R Z6908 u82 82),(R u116 (R u84 Z2683 84) 116),(R u116 (R u84 Z2683 84) 116)⟩,⟨Z3647,(R (R Z7616 u40 40) u104 104),Z3647,Z3647⟩⟩,⟨⟨(R Z888 u20 20),(R Z4902 u126 126),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1944,(R Z5986 u68 68),Z1944,Z1944⟩,⟨(R u49 Z2932 49),(R (R Z7041 u82 82) u92 92),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3884,Z7758,Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4022 u106 106),(R (R Z7801 u40 40) u104 104),(R u65 Z26 65)⟩,⟨(R u22 Z1085 22),(R Z5114 u126 126),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z1993,Z6096,Z1993,Z1993⟩,⟨Z2984,Z7105,Z2984,Z2984⟩⟩,⟨⟨Z286,(R Z4396 u106 106),Z286,Z286⟩,⟨Z1306,(R Z5457 u106 106),Z1306,Z1306⟩,⟨Z2244,(R (R Z6542 u40 40) u104 104),Z2244,Z2244⟩,⟨(R u63 Z3240 63),(R (R Z7234 u82 82) u92 92),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨Z502,(R Z4618 u126 126),Z502,Z502⟩,⟨(R u22 Z1511 22),Z5599,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u48 (R (R Z2479 u40 40) u47 47) 48),(R (R (R Z6811 u40 40) u68 68) u104 104),(R u48 (R (R Z2479 u40 40) u47 47) 48),(R u48 (R (R Z2479 u40 40) u47 47) 48)⟩,⟨Z3498,(R Z7423 u92 92),Z3498,Z3498⟩⟩,⟨⟨Z721,(R Z4819 u106 106),Z721,Z721⟩,⟨Z1796,Z5758,Z1796,Z1796⟩,⟨(R u113 Z2744 113),Z6945,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3739,(R (R (R Z7671 u40 40) u92 92) u104 104),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4138,Z7833,(R u1 Z44 1)⟩,⟨(R Z1154 u24 24),Z5139,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2133 u106 106),Z6166,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3025 63),(R (R Z7138 u40 40) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z331 79),Z4448,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1349,Z5509,Z1349,Z1349⟩,⟨Z2304,(R (R Z6602 u40 40) u104 104),Z2304,Z2304⟩,⟨(R u127 Z3263 127),(R Z7263 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u76 Z604 76),(R Z4664 u106 106),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R (R Z1550 u86 86) u126 126),Z5653,(R (R Z1550 u86 86) u126 126),(R (R Z1550 u86 86) u126 126)⟩,⟨(R u113 Z2535 113),(R (R (R Z6849 u40 40) u68 68) u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3575,(R (R Z7468 u40 40) u104 104),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z747 79),Z4847,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u116 Z1852 116),(R Z5800 u106 106),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u63 Z2814 63),Z6990,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3828,Z7708,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4188 u126 126),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1235,(R Z5158 u106 106),Z1235,Z1235⟩,⟨Z2150,(R Z6232 u82 82),Z2150,Z2150⟩,⟨Z3094,(R (R Z7173 u82 82) u83 83),Z3094,Z3094⟩⟩,⟨⟨(R u88 Z382 88),Z4504,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R (R Z1418 u12 12) u20 20),Z5536,(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨(R u48 Z2350 48),Z6698,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3318,(R Z7289 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z647 79),Z4722,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1631 u24 24),Z5700,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2575 113),Z6891,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3617,Z7583,Z3617,Z3617⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4875 u126 126),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1922,(R Z5845 u106 106),Z1922,Z1922⟩,⟨(R (R Z2881 u24 24) u52 52),(R (R Z7018 u40 40) u104 104),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩,⟨Z3868,(R (R Z7741 u40 40) u104 104),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4350,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1288,Z5190,Z1288,Z1288⟩,⟨(R Z2214 u47 47),Z6442,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u127 Z3164 127),(R Z7198 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4542,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1494,Z5563,Z1494,Z1494⟩,⟨Z2367,(R (R Z6751 u68 68) u82 82),Z2367,Z2367⟩,⟨Z3417,(R Z7360 u83 83),Z3417,Z3417⟩⟩,⟨⟨Z703,Z4766,Z703,Z703⟩,⟨Z1730,Z5723,Z1730,Z1730⟩,⟨(R u116 (R u84 Z2689 84) 116),(R Z6915 u82 82),(R u116 (R u84 Z2689 84) 116),(R u116 (R u84 Z2689 84) 116)⟩,⟨Z3663,Z7632,Z3663,Z3663⟩⟩,⟨⟨(R Z941 u20 20),Z5090,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1957,(R Z6006 u68 68),Z1957,Z1957⟩,⟨(R u113 Z2947 113),(R Z7047 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨(R Z3946 u106 106),Z7764,(R Z3946 u106 106),(R Z3946 u106 106)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3992,(R (R Z7777 u40 40) u104 104),(R u1 Z7 1)⟩,⟨Z1064,Z5100,Z1064,Z1064⟩,⟨Z1968,Z6044,Z1968,Z1968⟩,⟨(R u113 Z2958 113),(R Z7062 u83 83),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u22 Z255 22),Z4364,(R u22 Z255 22),(R u22 Z255 22)⟩,⟨Z1293,(R Z5424 u106 106),Z1293,Z1293⟩,⟨Z2224,(R Z6478 u92 92),Z2224,Z2224⟩,⟨Z3196,(R Z7218 u82 82),Z3196,Z3196⟩⟩,⟨⟨Z478,Z4560,Z478,Z478⟩,⟨Z1500,(R Z5570 u106 106),Z1500,Z1500⟩,⟨(R (R Z2396 u106 106) u112 112),(R (R Z6759 u68 68) u82 82),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨Z3455,(R (R (R Z7382 u40 40) u83 83) u104 104),Z3455,Z3455⟩⟩,⟨⟨Z708,(R Z4806 u106 106),Z708,Z708⟩,⟨Z1737,(R Z5733 u106 106),Z1737,Z1737⟩,⟨(R u116 Z2694 116),(R Z6922 u83 83),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3684,(R (R (R Z7645 u40 40) u92 92) u104 104),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4038,Z7817,(R u65 Z32 65)⟩,⟨(R u22 Z1096 22),Z5124,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R Z2024 u104 104),Z6120,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2991,(R Z7116 u92 92),Z2991,Z2991⟩⟩,⟨⟨(R Z297 u86 86),(R Z4418 u126 126),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1324,(R Z5474 u106 106),Z1324,Z1324⟩,⟨(R u48 Z2253 48),Z6552,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u127 Z3250 127),(R Z7243 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4632,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1516,Z5614,Z1516,Z1516⟩,⟨(R u49 Z2524 49),(R (R Z6828 u68 68) u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3531,Z7434,Z3531,Z3531⟩⟩,⟨⟨(R u15 Z728 15),(R Z4825 u126 126),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1813,(R Z5772 u106 106),Z1813,Z1813⟩,⟨(R u22 Z2768 22),Z6966,(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3760,(R Z7681 u92 92),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z4147,Z7842,(R (R Z87 u68 68) u82 82)⟩,⟨(R Z1181 u83 83),Z5145,(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z2139,(R Z6184 u82 82),Z2139,Z2139⟩,⟨(R u127 Z3051 127),(R (R Z7154 u40 40) u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4470,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1367,Z5521,Z1367,Z1367⟩,⟨(R Z2319 u47 47),(R (R Z6640 u40 40) u104 104),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u63 Z3269 63),(R (R (R Z7274 u40 40) u82 82) u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u92 92),Z4676,(R (R u76 (R Z616 u68 68) 76) u92 92),(R (R u76 (R Z616 u68 68) 76) u92 92)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5669,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2546 49),(R (R (R Z6867 u40 40) u68 68) u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3586,Z7479,Z3586,Z3586⟩⟩,⟨⟨(R u79 Z752 79),(R Z4852 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1885,(R Z5815 u126 126),Z1885,Z1885⟩,⟨(R u127 Z2834 127),Z6996,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3847,(R (R Z7717 u40 40) u104 104),Z3847,Z3847⟩⟩⟩,⟨⟨⟨Z194,Z4324,Z194,Z194⟩,⟨Z1259,(R Z5164 u126 126),Z1259,Z1259⟩,⟨Z2155,Z6326,Z2155,Z2155⟩,⟨(R u116 Z3108 116),(R (R Z7183 u82 82) u83 83),(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R u1 Z414 1),Z4513,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1456,Z5543,Z1456,Z1456⟩,⟨Z2355,(R Z6721 u68 68),Z2355,Z2355⟩,⟨Z3327,(R Z7297 u83 83),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z660 79),(R Z4732 u126 126),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5709,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6900,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3633,Z7595,Z3633,Z3633⟩⟩,⟨⟨Z811,(R (R Z4888 u106 106) u126 126),Z811,Z811⟩,⟨Z1931,(R Z5856 u126 126),Z1931,Z1931⟩,⟨(R u116 Z2886 116),Z7027,(R u116 Z2886 116),(R u116 Z2886 116)⟩,⟨Z3877,(R (R Z7749 u40 40) u104 104),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4006,Z7785,(R u65 Z19 65)⟩,⟨(R Z1072 u86 86),Z5104,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z1972 u104 104),Z6062,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2968,(R (R Z7075 u40 40) u104 104),Z2968,Z2968⟩⟩,⟨⟨(R u22 Z263 22),(R Z4368 u126 126),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1298,(R Z5436 u106 106),Z1298,Z1298⟩,⟨Z2236,(R Z6492 u92 92),Z2236,Z2236⟩,⟨Z3200,(R Z7225 u82 82),Z3200,Z3200⟩⟩,⟨⟨Z484,Z4580,Z484,Z484⟩,⟨Z1504,Z5578,Z1504,Z1504⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R (R Z6772 u40 40) u68 68) u83 83) u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3462,(R Z7411 u92 92),Z3462,Z3462⟩⟩,⟨⟨Z714,(R Z4812 u126 126),Z714,Z714⟩,⟨(R Z1762 u106 106),Z5741,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2727 113),(R Z6934 u92 92),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3710,(R Z7650 u92 92),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4045 u126 126),(R (R Z7822 u40 40) u104 104),(R u1 Z37 1)⟩,⟨(R (R u22 Z1102 22) u24 24),Z5129,(R (R u22 Z1102 22) u24 24),(R (R u22 Z1102 22) u24 24)⟩,⟨Z2029,Z6130,Z2029,Z2029⟩,⟨(R Z3013 u126 126),Z7127,(R Z3013 u126 126),(R Z3013 u126 126)⟩⟩,⟨⟨(R u15 Z302 15),Z4426,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1337 u92 92),(R Z5489 u106 106),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R u76 Z2277 76),Z6566,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u127 Z3254 127),(R (R (R Z7250 u40 40) u82 82) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4646 u126 126),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u22 Z1520 22),(R Z5633 u106 106),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2528 113),(R Z6839 u68 68),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3542,Z7440,Z3542,Z3542⟩⟩,⟨⟨(R u15 Z738 15),Z4832,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1818,Z5786,Z1818,Z1818⟩,⟨(R Z2800 u126 126),(R Z6972 u92 92),(R Z2800 u126 126),(R Z2800 u126 126)⟩,⟨Z3764,(R (R Z7690 u40 40) u104 104),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4162 u106 106),Z7851,(R u1 Z92 1)⟩,⟨(R u88 Z1217 88),Z5149,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2143,(R Z6194 u82 82),Z2143,Z2143⟩,⟨(R u127 Z3062 127),Z7159,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z353,Z4482,Z353,Z353⟩,⟨(R Z1390 u92 92),Z5527,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2342,(R (R Z6650 u40 40) u104 104),Z2342,Z2342⟩,⟨(R u63 Z3273 63),(R Z7279 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4692 u126 126),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5680 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2550 49),(R Z6873 u68 68),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3594,Z7488,Z3594,Z3594⟩⟩,⟨⟨(R u79 Z757 79),Z4857,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1900,(R Z5821 u106 106),Z1900,Z1900⟩,⟨(R u127 Z2847 127),(R (R Z7002 u40 40) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3858,Z7726,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4334,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1267,(R Z5175 u106 106),Z1267,Z1267⟩,⟨Z2162,(R Z6402 u92 92),Z2162,Z2162⟩,⟨(R Z3120 u92 92),(R (R Z7190 u82 82) u92 92),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u65 Z434 65),Z4522,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1478,Z5548,Z1478,Z1478⟩,⟨(R u48 Z2360 48),(R (R Z6731 u68 68) u82 82),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3359,(R (R Z7339 u83 83) u92 92),Z3359,Z3359⟩⟩,⟨⟨Z692,Z4756,Z692,Z692⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5714,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u116 Z2679 116),(R (R Z6905 u82 82) u92 92),(R u116 Z2679 116),(R u116 Z2679 116)⟩,⟨Z3642,Z7604,Z3642,Z3642⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4895,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1941,(R Z5868 u126 126),Z1941,Z1941⟩,⟨Z2912,Z7036,Z2912,Z2912⟩,⟨Z3881,Z7754,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4014,(R (R Z7797 u40 40) u104 104),(R u65 Z23 65)⟩,⟨(R u22 Z1082 22),(R Z5108 u106 106),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R Z1976 u104 104),Z6078,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2978,Z7098,Z2978,Z2978⟩⟩,⟨⟨Z277,Z4384,Z277,Z277⟩,⟨Z1303,(R Z5453 u126 126),Z1303,Z1303⟩,⟨Z2241,Z6510,Z2241,Z2241⟩,⟨(R u63 Z3234 63),(R (R Z7230 u82 82) u92 92),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u76 Z496 76),Z4604,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u22 Z1508 22),(R Z5586 u126 126),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u48 (R (R Z2476 u40 40) u47 47) 48),(R (R (R Z6786 u40 40) u68 68) u104 104),(R u48 (R (R Z2476 u40 40) u47 47) 48),(R u48 (R (R Z2476 u40 40) u47 47) 48)⟩,⟨Z3493,Z7417,Z3493,Z3493⟩⟩,⟨⟨Z718,Z4816,Z718,Z718⟩,⟨Z1782,(R Z5751 u126 126),Z1782,Z1782⟩,⟨(R u113 Z2738 113),(R (R Z6939 u40 40) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3724,(R (R (R Z7667 u40 40) u92 92) u104 104),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4130,(R (R Z7828 u40 40) u104 104),(R u1 Z41 1)⟩,⟨(R Z1150 u24 24),Z5136,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2107,Z6150,Z2107,Z2107⟩,⟨(R (R Z3017 u106 106) u126 126),Z7133,(R (R Z3017 u106 106) u126 126),(R (R Z3017 u106 106) u126 126)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4442 u106 106),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1341,Z5506,Z1341,Z1341⟩,⟨Z2295,Z6580,Z2295,Z2295⟩,⟨(R u127 Z3258 127),(R Z7255 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4654 u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1538,Z5641,Z1538,Z1538⟩,⟨(R u113 Z2532 113),(R Z6844 u68 68),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3560,Z7451,Z3560,Z3560⟩⟩,⟨⟨(R u79 Z744 79),Z4838,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1833,(R Z5796 u106 106),Z1833,Z1833⟩,⟨(R (R Z2804 u86 86) u126 126),Z6982,(R (R Z2804 u86 86) u126 126),(R (R Z2804 u86 86) u126 126)⟩,⟨Z3823,Z7695,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4180,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z5155,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2147,(R Z6212 u82 82),Z2147,Z2147⟩,⟨Z3087,Z7166,Z3087,Z3087⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4492,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1401,Z5533,Z1401,Z1401⟩,⟨Z2347,Z6668,Z2347,Z2347⟩,⟨(R u127 Z3299 127),(R Z7285 u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4704,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1628 u24 24),(R Z5691 u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u116 (R u113 Z2570 113) 116),(R Z6883 u68 68),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3614,(R Z7576 u92 92),Z3614,Z3614⟩⟩,⟨⟨(R u15 Z766 15),Z4866,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1918,(R Z5841 u106 106),Z1918,Z1918⟩,⟨Z2855,Z7014,Z2855,Z2855⟩,⟨Z3863,(R (R Z7734 u40 40) u104 104),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4342 u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1285,Z5181,Z1285,Z1285⟩,⟨(R Z2210 u47 47),Z6412,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u63 Z3140 63),(R (R (R Z7195 u40 40) u82 82) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4532,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1482,(R Z5558 u126 126),Z1482,Z1482⟩,⟨(R u48 Z2364 48),(R Z6746 u68 68),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3399,(R Z7351 u83 83),Z3399,Z3399⟩⟩,⟨⟨Z696,(R Z4761 u106 106),Z696,Z696⟩,⟨Z1712,(R Z5718 u106 106),Z1712,Z1712⟩,⟨(R u116 Z2684 116),(R (R (R Z6910 u40 40) u82 82) u104 104),(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3649,(R (R Z7617 u40 40) u104 104),Z3649,Z3649⟩⟩,⟨⟨Z937,(R Z4903 u126 126),Z937,Z937⟩,⟨(R Z1948 u40 40),(R Z5990 u68 68),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2940 113),(R Z7043 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3885,Z7759,Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4024 u106 106),(R (R Z7802 u40 40) u104 104),(R u65 Z28 65)⟩,⟨(R u22 Z1086 22),Z5116,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R (R Z1999 u40 40) u47 47),Z6098,(R (R Z1999 u40 40) u47 47),(R (R Z1999 u40 40) u47 47)⟩,⟨Z2987,Z7106,Z2987,Z2987⟩⟩,⟨⟨Z288,Z4400,Z288,Z288⟩,⟨Z1307,Z5462,Z1307,Z1307⟩,⟨Z2245,(R (R Z6544 u40 40) u104 104),Z2245,Z2245⟩,⟨(R u63 Z3241 63),(R (R Z7236 u82 82) u92 92),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4620 u126 126),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1512,(R Z5601 u106 106),Z1512,Z1512⟩,⟨(R u49 Z2509 49),(R Z6816 u68 68),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3500,(R Z7424 u92 92),Z3500,Z3500⟩⟩,⟨⟨Z722,Z4820,Z722,Z722⟩,⟨Z1799,Z5759,Z1799,Z1799⟩,⟨(R u113 Z2745 113),(R Z6959 u92 92),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3742,(R (R (R Z7672 u40 40) u92 92) u104 104),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4140,Z7835,(R u1 Z45 1)⟩,⟨(R u88 Z1158 88),Z5140,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2134 u106 106),Z6168,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3037 63),Z7144,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z334 79),Z4452,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1355,Z5510,Z1355,Z1355⟩,⟨Z2312,(R (R Z6604 u40 40) u104 104),Z2312,Z2312⟩,⟨(R u63 Z3265 63),(R Z7264 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R u76 (R Z612 u68 68) 76) u92 92),(R Z4666 u106 106),(R (R u76 (R Z612 u68 68) 76) u92 92),(R (R u76 (R Z612 u68 68) 76) u92 92)⟩,⟨(R (R Z1551 u86 86) u126 126),Z5654,(R (R Z1551 u86 86) u126 126),(R (R Z1551 u86 86) u126 126)⟩,⟨(R u113 Z2536 113),(R (R (R Z6856 u40 40) u68 68) u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3579,(R (R Z7469 u40 40) u104 104),Z3579,Z3579⟩⟩,⟨⟨(R u79 Z748 79),(R Z4848 u126 126),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u116 Z1858 116),(R (R Z5801 u106 106) u126 126),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u63 Z2815 63),Z6991,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3829,(R (R Z7712 u40 40) u104 104),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4314,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1236,Z5159,Z1236,Z1236⟩,⟨Z2151,(R (R (R Z6266 u40 40) u83 83) u104 104),Z2151,Z2151⟩,⟨(R Z3096 u52 52),(R (R (R Z7176 u82 82) u83 83) u92 92),(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨(R u88 Z393 88),Z4506,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R (R Z1420 u12 12) u20 20),Z5537,(R (R Z1420 u12 12) u20 20),(R (R Z1420 u12 12) u20 20)⟩,⟨(R u48 Z2351 48),(R Z6713 u68 68),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3319,(R Z7292 u82 82),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z648 79),Z4724,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u88 Z1646 88),Z5705,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2594,(R (R Z6894 u40 40) u104 104),Z2594,Z2594⟩,⟨Z3618,Z7584,Z3618,Z3618⟩⟩,⟨⟨(R u79 Z786 79),(R Z4883 u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1923,(R (R Z5846 u106 106) u126 126),Z1923,Z1923⟩,⟨(R (R (R Z2882 u24 24) u40 40) u52 52),(R (R Z7020 u40 40) u104 104),(R (R (R Z2882 u24 24) u40 40) u52 52),(R (R (R Z2882 u24 24) u40 40) u52 52)⟩,⟨Z3873,Z7743,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4352,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1289,(R Z5191 u126 126),Z1289,Z1289⟩,⟨Z2217,Z6444,Z2217,Z2217⟩,⟨(R u127 Z3165 127),(R Z7201 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4544,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1495,(R Z5565 u126 126),Z1495,Z1495⟩,⟨Z2368,(R (R (R Z6752 u68 68) u82 82) u92 92),Z2368,Z2368⟩,⟨Z3418,(R (R (R Z7363 u40 40) u83 83) u104 104),Z3418,Z3418⟩⟩,⟨⟨Z704,(R Z4767 u126 126),Z704,Z704⟩,⟨Z1733,(R Z5724 u126 126),Z1733,Z1733⟩,⟨(R u116 Z2690 116),(R Z6916 u82 82),(R u116 Z2690 116),(R u116 Z2690 116)⟩,⟨Z3665,(R Z7633 u92 92),Z3665,Z3665⟩⟩,⟨⟨Z1023,Z5092,Z1023,Z1023⟩,⟨Z1958,(R Z6026 u68 68),Z1958,Z1958⟩,⟨(R u113 Z2952 113),(R Z7048 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨(R Z3971 u126 126),Z7765,(R Z3971 u126 126),(R Z3971 u126 126)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28239 ok28239)
