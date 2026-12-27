import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s26221 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116982327450206224) (lf 9002947954557074407474) (lf 57349)) (node (lf 1335331) (lf 9150368772665060474908) (lf 1335331) (lf 1335331)) (node (lf 1153027620231119008) (lf 76972189581324) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7852679219) (lf 7231970428395444469768) (lf 7852679219) (lf 7852679219))) (node (node (lf 5033271307) (lf 116554675683363) (lf 5033271307) (lf 5033271307)) (node (lf 127555698237606) (lf 864783494948585512) (lf 127555698237606) (lf 127555698237606)) (node (lf 1712209) (lf 122608700391460) (lf 1712209) (lf 1712209)) (node (lf 14020102025499227619388) (lf 6936723450620822208532) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 5570207763) (lf 7822257235954015617040) (lf 5570207763) (lf 5570207763)) (node (lf 64325255864371) (lf 927847081589604404) (lf 64325255864371) (lf 64325255864371)) (node (lf 1098999269653364932) (lf 134155384815664) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3391773) (lf 107756703318052) (lf 3391773) (lf 3391773))) (node (node (lf 8043618171440365453450) (lf 116553870114840) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1116998273120780456) (lf 954876377143345230) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 778319) (lf 990907379560972370) (lf 778319) (lf 778319)) (node (lf 3457359) (lf 8560199068592405823526) (lf 3457359) (lf 3457359)))) (node (node (node (lf 729663413244969092) (lf 89620667072540) (lf 9002947957855609290808) (lf 729663413244969092)) (node (lf 25841275035655) (lf 837755300919853084) (lf 25841275035655) (lf 25841275035655)) (node (lf 126458200178822) (lf 1004423672578670604) (lf 126458200178822) (lf 126458200178822)) (node (lf 68727329169461) (lf 6789068428839538032652) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10537246859) (lf 783705503086870544) (lf 10537246859) (lf 10537246859)) (node (lf 1400973) (lf 92367299149864) (lf 1400973) (lf 1400973)) (node (lf 102158438020456222141603906) (lf 105014500917286) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 2105583) (lf 7674647256766074994708) (lf 2105583) (lf 2105583))) (node (node (lf 46730922074131) (lf 963849491537641488) (lf 46730922074131) (lf 46730922074131)) (node (lf 64324987297813) (lf 117655261069364) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510272537) (lf 882810542942093372) (lf 6510272537) (lf 6510272537)) (node (lf 3211559) (lf 909828284765110308) (lf 3211559) (lf 3211559))) (node (node (lf 103914386137229) (lf 102261024309272) (lf 103914386137229) (lf 103914386137229)) (node (lf 138001394393259) (lf 116555749523540) (lf 138001394393259) (lf 138001394393259)) (node (lf 16242229410) (lf 6936606350433440595976) (lf 16242229410) (lf 16242229410)) (node (lf 3408225) (lf 8560226092389193351210) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13221601413) (lf 92369916395560) (lf 7748569367438147846212) (lf 13221601413)) (node (lf 8486322024707362447522) (lf 981870488190664732) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 14698537163) (lf 860290892853379092) (lf 14698537163) (lf 14698537163)) (node (lf 16577781975) (lf 846753699786522636) (lf 16577781975) (lf 16577781975))) (node (node (lf 9731956871) (lf 9150287701274697891856) (lf 9731956871) (lf 9731956871)) (node (lf 35737416622121) (lf 7822284274044454305838) (lf 35737416622121) (lf 35737416622121)) (node (lf 1089990970819895442) (lf 860290894329774122) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 8658067521) (lf 8560136008302017871892) (lf 8658067521) (lf 8658067521))) (node (node (lf 954848892909928580) (lf 954848888546885656) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653869361651925142) (lf 981884780768084022) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51133398278219) (lf 936856481008582724) (lf 51133398278219) (lf 51133398278219)) (node (lf 3424565) (lf 1044946171204288548) (lf 3424565) (lf 3424565))) (node (node (lf 778255) (lf 116554675683352) (lf 778255) (lf 778255)) (node (lf 68723570860061) (lf 8322416736) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892519) (lf 801715503818375176) (lf 1892519) (lf 1892519)) (node (lf 3277173) (lf 882808885621522480) (lf 3277173) (lf 3277173)))) (node (node (node (lf 22541666230281) (lf 864793393975787578) (lf 22541666230281) (lf 22541666230281)) (node (lf 26940786647049) (lf 837761893560385576) (lf 26940786647049) (lf 26940786647049)) (node (lf 14832771213) (lf 1044940126843371540) (lf 14832771213) (lf 14832771213)) (node (lf 9445854497302812360888) (lf 8117450174931155845132) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 44533509398537) (lf 783705506442493968) (lf 44533509398537) (lf 44533509398537)) (node (lf 32439284424723) (lf 95665833902126) (lf 32439284424723) (lf 32439284424723)) (node (lf 7852433477) (lf 107764957872176) (lf 7852433477) (lf 7852433477)) (node (lf 3195149) (lf 91262686642212) (lf 3195149) (lf 3195149))) (node (node (lf 1269787) (lf 1116985074618007576) (lf 1269787) (lf 1269787)) (node (lf 66524816023605) (lf 927847082797678656) (lf 66524816023605) (lf 66524816023605)) (node (lf 51133398294557) (lf 1004418179181199434) (lf 51133398294557) (lf 51133398294557)) (node (lf 3408193) (lf 1044926379994775590) (lf 3408193) (lf 3408193))) (node (node (lf 8191210140627507527822) (lf 8322416664) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1564859) (lf 828737104602660872) (lf 1564859) (lf 1564859)) (node (lf 7584211023) (lf 846751500763267080) (lf 7584211023) (lf 7584211023)) (node (lf 3506559) (lf 1044949469739221040) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 155659) (lf 95668450738200) (lf 7674692312553558081592) (lf 155659)) (node (lf 417827) (lf 864776894657495068) (lf 417827) (lf 417827)) (node (lf 1613893) (lf 105012756086796) (lf 1613893) (lf 1613893)) (node (lf 16443662547) (lf 9002857859474782650376) (lf 16443662547) (lf 16443662547))) (node (node (lf 13624500363) (lf 1117010366271782998) (lf 13624500363) (lf 13624500363)) (node (lf 127555698237576) (lf 7896161319033439420456) (lf 127555698237576) (lf 127555698237576)) (node (lf 62128917192783) (lf 114355585286180) (lf 62128917192783) (lf 62128917192783)) (node (lf 1056891) (lf 7674611227969055965204) (lf 1056891) (lf 1056891))) (node (node (lf 10134659219) (lf 864770299735310352) (lf 10134659219) (lf 10134659219)) (node (lf 29140480991253) (lf 105560632983604) (lf 29140480991253) (lf 29140480991253)) (node (lf 9003002017000365523092) (lf 1004410480989077554) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3359007) (lf 120952453464100) (lf 3359007) (lf 3359007))) (node (node (lf 51131384569877) (lf 7516618776) (lf 51131384569877) (lf 51131384569877)) (node (lf 136352328261800) (lf 981897974907617358) (lf 136352328261800) (lf 136352328261800)) (node (lf 6510321745) (lf 1098993770618060882) (lf 6510321745) (lf 6510321745)) (node (lf 3277139) (lf 9003056034351061729318) (lf 3277139) (lf 3277139)))) (node (node (node (lf 2483101701) (lf 981874339434151964) (lf 8117450201319434911804) (lf 2483101701)) (node (lf 88858040197222780681601030) (lf 864776897878818844) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 860229) (lf 1098955282677751820) (lf 860229) (lf 860229)) (node (lf 136355885498580) (lf 8559955859918876213260) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 10537279629) (lf 864770297587499024) (lf 10537279629) (lf 10537279629)) (node (lf 26941189349415) (lf 954858784151732270) (lf 26941189349415) (lf 26941189349415)) (node (lf 120410953392339) (lf 882810541465698342) (lf 120410953392339) (lf 120410953392339)) (node (lf 2056431) (lf 6936804515414115024916) (lf 2056431) (lf 2056431))) (node (node (lf 29139004465157) (lf 981863891120898064) (lf 29139004465157) (lf 29139004465157)) (node (lf 1499191) (lf 7516979252) (lf 1499191) (lf 1499191)) (node (lf 794709) (lf 1004413780195098684) (lf 794709) (lf 794709)) (node (lf 3244331) (lf 1044936275599491108) (lf 3244331) (lf 3244331))) (node (node (lf 6936696433977169445004) (lf 927847081589604376) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 138001260044443) (lf 981902372954128470) (lf 138001260044443) (lf 138001260044443)) (node (lf 7852564549) (lf 8117197971152999383048) (lf 7852564549) (lf 7852564549)) (node (lf 3514795) (lf 909824986230177840) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2617319431) (lf 105564055535668) (lf 9002956971651933814852) (lf 2617319431)) (node (lf 1384489) (lf 85770229252124) (lf 1384489) (lf 1384489)) (node (lf 14027415749) (lf 882786897200971796) (lf 14027415749) (lf 14027415749)) (node (lf 8121131113) (lf 1044912086343614476) (lf 8121131113) (lf 8121131113))) (node (node (lf 13892706443) (lf 6862945479326081286160) (lf 13892706443) (lf 13892706443)) (node (lf 62126769446959) (lf 9150449847353957941294) (lf 62126769446959) (lf 62126769446959)) (node (lf 5704933445) (lf 936842187357421610) (lf 5704933445) (lf 5704933445)) (node (lf 8657969217) (lf 8117450179329202356244) (lf 8657969217) (lf 8657969217))) (node (node (lf 5838921751) (lf 85769423388696) (lf 5838921751) (lf 5838921751)) (node (lf 35737953558581) (lf 864793389479493690) (lf 35737953558581) (lf 35737953558581)) (node (lf 138003542139091) (lf 1004418178778546244) (lf 138003542139091) (lf 138003542139091)) (node (lf 3522871) (lf 1098992666072973348) (lf 3522871) (lf 3522871))) (node (node (lf 1319055) (lf 981902372551442456) (lf 1319055) (lf 1319055)) (node (lf 68723570810909) (lf 122608163479612) (lf 68723570810909) (lf 68723570810909)) (node (lf 66528037642281) (lf 936823494652755976) (lf 66528037642281) (lf 66528037642281)) (node (lf 3449251) (lf 990895278289027120) (lf 3449251) (lf 3449251)))) (node (node (node (lf 79790579942186610048679940) (lf 1116994973108994106) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57727112224777) (lf 92365419610152) (lf 57727112224777) (lf 57727112224777)) (node (lf 1613965) (lf 105014500835364) (lf 1613965) (lf 1613965)) (node (lf 1153058410180968632) (lf 8560226075896518934540) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 114908697059465) (lf 819734300642934800) (lf 114908697059465) (lf 114908697059465)) (node (lf 102816619585683) (lf 837769590141796404) (lf 102816619585683) (lf 102816619585683)) (node (lf 51132995510293) (lf 111057050353712) (lf 51132995510293) (lf 51132995510293)) (node (lf 3326221) (lf 909818389160312868) (lf 3326221) (lf 3326221))) (node (node (lf 6107144219) (lf 837765192095219736) (lf 6107144219) (lf 6107144219)) (node (lf 66524816023593) (lf 954868680561950784) (lf 66524816023593) (lf 66524816023593)) (node (lf 68725987057693) (lf 1044957722653294666) (lf 68725987057693) (lf 68725987057693)) (node (lf 3522881) (lf 9002812839971183280166) (lf 3522881) (lf 3522881))) (node (node (lf 4362346525) (lf 7084306414808068325404) (lf 4362346525) (lf 4362346525)) (node (lf 35738222010417) (lf 1004413776705437704) (lf 35738222010417) (lf 35738222010417)) (node (lf 16040911023) (lf 1044909887320358920) (lf 16040911023) (lf 16040911023)) (node (lf 734172510832263184) (lf 1099005860212703280) (lf 734172510832263184) (lf 734172510832263184))))) (node (node (node (node (lf 1204357) (lf 116559171977240) (lf 7674728341350577111096) (lf 1204357)) (node (lf 29139809902597) (lf 85769423585308) (lf 29139809902597) (lf 29139809902597)) (node (lf 14228693124) (lf 860290892316508172) (lf 14228693124) (lf 14228693124)) (node (lf 16846315731) (lf 8117504215927661133832) (lf 16846315731) (lf 16846315731))) (node (node (lf 9887580933094851559428) (lf 10939662432) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 10994736874783047434250) (lf 963862685677174824) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6510223377) (lf 120959097602084) (lf 6510223377) (lf 6510223377)) (node (lf 1007735) (lf 882786895388868628) (lf 1007735) (lf 1007735))) (node (node (lf 12013723795) (lf 7896134284241535614992) (lf 12013723795) (lf 12013723795)) (node (lf 33538930286613) (lf 113256140750900) (lf 33538930286613) (lf 33538930286613)) (node (lf 14430134423) (lf 1098983324385181746) (lf 14430134423) (lf 14430134423)) (node (lf 3490079) (lf 846774590507466788) (lf 3490079) (lf 3490079))) (node (node (lf 85837127663781805736280076) (lf 954863182198259736) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 67623924949035) (lf 1117005965339525198) (lf 67623924949035) (lf 67623924949035)) (node (lf 942181) (lf 1044957723861254236) (lf 942181) (lf 942181)) (node (lf 3391835) (lf 6936777505910978658346) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4630618117) (lf 89620667662364) (lf 8560199080687033729084) (lf 4630618117)) (node (lf 100617059377319) (lf 927827291588378652) (lf 100617059377319) (lf 100617059377319)) (node (lf 663561) (lf 122605478903828) (lf 663561) (lf 663561)) (node (lf 8121147447) (lf 828739301008506892) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537246853) (lf 79172353589264) (lf 10537246853) (lf 10537246853)) (node (lf 96218744414351) (lf 95665833541678) (lf 96218744414351) (lf 96218744414351)) (node (lf 120410819158163) (lf 945860936248999974) (lf 120410819158163) (lf 120410819158163)) (node (lf 2023647) (lf 7748461254658811691028) (lf 2023647) (lf 2023647))) (node (node (lf 83418980840616371454885892) (lf 79173159485456) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 93696104730989123407855638) (lf 7600923349557583544374) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 696345) (lf 990895278490615868) (lf 696345) (lf 696345)) (node (lf 3457327) (lf 990895278289027108) (lf 3457327) (lf 3457327))) (node (node (lf 8117414157133615890572) (lf 105560632983576) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 9224227824150619963546) (lf 1117010363385905238) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16040927463) (lf 6567707497755597504520) (lf 16040927463) (lf 16040927463)) (node (lf 3375473) (lf 846777889042399280) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1122439) (lf 10939760692) (lf 8117504252211544850506) (lf 1122439)) (node (lf 57727112241189) (lf 783718697629237288) (lf 57727112241189) (lf 57727112241189)) (node (lf 1663173) (lf 936853735786283028) (lf 1663173) (lf 1663173)) (node (lf 136905775554793) (lf 7231952416195958210572) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 7600842263877932630150) (lf 756683909751963664) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 62125695639569) (lf 954858784957300782) (lf 62125695639569) (lf 62125695639569)) (node (lf 64327672045651) (lf 1044957720505810986) (lf 64327672045651) (lf 64327672045651)) (node (lf 3162371) (lf 8117504222524730900500) (lf 3162371) (lf 3162371))) (node (node (lf 14429642887) (lf 92362466721816) (lf 14429642887) (lf 14429642887)) (node (lf 35737953558569) (lf 963872581281824826) (lf 35737953558569) (lf 35737953558569)) (node (lf 9224371956933029675162) (lf 1044942878508122180) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3359035) (lf 1099005860212703268) (lf 3359035) (lf 3359035))) (node (node (lf 1269903) (lf 117656066375704) (lf 1269903) (lf 1269903)) (node (lf 12685107357) (lf 1004384089891045384) (lf 12685107357) (lf 12685107357)) (node (lf 16644907238) (lf 747672308155727880) (lf 16644907238) (lf 16644907238)) (node (lf 3391869) (lf 990899676335603760) (lf 3391869) (lf 3391869)))) (node (node (node (lf 79174032212100) (lf 105564055928896) (lf 79174032212100) (lf 79174032212100)) (node (lf 57728185999369) (lf 819747497601056808) (lf 57728185999369) (lf 57728185999369)) (node (lf 12322920488879407095822) (lf 14965669924) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 8389615707) (lf 801722100888141844) (lf 8389615707) (lf 8389615707))) (node (node (lf 720655664502898824) (lf 79171280076816) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 837769598262853778) (lf 100062001020980) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 121510330785941) (lf 122609640030256) (lf 121510330785941) (lf 121510330785941)) (node (lf 3522833) (lf 1044926379994693668) (lf 3522833) (lf 3522833))) (node (node (lf 10537361555) (lf 981880382318559256) (lf 10537361555) (lf 10537361555)) (node (lf 94300641436780481776877608) (lf 963875880890449984) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 14832853205) (lf 990906273606893648) (lf 14832853205) (lf 14832853205)) (node (lf 3293509) (lf 8560118003799113007142) (lf 3293509) (lf 3293509))) (node (node (lf 6509830169) (lf 756690505747988508) (lf 6509830169) (lf 6509830169)) (node (lf 96718788228421268288176160) (lf 1004418174752014344) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 13577380161132323209296) (lf 9002812823478508863496) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 837759150552727568) (lf 7748461271151486107698) (lf 837759150552727568) (lf 837759150552727568))))) (node (node (node (node (lf 1335431) (lf 10939662360) (lf 7674755362948341383224) (lf 1335431)) (node (lf 88255274414891845003001860) (lf 7084387479601361141788) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15436792014) (lf 936825694683004940) (lf 15436792014) (lf 15436792014)) (node (lf 2007157) (lf 9003056017858387312648) (lf 2007157) (lf 2007157))) (node (node (lf 1206980094371930116) (lf 10939760752) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 12550758539) (lf 92366493712424) (lf 12550758539) (lf 12550758539)) (node (lf 14027440272) (lf 134153237332004) (lf 14027440272) (lf 14027440272)) (node (lf 909407) (lf 1098959680723877908) (lf 909407) (lf 909407))) (node (node (lf 14161436819) (lf 8043735258429244735504) (lf 14161436819) (lf 14161436819)) (node (lf 64325255864341) (lf 116554675683380) (lf 64325255864341) (lf 64325255864341)) (node (lf 8120885333) (lf 1004413779926663224) (lf 8120885333) (lf 8120885333)) (node (lf 3260709) (lf 1044932977064558628) (lf 3260709) (lf 3260709))) (node (node (lf 103914386186389) (lf 1116992771199516696) (lf 103914386186389) (lf 103914386186389)) (node (lf 94905178124558541550600218) (lf 963886876812034132) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 106994141370981130044981282) (lf 1099005865245966440) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3277149) (lf 7674728333653995716650) (lf 3277149) (lf 3277149)))) (node (node (node (lf 9463472261) (lf 837761900606865448) (lf 9002947960054632546364) (lf 9463472261)) (node (lf 127005875314855) (lf 954848890426392604) (lf 127005875314855) (lf 127005875314855)) (node (lf 12175256455500754599946) (lf 105013292957716) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16712130775) (lf 8560036924712169029644) (lf 16712130775) (lf 16712130775))) (node (node (lf 3154255887) (lf 7084252365015470014480) (lf 3154255887) (lf 3154255887)) (node (lf 1071961176664260774) (lf 9150404811357684154414) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 133605092909203) (lf 1044957720237375526) (lf 133605092909203) (lf 133605092909203)) (node (lf 9445859000902036996286) (lf 7231970434992514236436) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 85771907383428) (lf 756690501989793816) (lf 85771907383428) (lf 85771907383428)) (node (lf 100617327796375) (lf 9150449851752004452406) (lf 100617327796375) (lf 100617327796375)) (node (lf 8120967193) (lf 909834889686761540) (lf 8120967193) (lf 8120967193)) (node (lf 3195187) (lf 945863679390810148) (lf 3195187) (lf 3195187))) (node (node (lf 221199) (lf 113256140750872) (lf 221199) (lf 221199)) (node (lf 35738222026781) (lf 1117012562409160794) (lf 35738222026781) (lf 35738222026781)) (node (lf 1958119) (lf 8117233999950018412552) (lf 1958119) (lf 1958119)) (node (lf 3506545) (lf 945857082320945200) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1237127) (lf 981884785264377910) (lf 8560280156475442823248) (lf 1237127)) (node (lf 31338833174537) (lf 783718701655769128) (lf 31338833174537) (lf 31338833174537)) (node (lf 14832771269) (lf 1004418175557320724) (lf 14832771269) (lf 14832771269)) (node (lf 141303956283577) (lf 7231970430594467725324) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 26939175854089) (lf 6715398548333900709904) (lf 26939175854089) (lf 26939175854089)) (node (lf 1466419) (lf 963865985285799982) (lf 1466419) (lf 1466419)) (node (lf 64327135158293) (lf 105015708942384) (lf 64327135158293) (lf 64327135158293)) (node (lf 3326211) (lf 9002956945263654748180) (lf 3326211) (lf 3326211))) (node (node (lf 1677893641) (lf 954855485616750616) (lf 1677893641) (lf 1677893641)) (node (lf 66524279136297) (lf 102262903668794) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332555817045) (lf 1098986069003329604) (lf 53332555817045) (lf 53332555817045)) (node (lf 3522875) (lf 828753594659766310) (lf 3522875) (lf 3522875))) (node (node (lf 1564823) (lf 7516979224) (lf 1564823) (lf 1564823)) (node (lf 516155) (lf 1004393985495842824) (lf 516155) (lf 516155)) (node (lf 16644907176) (lf 8560036922513145774088) (lf 16644907176) (lf 16644907176)) (node (lf 3383707) (lf 990902974870536240) (lf 3383707) (lf 3383707)))) (node (node (node (lf 92368641532036) (lf 113260637192270) (lf 92368641532036) (lf 92368641532036)) (node (lf 128105521160359) (lf 837761897184313384) (lf 128105521160359) (lf 128105521160359)) (node (lf 16040714443) (lf 105015977410596) (lf 16040714443) (lf 16040714443)) (node (lf 16846315707) (lf 936830091722522644) (lf 16846315707) (lf 16846315707))) (node (node (lf 936836693155233928) (lf 7822239221555506102288) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 8929061901273685835922) (lf 954865381221548084) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 134705007206597) (lf 127556167467056) (lf 134705007206597) (lf 134705007206597)) (node (lf 3326229) (lf 1044928579017981988) (lf 3326229) (lf 3326229))) (node (node (lf 12550627475) (lf 95665833492504) (lf 12550627475) (lf 12550627475)) (node (lf 136902151184567) (lf 105561438552128) (lf 136902151184567) (lf 136902151184567)) (node (lf 1826911) (lf 1044957723055947856) (lf 1826911) (lf 1826911)) (node (lf 3244363) (lf 8560136018197622521894) (lf 3244363) (lf 3244363))) (node (node (lf 10805813393) (lf 7084333436405832597532) (lf 10805813393) (lf 10805813393)) (node (lf 869299194305118368) (lf 1044957718224109576) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 111225898279995991730552880) (lf 7748461248061741924360) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 963859940119330832) (lf 9002857882564526833714) (lf 963859940119330832) (lf 963859940119330832)))))) (node (node (node (node (node (lf 90117) (lf 89619862355984) (lf 9003001997752602951730) (lf 90117)) (node (lf 303139) (lf 783712105391308828) (lf 303139) (lf 303139)) (node (lf 565315) (lf 122604942032908) (lf 565315) (lf 565315)) (node (lf 7718199347) (lf 7674692286165279014920) (lf 7718199347) (lf 7718199347))) (node (node (lf 5033517067) (lf 116559172075604) (lf 5033517067) (lf 5033517067)) (node (lf 127554691580040) (lf 9150449844055423057960) (lf 127554691580040) (lf 127554691580040)) (node (lf 6510223439) (lf 111057050353700) (lf 6510223439) (lf 6510223439)) (node (lf 114852675792889672658288700) (lf 8560036929110215540756) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5570224147) (lf 9150422809263519252496) (lf 5570224147) (lf 5570224147)) (node (lf 33538661834789) (lf 954868679756480564) (lf 33538661834789) (lf 33538661834789)) (node (lf 990909030104334484) (lf 860288695843356722) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3440925) (lf 111055640854564) (lf 3440925) (lf 3440925))) (node (node (lf 1286173) (lf 117653515960344) (lf 1286173) (lf 1286173)) (node (lf 136352328261814) (lf 954876379022393422) (lf 136352328261814) (lf 136352328261814)) (node (lf 1827035) (lf 1004423677276291154) (lf 1827035) (lf 1827035)) (node (lf 3490127) (lf 8560226090190170095654) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1089541) (lf 819744752848519196) (lf 9002956965054864048184) (lf 1089541)) (node (lf 56628003282983) (lf 7822284264148849655836) (lf 56628003282983) (lf 56628003282983)) (node (lf 663621) (lf 1044940126306500620) (lf 663621) (lf 663621)) (node (lf 112434676557187077582389332) (lf 6936642381429482881036) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1155211) (lf 79168327057424) (lf 1155211) (lf 1155211)) (node (lf 1548429) (lf 819750793317351470) (lf 1548429) (lf 1548429)) (node (lf 102157552558725185994768402) (lf 860285396503117862) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2105567) (lf 7748434233061047418900) (lf 2105567) (lf 2105567))) (node (node (lf 29139004497941) (lf 963849492611383312) (lf 29139004497941) (lf 29139004497941)) (node (lf 93089501971846011145191444) (lf 119853210615860) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 991319) (lf 882808887433527356) (lf 991319) (lf 991319)) (node (lf 3424553) (lf 936849882931986468) (lf 3424553) (lf 3424553))) (node (node (lf 121506572181645) (lf 102262098051096) (lf 121506572181645) (lf 121506572181645)) (node (lf 138001394393243) (lf 1117009263874277460) (lf 138001394393243) (lf 138001394393243)) (node (lf 7852597349) (lf 7231754255613330292744) (lf 7852597349) (lf 7852597349)) (node (lf 3440993) (lf 828760191729549360) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13221666949) (lf 92369916493864) (lf 8560226106682844512324) (lf 13221666949)) (node (lf 8486285992611741450374) (lf 981870488995971100) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13893197963) (lf 846758100181942292) (lf 13893197963) (lf 13893197963)) (node (lf 16577781943) (lf 882782497342357516) (lf 16577781943) (lf 16577781943))) (node (node (lf 11745239183) (lf 702640715028725776) (lf 11745239183) (lf 11745239183)) (node (lf 26941189333009) (lf 7896071250339426730030) (lf 26941189333009) (lf 26941189333009)) (node (lf 1089990970954113170) (lf 882810541734133802) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 8658034801) (lf 9002857866071852417044) (lf 8658034801) (lf 8658034801))) (node (node (lf 116558702747780) (lf 963856087935844376) (lf 116558702747780) (lf 116558702747780)) (node (lf 9076653869361651826838) (lf 100063075106870) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825608357357961242) (lf 1004417079266902084) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3359031) (lf 945870276460675108) (lf 3359031) (lf 3359031))) (node (node (lf 86441664369572614215221262) (lf 116555749425176) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 35738221977629) (lf 136347764326496) (lf 35738221977629) (lf 35738221977629)) (node (lf 1908841) (lf 828737101985251336) (lf 1908841) (lf 1908841)) (node (lf 3309941) (lf 909830483788398640) (lf 3309941) (lf 3309941)))) (node (node (node (lf 1677860873) (lf 927843788759089210) (lf 1677860873) (lf 1677860873)) (node (lf 57727649128485) (lf 864783491727261736) (lf 57727649128485) (lf 57727649128485)) (node (lf 1712269) (lf 1044916484390510612) (lf 1712269) (lf 1712269)) (node (lf 1153058410315284664) (lf 7674755338759085572108) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 82209907429036952849072140) (lf 783705507516235792) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 63225878470707) (lf 1116988373153480750) (lf 63225878470707) (lf 63225878470707)) (node (lf 5704818709) (lf 107758515421232) (lf 5704818709) (lf 5704818709)) (node (lf 3244301) (lf 828753594659684388) (lf 3244301) (lf 3244301))) (node (node (lf 1946378259) (lf 92367298560024) (lf 1946378259) (lf 1946378259)) (node (lf 31339638497305) (lf 927847083871420480) (lf 31339638497305) (lf 31339638497305)) (node (lf 68725718605853) (lf 990902975072010314) (lf 68725718605853) (lf 68725718605853)) (node (lf 3440961) (lf 1098969576328527910) (lf 3440961) (lf 3440961))) (node (node (lf 1318945) (lf 136347764326424) (lf 1318945) (lf 1318945)) (node (lf 1564855) (lf 882810539452432392) (lf 1564855) (lf 1564855)) (node (lf 7584210991) (lf 882780298319101960) (lf 7584210991) (lf 7584210991)) (node (lf 3539327) (lf 1098992666072973360) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 77978150488493595035746308) (lf 10939170840) (lf 8117414170323392626744) (lf 77978150488493595035746308)) (node (lf 1368227) (lf 954848888547082268) (lf 1368227) (lf 1368227)) (node (lf 6778691653) (lf 122604942131212) (lf 6778691653) (lf 6778691653)) (node (lf 16443662515) (lf 7674728314962298044424) (lf 16443662515) (lf 16443662515))) (node (node (lf 7453250302387237781643) (lf 117658683932758) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1400875) (lf 954855486422417448) (lf 1400875) (lf 1400875)) (node (lf 53331750412305) (lf 122609505796132) (lf 53331750412305) (lf 53331750412305)) (node (lf 1056887) (lf 801722100888240148) (lf 1056887) (lf 1056887))) (node (node (lf 10403094675) (lf 864770300809052176) (lf 10403094675) (lf 10403094675)) (node (lf 64324987412517) (lf 1116998268757737524) (lf 64324987412517) (lf 64324987412517)) (node (lf 1098999269653250196) (lf 1004413779524010034) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3408159) (lf 127550328537124) (lf 3408159) (lf 3408159))) (node (node (lf 51131384569869) (lf 136347495333912) (lf 51131384569869) (lf 51131384569869)) (node (lf 1531963) (lf 113257214640206) (lf 1531963) (lf 1531963)) (node (lf 106390194929471084095471648) (lf 1099000918718709842) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3293523) (lf 909820588183650346) (lf 3293523) (lf 3293523)))) (node (node (node (lf 4630585349) (lf 89620667432988) (lf 8560172059089269456956) (lf 4630585349)) (node (lf 88859811120685952419553314) (lf 864776898684125212) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 565257) (lf 1099000914021089292) (lf 565257) (lf 565257)) (node (lf 16645005554) (lf 9002677717688710758412) (lf 16645005554) (lf 16645005554))) (node (node (lf 10537279629) (lf 954842291477086224) (lf 10537279629) (lf 10537279629)) (node (lf 26941189316623) (lf 981880382318608430) (lf 26941189316623) (lf 26941189316623)) (node (lf 133605092925651) (lf 1004413778718703654) (lf 133605092925651) (lf 133605092925651)) (node (lf 2056415) (lf 7231952420594004721684) (lf 2056415) (lf 2056415))) (node (node (lf 46732801187861) (lf 981863891926204432) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339772796967) (lf 136347495694388) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120967253) (lf 936853738470637628) (lf 8120967253) (lf 8120967253)) (node (lf 3309867) (lf 1098979471933243428) (lf 3309867) (lf 3309867))) (node (node (lf 8117288054694580748428) (lf 954868679756480536) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 7010609527555859234970) (lf 9150566962934502342742) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7852564517) (lf 9002641686692668473352) (lf 7852564517) (lf 7852564517)) (node (lf 3162467) (lf 936846584397054000) (lf 3162467) (lf 3162467)))) (node (node (node (lf 9597689991) (lf 119857706909748) (lf 8560280149878373056580) (lf 9597689991)) (node (lf 26940786663461) (lf 1116978477548830748) (lf 26940786663461) (lf 26940786663461)) (node (lf 14832771275) (lf 1004410478975811604) (lf 14832771275) (lf 14832771275)) (node (lf 66528306077753) (lf 1098955282677366796) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 11745222791) (lf 7084306408210998558736) (lf 11745222791) (lf 11745222791)) (node (lf 62125695688721) (lf 864786794288775214) (lf 62125695688721) (lf 62125695688721)) (node (lf 7852433491) (lf 990885382885965866) (lf 7852433491) (lf 7852433491)) (node (lf 8657838145) (lf 9002893894868871446548) (lf 8657838145) (lf 8657838145))) (node (node (lf 12282159251) (lf 1116978477548142616) (lf 12282159251) (lf 12282159251)) (node (lf 31339772813353) (lf 864793390553235514) (lf 31339772813353) (lf 31339772813353)) (node (lf 138003407855819) (lf 990899682979577924) (lf 138003407855819) (lf 138003407855819)) (node (lf 3211577) (lf 1044950569250865188) (lf 3211577) (lf 3211577))) (node (node (lf 1564833) (lf 117654187327512) (lf 1564833) (lf 1564833)) (node (lf 11658900736126696767516) (lf 860264503768612872) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 7584161833) (lf 990866690986508296) (lf 7584161833) (lf 7584161833)) (node (lf 3187075) (lf 1044938474622779440) (lf 3187075) (lf 3187075)))) (node (node (node (lf 92918464454791) (lf 102265521143866) (lf 92918464454791) (lf 92918464454791)) (node (lf 31339370061833) (lf 92366493351976) (lf 31339370061833) (lf 31339370061833)) (node (lf 1810573) (lf 105014769303588) (lf 1810573) (lf 1810573)) (node (lf 2056315) (lf 9002947933666353479692) (lf 2056315) (lf 2056315))) (node (node (lf 88520417976457) (lf 837748699420852240) (lf 88520417976457) (lf 88520417976457)) (node (lf 133603213631667) (lf 864791188308672564) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327672045589) (lf 114362027737136) (lf 64327672045589) (lf 64327672045589)) (node (lf 3375377) (lf 936839987327189028) (lf 3375377) (lf 3375377))) (node (node (lf 3959644179) (lf 864786790262095896) (lf 3959644179) (lf 3959644179)) (node (lf 66524816023577) (lf 954868681635692608) (lf 66524816023577) (lf 66524816023577)) (node (lf 68725718556701) (lf 1098989372571549770) (lf 68725718556701) (lf 68725718556701)) (node (lf 3547567) (lf 6936804525309719674918) (lf 3547567) (lf 3547567))) (node (node (lf 6509830173) (lf 7822176177757792567324) (lf 6509830173) (lf 6509830173)) (node (lf 96716463925156082222497824) (lf 936823495659749384) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16040714415) (lf 1098953083654111240) (lf 16040714415) (lf 16040714415)) (node (lf 756694357259911184) (lf 6936804531906789441586) (lf 756694357259911184) (lf 756694357259911184))))) (node (node (node (node (lf 1335429) (lf 117658683621400) (lf 7748515317645549535288) (lf 1335429)) (node (lf 10773132748219717271556) (lf 85770228891676) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 15503909071) (lf 882810539720867852) (lf 15503909071) (lf 15503909071)) (node (lf 16846315699) (lf 8560226073697495678984) (lf 16846315699) (lf 16846315699))) (node (node (lf 1206973497100812292) (lf 136350381572192) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 10994736881380117200906) (lf 963862687556223016) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 7583965201) (lf 120952655151140) (lf 7583965201) (lf 7583965201)) (node (lf 1007727) (lf 936830091722620948) (lf 1007727) (lf 1007727))) (node (node (lf 14161207443) (lf 927820694518611984) (lf 14161207443) (lf 14161207443)) (node (lf 64325524332597) (lf 113257214492724) (lf 64325524332597) (lf 64325524332597)) (node (lf 1108007568553951382) (lf 882810542673657912) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3178789) (lf 882803388063301668) (lf 3178789) (lf 3178789))) (node (node (lf 85837127663780156267462668) (lf 963870381587218456) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 67623924883483) (lf 8043744303011894837332) (lf 67623924883483) (lf 67623924883483)) (node (lf 876647) (lf 1098999268176199772) (lf 876647) (lf 876647)) (node (lf 3490139) (lf 7674647268860702900266) (lf 3490139) (lf 3490139)))) (node (node (node (lf 2483200005) (lf 783718705078321192) (lf 7748569363040101335100) (lf 2483200005)) (node (lf 96218610196615) (lf 7896161312436369653788) (lf 96218610196615) (lf 96218610196615)) (node (lf 7047094281) (lf 860278798225293332) (lf 7047094281) (lf 7047094281)) (node (lf 7986667575) (lf 882782497342259212) (lf 7986667575) (lf 7986667575))) (node (node (lf 1155205) (lf 1116971880478343184) (lf 1155205) (lf 1155205)) (node (lf 131403384971431) (lf 7084369475098456277038) (lf 131403384971431) (lf 131403384971431)) (node (lf 133604958691475) (lf 990896932522786854) (lf 133604958691475) (lf 133604958691475)) (node (lf 2023615) (lf 8117396136133673811988) (lf 2023615) (lf 2023615))) (node (node (lf 83418980840616371656237060) (lf 1116971880479064080) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 101717107957927) (lf 7822284278442500816950) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120868889) (lf 1004423675799896124) (lf 8120868889) (lf 8120868889)) (node (lf 3506479) (lf 1044938474622779428) (lf 3506479) (lf 3506479))) (node (node (lf 270363) (lf 1116998268757737496) (lf 270363) (lf 270363)) (node (lf 9224227823600260169882) (lf 117656066457686) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16577798375) (lf 6789068426640514777096) (lf 16577798375) (lf 16577798375)) (node (lf 3408241) (lf 882806686598234160) (lf 3408241) (lf 3408241)))) (node (node (node (lf 11208351879) (lf 837769597188259894) (lf 9002947967751213940810) (lf 11208351879)) (node (lf 31339370061863) (lf 7084333443002902364200) (lf 31339370061863) (lf 31339370061863)) (node (lf 13624713357) (lf 936830092729516052) (lf 13624713357) (lf 13624713357)) (node (lf 136905775554745) (lf 7674674273965792755724) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1187857) (lf 9150341744470226436112) (lf 1187857) (lf 1187857)) (node (lf 62126769446929) (lf 954858786031042606) (lf 62126769446929) (lf 62126769446929)) (node (lf 51132995624981) (lf 1098983323848310826) (lf 51132995624981) (lf 51132995624981)) (node (lf 3285391) (lf 8560226080294565445652) (lf 3285391) (lf 3285391))) (node (node (lf 14429905047) (lf 819747494782369816) (lf 14429905047) (lf 14429905047)) (node (lf 35737953558553) (lf 981886980865081402) (lf 35737953558553) (lf 35737953558553)) (node (lf 9224371956933029609626) (lf 1044942872669577284) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3391803) (lf 6936741474914936373286) (lf 3391803) (lf 3391803))) (node (node (lf 1564827) (lf 119853210615832) (lf 1564827) (lf 1564827)) (node (lf 12953559197) (lf 105012487553032) (lf 12953559197) (lf 12953559197)) (node (lf 136355080093864) (lf 6789149491433807593480) (lf 136355080093864) (lf 136355080093864)) (node (lf 3416479) (lf 1044942872669356080) (lf 3416479) (lf 3416479)))) (node (node (node (lf 756683911430455428) (lf 1116998271643877440) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 89462576903014139050622984) (lf 9150404808059149271080) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 14027448523) (lf 105015306240036) (lf 14027448523) (lf 14027448523)) (node (lf 8389615675) (lf 828743699055018004) (lf 8389615675) (lf 8389615675))) (node (node (lf 7674566190327676371080) (lf 79172353818640) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1089973376620322978) (lf 100063074762804) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 134704470319301) (lf 120959097602096) (lf 134704470319301) (lf 134704470319301)) (node (lf 3178773) (lf 1098969576328445988) (lf 3178773) (lf 3178773))) (node (node (lf 10537361547) (lf 95663954444312) (lf 10537361547) (lf 10537361547)) (node (lf 94300641405253634983526424) (lf 981890278326222912) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 14832853149) (lf 1004423677142073424) (lf 14832853149) (lf 14832853149)) (node (lf 3342661) (lf 7231970444888118886438) (lf 3342661) (lf 3342661))) (node (node (lf 4362346513) (lf 756690506821730332) (lf 4362346513) (lf 4362346513)) (node (lf 96718788228421268019740704) (lf 990896930509520904) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 13577380161132323209264) (lf 6936804508817045258248) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 864780748316999696) (lf 9002839868166017318962) (lf 864780748316999696) (lf 864780748316999696))))) (node (node (node (node (lf 1204363) (lf 136350381572120) (lf 7748569360841078079544) (lf 1204363)) (node (lf 10773348927598900822020) (lf 837755299040804892) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14362984582) (lf 1004417075508805644) (lf 14362984582) (lf 14362984582)) (node (lf 68727597867093) (lf 666609713080860684) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9731940491) (lf 136350381604984) (lf 9731940491) (lf 9731940491)) (node (lf 837765199679471754) (lf 1116985074618466344) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1728595) (lf 134148203995172) (lf 1728595) (lf 1728595)) (node (lf 115457138689183988937637950) (lf 6789203541226405904404) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 7748434236364146507923) (lf 954842292282884112) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33538661720085) (lf 116555749425204) (lf 33538661720085) (lf 33538661720085)) (node (lf 5839167513) (lf 936849883938816056) (lf 5839167513) (lf 5839167513)) (node (lf 3309861) (lf 1098976173398310948) (lf 3309861) (lf 3309861))) (node (node (lf 121506572230805) (lf 864793387331960856) (lf 121506572230805) (lf 121506572230805)) (node (lf 103916399648939) (lf 981901273442500692) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990887) (lf 5460866824533992112136) (lf 1990887) (lf 1990887)) (node (lf 3342685) (lf 7674755355251759988778) (lf 3342685) (lf 3342685)))) (node (node (node (lf 10000343173) (lf 864783498371137576) (lf 8560280145480326545468) (lf 10000343173)) (node (lf 100617059360903) (lf 954848891231698972) (lf 100617059360903) (lf 100617059360903)) (node (lf 12175328513094792527882) (lf 122605479002132) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16712130743) (lf 7674611223571009454092) (lf 16712130743) (lf 16712130743))) (node (node (lf 5301739535) (lf 7822122127965194256400) (lf 5301739535) (lf 5301739535)) (node (lf 1071961176664260750) (lf 837765194645454894) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1089990970954121427) (lf 1098983323579875366) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 8658067577) (lf 7453331363877431509012) (lf 8658067577) (lf 8658067577))) (node (node (lf 954848892909928580) (lf 783712100156669976) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135801968418983) (lf 927841585239539766) (lf 135801968418983) (lf 135801968418983)) (node (lf 991257) (lf 909834883244310596) (lf 991257) (lf 991257)) (node (lf 3227955) (lf 1044942872669356068) (lf 3227955) (lf 3227955))) (node (node (lf 778267) (lf 113257214492696) (lf 778267) (lf 778267)) (node (lf 68723839311931) (lf 119855089713242) (lf 68723839311931) (lf 68723839311931)) (node (lf 16040911015) (lf 9002677715489687502856) (lf 16040911015) (lf 16040911015)) (node (lf 3539313) (lf 990893079265738800) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1368199) (lf 100066497658934) (lf 9003002014245277368400) (lf 1368199)) (node (lf 57728185999399) (lf 9150368779262130241576) (lf 57728185999399) (lf 57728185999399)) (node (lf 1712325) (lf 990896931314827284) (lf 1712325) (lf 1712325)) (node (lf 136905641238713) (lf 7674692288364302270476) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 26939175837705) (lf 7084333429808762830864) (lf 26939175837705) (lf 26939175837705)) (node (lf 32439284441139) (lf 981880382721572910) (lf 32439284441139) (lf 32439284441139)) (node (lf 6241820741) (lf 101161445556272) (lf 6241820741) (lf 6241820741)) (node (lf 3350935) (lf 8560280123490093989908) (lf 3350935) (lf 3350935))) (node (node (lf 3825410069) (lf 963862685005709336) (lf 3825410069) (lf 3825410069)) (node (lf 66524279136281) (lf 1116994970223247418) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725987057755) (lf 1099000917779185732) (lf 68725987057755) (lf 68725987057755)) (node (lf 3277117) (lf 846767993437683750) (lf 3277117) (lf 3277117))) (node (node (lf 1826967) (lf 136347495694360) (lf 1826967) (lf 1826967)) (node (lf 516151) (lf 105012487651336) (lf 516151) (lf 516151)) (node (lf 8255266891) (lf 7453250292487068925960) (lf 8255266891) (lf 8255266891)) (node (lf 3408255) (lf 1098989367538040880) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1138699) (lf 113260637323342) (lf 1138699) (lf 1138699)) (node (lf 128104447402121) (lf 837761897989619752) (lf 128104447402121) (lf 128104447402121)) (node (lf 13893197967) (lf 122608163455012) (lf 13893197967) (lf 13893197967)) (node (lf 16846119099) (lf 945837291111481364) (lf 16846119099) (lf 16846119099))) (node (node (lf 936836693155217544) (lf 819734303461523472) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 33538930286643) (lf 102261024309300) (lf 33538930286643) (lf 33538930286643)) (node (lf 121510330671253) (lf 127558314950704) (lf 121510330671253) (lf 121510330671253)) (node (lf 3408153) (lf 97859890708516) (lf 3408153) (lf 3408153))) (node (node (lf 14698111123) (lf 100059182432280) (lf 14698111123) (lf 14698111123)) (node (lf 136901614297257) (lf 1116998268758130752) (lf 136901614297257) (lf 136901614297257)) (node (lf 794719) (lf 1098992671106433104) (lf 794719) (lf 794719)) (node (lf 3260747) (lf 9002857875967457067046) (lf 3260747) (lf 3260747))) (node (node (lf 12953329821) (lf 7822203199355556839452) (lf 12953329821) (lf 12953329821)) (node (lf 1153027620231151800) (lf 860268902083624972) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 13577380161131920359472) (lf 8117396129536604045320) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 981874338628845584) (lf 7674728338052042227762) (lf 981874338628845584) (lf 981874338628845584)))))) (node (node (node (node (node (lf 155653) (lf 89620666875928) (lf 9003056040948131495986) (lf 155653)) (node (lf 319523) (lf 819740897712701468) (lf 319523) (lf 319523)) (node (lf 614467) (lf 860278797688422412) (lf 614467) (lf 614467)) (node (lf 16577896691) (lf 8117414143935113560072) (lf 16577896691) (lf 16577896691))) (node (node (lf 11476770955) (lf 116554675683395) (lf 11476770955) (lf 11476770955)) (node (lf 1044936279962468488) (lf 864783495753891880) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 7583965263) (lf 122609103093796) (lf 7583965263) (lf 7583965263)) (node (lf 14020102025499227422780) (lf 9002758786880050085908) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 5570256915) (lf 7822284257551779889168) (lf 5570256915) (lf 5570256915)) (node (lf 33538661834773) (lf 981890277923356724) (lf 33538661834773) (lf 33538661834773)) (node (lf 1098999269653364884) (lf 860290894866645042) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3490077) (lf 114354578391076) (lf 3490077) (lf 3490077))) (node (node (lf 33537050976269) (lf 119852807651352) (lf 33537050976269) (lf 33537050976269)) (node (lf 136351858475176) (lf 963883576398102606) (lf 136351858475176) (lf 136351858475176)) (node (lf 1827031) (lf 1044950569250971730) (lf 1827031) (lf 1827031)) (node (lf 3162451) (lf 8560235097389424853030) (lf 3162451) (lf 3162451)))) (node (node (node (lf 872488965) (lf 837759151358033948) (lf 7674728343549600366652) (lf 872488965)) (node (lf 30239724199943) (lf 8043645193033766928412) (lf 30239724199943) (lf 30239724199943)) (node (lf 7047094341) (lf 1044912086343999500) (lf 7047094341) (lf 7047094341)) (node (lf 112434528969722038816768052) (lf 7231790286609372577804) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 9731940485) (lf 819734300642705424) (lf 9731940485) (lf 9731940485)) (node (lf 12617859212) (lf 837765192095268910) (lf 12617859212) (lf 12617859212)) (node (lf 102158438002440724053245970) (lf 860288695038050342) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2105535) (lf 8560090972305744085012) (lf 2105535) (lf 2105535))) (node (node (lf 46731190542357) (lf 9150548910053085855760) (lf 46731190542357) (lf 46731190542357)) (node (lf 93091568025198314593337364) (lf 119854284357684) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 712729) (lf 1004410481660166204) (lf 712729) (lf 712729)) (node (lf 3162411) (lf 945857082320945188) (lf 3162411) (lf 3162411))) (node (node (lf 121508719730837) (lf 1116994970222805016) (lf 121508719730837) (lf 121508719730837)) (node (lf 138001260109995) (lf 116556554829908) (lf 138001260109995) (lf 138001260109995)) (node (lf 7047258181) (lf 7453115184498247565320) (lf 7047258181) (lf 7047258181)) (node (lf 3473761) (lf 846774590507466800) (lf 3473761) (lf 3473761)))) (node (node (node (lf 882786900221427845) (lf 95668451147822) (lf 9002947964452679057476) (lf 882786900221427845)) (node (lf 8486322021408760414342) (lf 85769423945756) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14698504331) (lf 1004406080929234964) (lf 14698504331) (lf 14698504331)) (node (lf 16577650871) (lf 936825693676109836) (lf 16577650871) (lf 16577650871))) (node (node (lf 13892722831) (lf 6420223621556246741008) (lf 13892722831) (lf 13892722831)) (node (lf 62125695688745) (lf 864786792409727022) (lf 62125695688745) (lf 62125695688745)) (node (lf 1744981) (lf 882798991828877354) (lf 1744981) (lf 1744981)) (node (lf 8658034785) (lf 7674728321559367811092) (lf 8658034785) (lf 8658034785))) (node (node (lf 1237015) (lf 981870486713761816) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 1116992771199860790) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608357357895706) (lf 945863686705791044) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3408183) (lf 990906273405468708) (lf 3408183) (lf 3408183))) (node (node (lf 1319067) (lf 1117009263874179096) (lf 1319067) (lf 1319067)) (node (lf 68723839311925) (lf 136347764326512) (lf 68723839311925) (lf 68723839311925)) (node (lf 7047258153) (lf 846751500763168776) (lf 7047258153) (lf 7047258153)) (node (lf 3342709) (lf 936852081955274800) (lf 3342709) (lf 3342709)))) (node (node (node (lf 2751602697) (lf 102265520914490) (lf 2751602697) (lf 2751602697)) (node (lf 31338833158153) (lf 954855485616848936) (lf 31338833158153) (lf 31338833158153)) (node (lf 1810629) (lf 1044957719029415956) (lf 1810629) (lf 1810629)) (node (lf 1121531563521933496) (lf 7748569336651822268428) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 82209907429036952849072136) (lf 9150368766067990708240) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 92487031301390908245950482) (lf 95665834033198) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 7852433429) (lf 122608700391472) (lf 7852433429) (lf 7852433429)) (node (lf 3260685) (lf 846767993437601828) (lf 3260685) (lf 3260685))) (node (node (lf 1946378251) (lf 95661001654296) (lf 1946378251) (lf 1946378251)) (node (lf 66524279119897) (lf 7896161332227578953792) (lf 66524279119897) (lf 66524279119897)) (node (lf 68725987057749) (lf 1004423676739420234) (lf 68725987057749) (lf 68725987057749)) (node (lf 3473729) (lf 6936777503711955402790) (lf 3473729) (lf 3473729))) (node (node (lf 2214830105) (lf 6420223628153316507676) (lf 2214830105) (lf 2214830105)) (node (lf 1564847) (lf 882780300131205128) (lf 1564847) (lf 1564847)) (node (lf 7449731119) (lf 936823494652854280) (lf 7449731119) (lf 7449731119)) (node (lf 102265520676922) (lf 1044956066809086000) (lf 102265520676922) (lf 102265520676922))))) (node (node (node (node (lf 1106053) (lf 100066497314840) (lf 8560136028093227171896) (lf 1106053)) (node (lf 1400995) (lf 981870486713958428) (lf 1400995) (lf 1400995)) (node (lf 11953940565910645915652) (lf 860285394758287372) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577880275) (lf 8560172030501967134728) (lf 16577880275) (lf 16577880275))) (node (node (lf 1155085) (lf 119857706958938) (lf 1155085) (lf 1155085)) (node (lf 58827831894059) (lf 954855487496159272) (lf 58827831894059) (lf 58827831894059)) (node (lf 62127843434513) (lf 115461539381284) (lf 62127843434513) (lf 62127843434513)) (node (lf 1056879) (lf 828743699055116308) (lf 1056879) (lf 1056879))) (node (node (lf 12013707411) (lf 9150449830861283524624) (lf 12013707411) (lf 12013707411)) (node (lf 64324987412501) (lf 105561438289972) (lf 64324987412501) (lf 64324987412501)) (node (lf 1761367) (lf 1004423675128807474) (lf 1761367) (lf 1761367)) (node (lf 3440927) (lf 134148203610148) (lf 3440927) (lf 3440927))) (node (node (lf 85835946946058649289785356) (lf 8321925144) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 33539064487979) (lf 1117005965339394126) (lf 33539064487979) (lf 33539064487979)) (node (lf 843877) (lf 1044956072647655516) (lf 843877) (lf 843877)) (node (lf 3342675) (lf 936842186350526506) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1409392645) (lf 89620667564060) (lf 9002893916859104002108) (lf 1409392645)) (node (lf 88859811084653856798556166) (lf 7822347314543632957468) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7046995977) (lf 105013292859412) (lf 7046995977) (lf 7046995977)) (node (lf 16443654356) (lf 747674506507878412) (lf 16443654356) (lf 16443654356))) (node (node (lf 1187981) (lf 963849490866044944) (lf 1187981) (lf 1187981)) (node (lf 91277957943850287122169870) (lf 95663954493486) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 118211795902611) (lf 936853736994242598) (lf 118211795902611) (lf 118211795902611)) (node (lf 2056383) (lf 7453313349478921994260) (lf 2056383) (lf 2056383))) (node (node (lf 83418980840616371656237074) (lf 79172354179088) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 30239992635415) (lf 8322285620) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510256153) (lf 1004418178241675324) (lf 6510256153) (lf 6510256153)) (node (lf 3326251) (lf 882808885621522468) (lf 3326251) (lf 3326251))) (node (node (lf 8117414157133615939724) (lf 963875879145439256) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 9224227824150620029098) (lf 981902374833176662) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6778560549) (lf 666607514057605128) (lf 6778560549) (lf 6778560549)) (node (lf 3228003) (lf 1044932977064558640) (lf 3228003) (lf 3228003)))) (node (node (node (lf 10134560903) (lf 10939531316) (lf 9003002007648207601732) (lf 10134560903)) (node (lf 31338833174565) (lf 85770229383196) (lf 31338833174565) (lf 31338833174565)) (node (lf 1712331) (lf 909808494965243924) (lf 1712331) (lf 1712331)) (node (lf 8121131065) (lf 9002812825677532119052) (lf 8121131065) (lf 8121131065))) (node (node (lf 13892706439) (lf 7822176171160722800656) (lf 13892706439) (lf 13892706439)) (node (lf 35737416572945) (lf 927837187193028654) (lf 35737416572945) (lf 35737416572945)) (node (lf 5704933397) (lf 1004423674591936554) (lf 5704933397) (lf 5704933397)) (node (lf 17249018049) (lf 9002920916466635718676) (lf 17249018049) (lf 17249018049))) (node (node (lf 14429642899) (lf 85770228695064) (lf 14429642899) (lf 14429642899)) (node (lf 31339772813337) (lf 864793391358541882) (lf 31339772813337) (lf 31339772813337)) (node (lf 9224371956933029675210) (lf 990899676537126980) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3277113) (lf 1044956066809085988) (lf 3277113) (lf 3277113))) (node (node (lf 1826977) (lf 117655261069336) (lf 1826977) (lf 1826977)) (node (lf 12953559227) (lf 1004379691844468744) (lf 12953559227) (lf 12953559227)) (node (lf 8121032745) (lf 1044909887320260616) (lf 8121032745) (lf 8121032745)) (node (lf 3219847) (lf 1098981670956531760) (lf 3219847) (lf 3219847)))) (node (node (node (lf 92918464454789) (lf 981890282822516800) (lf 92918464454789) (lf 92918464454789)) (node (lf 57728186064937) (lf 92367298658344) (lf 57728186064937) (lf 57728186064937)) (node (lf 990906280788394124) (lf 12818186276) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 8389615731) (lf 8560280119092047478796) (lf 8389615731) (lf 8389615731))) (node (node (lf 114908697043081) (lf 864770297587728400) (lf 114908697043081) (lf 114908697043081)) (node (lf 133602945163411) (lf 954863182198259764) (lf 133602945163411) (lf 133602945163411)) (node (lf 64327135043605) (lf 114355585286192) (lf 64327135043605) (lf 64327135043605)) (node (lf 3457297) (lf 945847186716147748) (lf 3457297) (lf 3457297))) (node (node (lf 3959644171) (lf 954858784151683096) (lf 3959644171) (lf 3959644171)) (node (lf 66524279021593) (lf 954868682440998976) (lf 66524279021593) (lf 66524279021593)) (node (lf 12839366271999406669852) (lf 1098989367538212938) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3178821) (lf 7231952430489609371686) (lf 3178821) (lf 3178821))) (node (node (lf 2214797329) (lf 7895963154052764991516) (lf 2214797329) (lf 2214797329)) (node (lf 96718788228421268288241712) (lf 1004417075240370184) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 131407076245678) (lf 6789203534629336137736) (lf 131407076245678) (lf 131407076245678)) (node (lf 89619861766160) (lf 7231952437086679138354) (lf 89619861766160) (lf 89619861766160))))) (node (node (node (node (lf 1138823) (lf 119857706909720) (lf 8560172056890246201400) (lf 1138823)) (node (lf 10773348927599102173218) (lf 7084369465202851627036) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 14430101639) (lf 882782499154460684) (lf 14430101639) (lf 14430101639)) (node (lf 16309182643) (lf 9002947931467330224136) (lf 16309182643) (lf 16309182643))) (node (node (lf 1206980094371930122) (lf 10939760736) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 12550791339) (lf 981877084186689576) (lf 12550791339) (lf 12550791339)) (node (lf 62128917192721) (lf 122610311200804) (lf 62128917192721) (lf 62128917192721)) (node (lf 1007711) (lf 990873288056373268) (lf 1007711) (lf 1007711))) (node (node (lf 12013756563) (lf 927820695592353808) (lf 12013756563) (lf 12013756563)) (node (lf 31339638464533) (lf 963886874261880884) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510272597) (lf 882806688410271800) (lf 6510272597) (lf 6510272597)) (node (lf 3195173) (lf 936846584397053988) (lf 3195173) (lf 3195173))) (node (node (lf 85837127663781805736230924) (lf 100062001020952) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 94905178124558541550665770) (lf 963886874932985940) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 942183) (lf 1098999263142862940) (lf 942183) (lf 942183)) (node (lf 3178845) (lf 9002857878166480322602) (lf 3178845) (lf 3178845)))) (node (node (node (lf 4630683653) (lf 92369915904040) (lf 8117504244514963456060) (lf 4630683653)) (node (lf 127005338443943) (lf 8043735265026314502172) (lf 127005338443943) (lf 127005338443943)) (node (lf 860169) (lf 860280997248581652) (lf 860169) (lf 860169)) (node (lf 16712130803) (lf 936825693676011532) (lf 16712130803) (lf 16712130803))) (node (node (lf 1286285) (lf 79173158895632) (lf 1286285) (lf 1286285)) (node (lf 131403384938639) (lf 819750796135940142) (lf 131403384938639) (lf 131403384938639)) (node (lf 133605361377491) (lf 1004423674323501094) (lf 133605361377491) (lf 133605361377491)) (node (lf 1958111) (lf 8560117993903508357140) (lf 1958111) (lf 1958111))) (node (node (lf 117108525670547) (lf 79173159616528) (lf 117108525670547) (lf 117108525670547)) (node (lf 101717107957911) (lf 864791190456238134) (lf 101717107957911) (lf 101717107957911)) (node (lf 991329) (lf 1044940129527726140) (lf 991329) (lf 991329)) (node (lf 3244337) (lf 1098981670956531748) (lf 3244337) (lf 3244337))) (node (node (lf 778273) (lf 105561438289944) (lf 778273) (lf 778273)) (node (lf 1548349) (lf 117656066588758) (lf 1548349) (lf 1548349)) (node (lf 1908967) (lf 6936642379230459625480) (lf 1908967) (lf 1908967)) (node (lf 3457393) (lf 909828284765110320) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1171591) (lf 864791194952532022) (lf 8117513262709334491216) (lf 1171591)) (node (lf 26940786663433) (lf 7822203205952626606120) (lf 26940786663433) (lf 26940786663433)) (node (lf 1810635) (lf 1004417076045676564) (lf 1810635) (lf 1810635)) (node (lf 136905775456441) (lf 8117396131735627300876) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 9346855575561) (lf 756683910557270032) (lf 9346855575561) (lf 9346855575561)) (node (lf 11215908654132681310224) (lf 9150539919346505515054) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 64327135158341) (lf 105015306240048) (lf 64327135158341) (lf 64327135158341)) (node (lf 3293443) (lf 9002947938064399990804) (lf 3293443) (lf 3293443))) (node (node (lf 963870385950048390) (lf 864783491727163416) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 66524816023607) (lf 102262098362426) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956382669815962) (lf 1044957722250641476) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3440955) (lf 8560054953404329705510) (lf 3440955) (lf 3440955))) (node (node (lf 1826971) (lf 1117012562409111576) (lf 1826971) (lf 1826971)) (node (lf 105565801365660) (lf 74773166325768) (lf 105565801365660) (lf 105565801365660)) (node (lf 15638249640) (lf 6936723444023752441864) (lf 15638249640) (lf 15638249640)) (node (lf 3506557) (lf 1098986069003108400) (lf 3506557) (lf 3506557)))) (node (node (node (lf 92368171745412) (lf 105564056027200) (lf 92368171745412) (lf 92368171745412)) (node (lf 89464347826477860678582280) (lf 7084387486198430908456) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 16040730831) (lf 122607492284452) (lf 16040730831) (lf 16040730831)) (node (lf 8255135803) (lf 846758097832935444) (lf 8255135803) (lf 8255135803))) (node (node (lf 936828446616682632) (lf 79173159125008) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1089971177395601554) (lf 1116992771199516724) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 117112149942421) (lf 120952655151152) (lf 117112149942421) (lf 117112149942421)) (node (lf 3277077) (lf 846770192460890148) (lf 3277077) (lf 3277077))) (node (node (lf 12550643867) (lf 95665028186136) (lf 12550643867) (lf 12550643867)) (node (lf 94300641436780481642561560) (lf 105560633245760) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 14832803997) (lf 1044949475577888848) (lf 14832803997) (lf 14832803997)) (node (lf 3424585) (lf 7453331373773036159014) (lf 3424585) (lf 3424585))) (node (node (lf 6509830161) (lf 756690507627036700) (lf 6509830161) (lf 6509830161)) (node (lf 106115557171361) (lf 1004423672310235144) (lf 106115557171361) (lf 106115557171361)) (node (lf 13577312605488242360368) (lf 7231952413996934955016) (lf 13577312605488242360368) (lf 13577312605488242360368)) (node (lf 927831143100301328) (lf 7231970451485188653106) (lf 927831143100301328) (lf 927831143100301328))))) (node (node (node (node (lf 1335435) (lf 10939760664) (lf 8117504242315940200504) (lf 1335435)) (node (lf 1368103) (lf 837755300114546716) (lf 1368103) (lf 1368103)) (node (lf 15436726406) (lf 1004418175020449804) (lf 15436726406) (lf 15436726406)) (node (lf 68727597867061) (lf 6124985642184786214924) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9731940491) (lf 702640708586242064) (lf 9731940491) (lf 9731940491)) (node (lf 12684976269) (lf 92367299018792) (lf 12684976269) (lf 12684976269)) (node (lf 50033618231379) (lf 134155384815652) (lf 50033618231379) (lf 50033618231379)) (node (lf 2105595) (lf 6936777493816350752788) (lf 2105595) (lf 2105595))) (node (node (lf 1220629) (lf 954842293356625936) (lf 1220629) (lf 1220629)) (node (lf 64325524299813) (lf 116556554731572) (lf 64325524299813) (lf 64325524299813)) (node (lf 794711) (lf 1004418177973239864) (lf 794711) (lf 794711)) (node (lf 3326245) (lf 846777889042399268) (lf 3326245) (lf 3326245))) (node (node (lf 103914654638229) (lf 954865381221548056) (lf 103914654638229) (lf 103914654638229)) (node (lf 103916399648923) (lf 981901274516242516) (lf 103916399648923) (lf 103916399648923)) (node (lf 1892515) (lf 630578717038575624) (lf 1892515) (lf 1892515)) (node (lf 3318163) (lf 8560199070791429079082) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221568645) (lf 981877088682983464) (lf 9003002003250161090620) (lf 13221568645)) (node (lf 127005875364007) (lf 963856088607408156) (lf 127005875364007) (lf 127005875364007)) (node (lf 12175328519691862294538) (lf 860285395295158292) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16577880279) (lf 801717702841729036) (lf 16577880279) (lf 16577880279))) (node (node (lf 5301985295) (lf 8043483056850111528976) (lf 5301985295) (lf 5301985295)) (node (lf 1071961176664227982) (lf 9150422825756193669166) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 981902380739747986) (lf 105014769352746) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 8658067569) (lf 7674692292762348781588) (lf 8658067569) (lf 8658067569))) (node (node (lf 116558702747794) (lf 85765396856856) (lf 116558702747794) (lf 116558702747794)) (node (lf 7010591510958326464662) (lf 7896161326730020814902) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12691900407449786155032) (lf 1004413780731969604) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 3309875) (lf 1098986069003108388) (lf 3309875) (lf 3309875))) (node (node (lf 188431) (lf 963886874261880856) (lf 188431) (lf 188431)) (node (lf 33539064504349) (lf 119855089844314) (lf 33539064504349) (lf 33539064504349)) (node (lf 2023655) (lf 747672307484622856) (lf 2023655) (lf 2023655)) (node (lf 3178869) (lf 1044936275599491120) (lf 3178869) (lf 3178869)))) (node (node (node (lf 1122313) (lf 100066497790006) (lf 9003056057440805912656) (lf 1122313)) (node (lf 57727112241161) (lf 783718702461075496) (lf 57727112241161) (lf 57727112241161)) (node (lf 14027366541) (lf 990873288258060308) (lf 14027366541) (lf 14027366541)) (node (lf 141303956185273) (lf 8560136003903971360780) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 44531361882121) (lf 7822203192758487072784) (lf 44531361882121) (lf 44531361882121)) (node (lf 32439150206995) (lf 95665028595758) (lf 32439150206995) (lf 32439150206995)) (node (lf 7852499029) (lf 105015977410608) (lf 7852499029) (lf 7852499029)) (node (lf 3211529) (lf 9003001981259928535060) (lf 3211529) (lf 3211529))) (node (node (lf 3825410057) (lf 92365419511832) (lf 3825410057) (lf 3825410057)) (node (lf 35737953542185) (lf 102262903799866) (lf 35737953542185) (lf 35737953542185)) (node (lf 53332555816989) (lf 936859779543466058) (lf 53332555816989) (lf 53332555816989)) (node (lf 3350935) (lf 936839987327270950) (lf 3350935) (lf 3350935))) (node (node (lf 1564815) (lf 8322285592) (lf 1564815) (lf 1564815)) (node (lf 516143) (lf 74773166424072) (lf 516143) (lf 516143)) (node (lf 7181262891) (lf 801715503818473480) (lf 7181262891) (lf 7181262891)) (node (lf 3441023) (lf 945870276460675120) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1812045835) (lf 113260637421646) (lf 1812045835) (lf 1812045835)) (node (lf 128105521160329) (lf 7822284270745919422504) (lf 128105521160329) (lf 128105521160329)) (node (lf 16040714383) (lf 107764957872164) (lf 16040714383) (lf 16040714383)) (node (lf 138004951417018) (lf 1044916484390027284) (lf 138004951417018) (lf 138004951417018))) (node (node (lf 1204243) (lf 819734304535265296) (lf 1204243) (lf 1204243)) (node (lf 31339638579237) (lf 102262098051124) (lf 31339638579237) (lf 31339638579237)) (node (lf 134705007206549) (lf 134153237332016) (lf 134705007206549) (lf 134705007206549)) (node (lf 3424537) (lf 101158828245028) (lf 3424537) (lf 3424537))) (node (node (lf 12550627467) (lf 102258474123288) (lf 12550627467) (lf 12550627467)) (node (lf 136902151184553) (lf 105561438683200) (lf 136902151184553) (lf 136902151184553)) (node (lf 778331) (lf 1098992666073096272) (lf 778331) (lf 778331)) (node (lf 3293515) (lf 7674728331454972461094) (lf 3293515) (lf 3293515))) (node (node (lf 12953329809) (lf 783712103512260636) (lf 12953329809) (lf 12953329809)) (node (lf 9445602264933595545760) (lf 666609717040283660) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1990771) (lf 8560117987306438590472) (lf 1990771) (lf 1990771)) (node (lf 89619862126608) (lf 9002893911361545863218) (lf 89619862126608) (lf 89619862126608)))))) (node (node (node (node (node (lf 155655) (lf 92369915805720) (lf 7231970454783723536440) (lf 155655)) (node (lf 352291) (lf 837755296490618908) (lf 352291) (lf 352291)) (node (lf 680003) (lf 860280996711710732) (lf 680003) (lf 680003)) (node (lf 16846332147) (lf 8560136001704948105224) (lf 16846332147) (lf 16846332147))) (node (node (lf 11476885643) (lf 117658683703382) (lf 11476885643) (lf 11476885643)) (node (lf 1044936279962468488) (lf 927833888658145320) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 5436465169) (lf 114362027737124) (lf 5436465169) (lf 5436465169)) (node (lf 14020102025498824769596) (lf 6936741465019331723284) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 5570453523) (lf 7896071233846752313360) (lf 5570453523) (lf 5570453523)) (node (lf 64325524299827) (lf 105559559241780) (lf 64325524299827) (lf 64325524299827)) (node (lf 1098995421161226388) (lf 882810542271004722) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3522845) (lf 115454224236580) (lf 3522845) (lf 3522845))) (node (node (lf 51129237020685) (lf 6442876952) (lf 51129237020685) (lf 51129237020685)) (node (lf 1116998273120780456) (lf 963883577471844430) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1827023) (lf 1044957723190165586) (lf 1827023) (lf 1827023)) (node (lf 3227987) (lf 8560280133385698639910) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1409359877) (lf 864780749122306076) (lf 7748515319844572790844) (lf 1409359877)) (node (lf 56628540203047) (lf 864776896805077020) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436383241) (lf 1044957718492545036) (lf 5436383241) (lf 5436383241)) (node (lf 136905641320661) (lf 7674512144379207122956) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 9731940485) (lf 837748699420622864) (lf 9731940485) (lf 9731940485)) (node (lf 1433647) (lf 864786790262145070) (lf 1433647) (lf 1433647)) (node (lf 102158438020455122562727954) (lf 860290894061338662) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2056439) (lf 9002812830075578630164) (lf 2056439) (lf 2056439))) (node (node (lf 46732801155093) (lf 981863890047156240) (lf 46732801155093) (lf 46732801155093)) (node (lf 93091568025198314593222676) (lf 119855089664052) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8120885273) (lf 909832140706365500) (lf 8120885273) (lf 8120885273)) (node (lf 3195179) (lf 990893079265738788) (lf 3195179) (lf 3195179))) (node (node (lf 121508719730829) (lf 102262903357464) (lf 121508719730829) (lf 121508719730829)) (node (lf 138001260109979) (lf 116556554960980) (lf 138001260109979) (lf 138001260109979)) (node (lf 7047258149) (lf 7748263089678137262088) (lf 7047258149) (lf 7047258149)) (node (lf 3490145) (lf 882803388063301680) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1105927) (lf 102265520603188) (lf 8117513256112264724548) (lf 1105927)) (node (lf 8486322024707295297670) (lf 1116978477548699676) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119860593516682) (lf 882810540257738772) (lf 119860593516682) (lf 119860593516682)) (node (lf 2039929) (lf 990868890009862156) (lf 2039929) (lf 2039929))) (node (node (lf 11745222795) (lf 756683905725431824) (lf 11745222795) (lf 11745222795)) (node (lf 35737416622097) (lf 864786793483468846) (lf 35737416622097) (lf 35737416622097)) (node (lf 6241820755) (lf 1004410480452206634) (lf 6241820755) (lf 6241820755)) (node (lf 8657969249) (lf 7748515297854340235284) (lf 8657969249) (lf 8657969249))) (node (node (lf 3691192343) (lf 85768349646872) (lf 3691192343) (lf 3691192343)) (node (lf 1515577) (lf 1116992771199991862) (lf 1515577) (lf 1515577)) (node (lf 121510733439179) (lf 945863680263340100) (lf 121510733439179) (lf 121510733439179)) (node (lf 3424567) (lf 1044949469739221028) (lf 3424567) (lf 3424567))) (node (node (lf 1319063) (lf 116556554731544) (lf 1319063) (lf 1319063)) (node (lf 68723839311901) (lf 122607492390962) (lf 68723839311901) (lf 68723839311901)) (node (lf 8121098345) (lf 882780298319003656) (lf 8121098345) (lf 8121098345)) (node (lf 3252619) (lf 945859281344233520) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2751668233) (lf 102265521045562) (lf 2751668233) (lf 2751668233)) (node (lf 57728185999397) (lf 981877083783725096) (lf 57728185999397) (lf 57728185999397)) (node (lf 14832672909) (lf 1098983322371915796) (lf 14832672909) (lf 14832672909)) (node (lf 1153058410315186360) (lf 8117504218126684389388) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 79724190736521) (lf 783705508321542160) (lf 79724190736521) (lf 79724190736521)) (node (lf 92487031319405306755432466) (lf 1116988373421981742) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 64327672045637) (lf 111063492804656) (lf 64327672045637) (lf 64327672045637)) (node (lf 3293453) (lf 882796790993436708) (lf 3293453) (lf 3293453))) (node (node (lf 3959660571) (lf 819750793317302296) (lf 3959660571) (lf 3959660571)) (node (lf 35737953443865) (lf 8043735284817523802176) (lf 35737953443865) (lf 35737953443865)) (node (lf 53332555767837) (lf 1044946177043005514) (lf 53332555767837) (lf 53332555767837)) (node (lf 3506497) (lf 8560090982201348735014) (lf 3506497) (lf 3506497))) (node (node (lf 2214830097) (lf 756690502795198492) (lf 2214830097) (lf 2214830097)) (node (lf 1581121) (lf 1004410478170505224) (lf 1581121) (lf 1581121)) (node (lf 16040911055) (lf 990866690986606600) (lf 16040911055) (lf 16040911055)) (node (lf 89619861536784) (lf 1098999263142838320) (lf 89619861536784) (lf 89619861536784))))) (node (node (node (node (lf 1138821) (lf 105564055535640) (lf 9002857885863061717048) (lf 1138821)) (node (lf 1466531) (lf 85768349843484) (lf 1466531) (lf 1466531)) (node (lf 14295801989) (lf 828739303625916428) (lf 14295801989) (lf 14295801989)) (node (lf 16577880243) (lf 9002893888271801679880) (lf 16577880243) (lf 16577880243))) (node (node (lf 9887580933094851559428) (lf 119857707090010) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 10994736881380318601250) (lf 954855488301465640) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 7584096337) (lf 122609640030244) (lf 7584096337) (lf 7584096337)) (node (lf 1056863) (lf 846758097833033748) (lf 1056863) (lf 1056863))) (node (node (lf 14161191059) (lf 864770301614358544) (lf 14161191059) (lf 14161191059)) (node (lf 33538930286629) (lf 954876376337989684) (lf 33538930286629) (lf 33538930286629)) (node (lf 16577650899) (lf 1044940128856637490) (lf 16577650899) (lf 16577650899)) (node (lf 3473695) (lf 828760191729549348) (lf 3473695) (lf 3473695))) (node (node (lf 85837127663781805736280084) (lf 864791188308672536) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 32439015923739) (lf 113258019946574) (lf 32439015923739) (lf 32439015923739)) (node (lf 876645) (lf 1044956066809110620) (lf 876645) (lf 876645)) (node (lf 3277145) (lf 990885382684278826) (lf 3277145) (lf 3277145)))) (node (node (node (lf 2483134469) (lf 1116982328255512604) (lf 7674755365147364638780) (lf 2483134469)) (node (lf 88859811120682653817520134) (lf 8043708243428550230044) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 860241) (lf 81370236092436) (lf 860241) (lf 860241)) (node (lf 16645005524) (lf 76969035464716) (lf 16645005524) (lf 16645005524))) (node (node (lf 10537246853) (lf 79171279847440) (lf 10537246853) (lf 10537246853)) (node (lf 91277957943850287122137102) (lf 95665028235310) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 133605361361107) (lf 936839988334166054) (lf 133605361361107) (lf 133605361361107)) (node (lf 2023663) (lf 7674674278363839266836) (lf 2023663) (lf 2023663))) (node (node (lf 83418980840614172431630340) (lf 1116971880478933008) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 65424633258023) (lf 8322416692) (lf 65424633258023) (lf 65424633258023)) (node (lf 991317) (lf 990896933999181884) (lf 991317) (lf 991317)) (node (lf 3359023) (lf 936852081955274788) (lf 3359023) (lf 3359023))) (node (node (lf 8117414155484147122316) (lf 105559559241752) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9224227824150620029082) (lf 117655261151318) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892455) (lf 666607514862911496) (lf 1892455) (lf 1892455)) (node (lf 3285391) (lf 1098976173398310960) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208302727) (lf 10939662388) (lf 9003056050843736145988) (lf 11208302727)) (node (lf 22542605918217) (lf 1116978477817331740) (lf 22542605918217) (lf 22542605918217)) (node (lf 14832722117) (lf 1004413777510744084) (lf 14832722117) (lf 14832722117)) (node (lf 8121032761) (lf 6936804511016068513804) (lf 8121032761) (lf 8121032761))) (node (node (lf 13892968591) (lf 756683908678221840) (lf 13892968591) (lf 13892968591)) (node (lf 62126769446953) (lf 8043735274921919152174) (lf 62126769446953) (lf 62126769446953)) (node (lf 51132995625029) (lf 1044940128319766570) (lf 51132995625029) (lf 51132995625029)) (node (lf 17249009856) (lf 7748569341049868779540) (lf 17249009856) (lf 17249009856))) (node (node (lf 12282159239) (lf 783718697226534936) (lf 12282159239) (lf 12282159239)) (node (lf 66524279136309) (lf 954865382027067450) (lf 66524279136309) (lf 66524279136309)) (node (lf 8191345281055680184474) (lf 1004423676336767044) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3326265) (lf 1098999263142838308) (lf 3326265) (lf 3326265))) (node (node (lf 1269911) (lf 1117010363385823256) (lf 1269911) (lf 1269911)) (node (lf 106115557187741) (lf 666607518017028104) (lf 106115557187741) (lf 106115557187741)) (node (lf 136904835915945) (lf 1098953083654012936) (lf 136904835915945) (lf 136904835915945)) (node (lf 3375485) (lf 936856480001851440) (lf 3375485) (lf 3375485)))) (node (node (node (lf 756683911430455428) (lf 105564055797824) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 57727649128457) (lf 7084369471799921393704) (lf 57727649128457) (lf 57727649128457)) (node (lf 1695823) (lf 6375735332) (lf 1695823) (lf 1695823)) (node (lf 8389615723) (lf 81367081975828) (lf 8389615723) (lf 8389615723))) (node (node (lf 114909770817673) (lf 954842291477315600) (lf 114909770817673) (lf 114909770817673)) (node (lf 133603213598867) (lf 981884780365135924) (lf 133603213598867) (lf 133603213598867)) (node (lf 134705007206611) (lf 115461539381296) (lf 134705007206611) (lf 134705007206611)) (node (lf 3490065) (lf 990883183660941348) (lf 3490065) (lf 3490065))) (node (node (lf 6107389979) (lf 963865983540641816) (lf 6107389979) (lf 6107389979)) (node (lf 94298575369917379513745432) (lf 963875879816708160) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 12839492372788973043740) (lf 945870277333106768) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3260741) (lf 7674674288259443916838) (lf 3260741) (lf 3260741))) (node (node (lf 4362346521) (lf 8043537106642709839900) (lf 4362346521) (lf 4362346521)) (node (lf 96718788228421268288241696) (lf 945830694914506760) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 62129454063665) (lf 6936777487219280986120) (lf 62129454063665) (lf 62129454063665)) (node (lf 819744752043212816) (lf 7674674294856513683506) (lf 819744752043212816) (lf 819744752043212816))))) (node (node (node (node (lf 1204359) (lf 10939531288) (lf 9002893914660080746552) (lf 1204359)) (node (lf 10773348921001831055364) (lf 819740902410338332) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15503843463) (lf 1004410478438940684) (lf 15503843463) (lf 15503843463)) (node (lf 9224480056519836713138) (lf 8560280116893024223240) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1206980094170578948) (lf 136350381572208) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 11745452171) (lf 981877086065737768) (lf 11745452171) (lf 11745452171)) (node (lf 14027448465) (lf 127556167467044) (lf 14027448465) (lf 14027448465)) (node (lf 974943) (lf 1044916484390125588) (lf 974943) (lf 974943))) (node (node (lf 14161240211) (lf 7896161305839299887120) (lf 14161240211) (lf 14161240211)) (node (lf 64325255864357) (lf 981901273039798324) (lf 64325255864357) (lf 64325255864357)) (node (lf 712789) (lf 909828286174543928) (lf 712789) (lf 712789)) (node (lf 3227941) (lf 990889780730806308) (lf 3227941) (lf 3227941))) (node (node (lf 86322065875085) (lf 100063074762776) (lf 86322065875085) (lf 86322065875085)) (node (lf 94905178124558541550665754) (lf 963886876006727764) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942187) (lf 1099000919389798492) (lf 942187) (lf 942187)) (node (lf 3244381) (lf 7453367404769078444074) (lf 3244381) (lf 3244381)))) (node (node (node (lf 4630814725) (lf 819747502097350696) (lf 8560226102284798001212) (lf 4630814725)) (node (lf 100616656707719) (lf 954848889352650780) (lf 100616656707719) (lf 100616656707719)) (node (lf 1477237857751433224) (lf 1004396185324437524) (lf 1477237857751433224) (lf 1477237857751433224)) (node (lf 16712130791) (lf 1044912086343516172) (lf 16712130791) (lf 16712130791))) (node (node (lf 1171471) (lf 702640710196887568) (lf 1171471) (lf 1171471)) (node (lf 855780147877691534) (lf 819750797209681966) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 120410953375891) (lf 1044940128051331110) (lf 120410953375891) (lf 120410953375891)) (node (lf 1958079) (lf 9002839851673342902292) (lf 1958079) (lf 1958079))) (node (node (lf 117108525670533) (lf 1116971880747565072) (lf 117108525670533) (lf 117108525670533)) (node (lf 101717107859607) (lf 864791191529979958) (lf 101717107859607) (lf 101717107859607)) (node (lf 794649) (lf 1044957721713770556) (lf 794649) (lf 794649)) (node (lf 3162419) (lf 936856480001851428) (lf 3162419) (lf 3162419))) (node (node (lf 221207) (lf 963883575726948376) (lf 221207) (lf 221207)) (node (lf 35738222026805) (lf 119854284406874) (lf 35738222026805) (lf 35738222026805)) (node (lf 15638257831) (lf 7674512142180183867400) (lf 15638257831) (lf 15638257831)) (node (lf 3482023) (lf 936849882931986480) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11208417415) (lf 927841589735833654) (lf 9002956978249003581520) (lf 11208417415)) (node (lf 57727649128487) (lf 783718700582027304) (lf 57727649128487) (lf 57727649128487)) (node (lf 1663117) (lf 945860935041040404) (lf 1663117) (lf 1663117)) (node (lf 141303956283625) (lf 9002839847275296391180) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 26939175854093) (lf 783705503489703952) (lf 26939175854093) (lf 26939175854093)) (node (lf 11216124835161333678120) (lf 963865984212058158) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 46734814781461) (lf 122607492284464) (lf 46734814781461) (lf 46734814781461)) (node (lf 3318163) (lf 8117513229723985657876) (lf 3318163) (lf 3318163))) (node (node (lf 31337759285257) (lf 927833887449874456) (lf 31337759285257) (lf 31337759285257)) (node (lf 31339772715033) (lf 1116994970223116346) (lf 31339772715033) (lf 31339772715033)) (node (lf 1810525) (lf 1098986074036666436) (lf 1810525) (lf 1810525)) (node (lf 3506491) (lf 801731996492890150) (lf 3506491) (lf 3506491))) (node (node (lf 1237135) (lf 119855089664024) (lf 1237135) (lf 1237135)) (node (lf 532543) (lf 860278797419986952) (lf 532543) (lf 532543)) (node (lf 136355080093864) (lf 7674593206973476683784) (lf 136355080093864) (lf 136355080093864)) (node (lf 3539325) (lf 936859778536783920) (lf 3539325) (lf 3539325)))) (node (node (node (lf 92368641532038) (lf 981897979403911246) (lf 92368641532038) (lf 92368641532038)) (node (lf 101716168335497) (lf 837761896110571560) (lf 101716168335497) (lf 101716168335497)) (node (lf 14027448463) (lf 105015708942372) (lf 14027448463) (lf 14027448463)) (node (lf 16846315739) (lf 882786895388770324) (lf 16846315739) (lf 16846315739))) (node (node (lf 936836693155233932) (lf 7084369458605781860368) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1089973376418857106) (lf 864793387331960884) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 134704470319253) (lf 122610311200816) (lf 134704470319253) (lf 134704470319253)) (node (lf 3293461) (lf 909820588183601188) (lf 3293461) (lf 3293461))) (node (node (lf 14698127515) (lf 1116988373152940056) (lf 14698127515) (lf 14698127515)) (node (lf 106115288719529) (lf 1116998268757999680) (lf 106115288719529) (lf 106115288719529)) (node (lf 121510666338460) (lf 1044949469739343952) (lf 121510666338460) (lf 121510666338460)) (node (lf 3162443) (lf 8117414160427787976742) (lf 3162443) (lf 3162443))) (node (node (lf 6510092321) (lf 783712100559470620) (lf 6510092321) (lf 6510092321)) (node (lf 141300197695649) (lf 1044909887320743944) (lf 141300197695649) (lf 141300197695649)) (node (lf 13577380161132323012656) (lf 7674674271766769500168) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 954852740864573456) (lf 8117414167024857743410) (lf 954852740864573456) (lf 954852740864573456))))) (node (node (node (node (lf 1335443) (lf 756694358065217564) (lf 8560226100085774745656) (lf 1335443)) (node (lf 30239724216359) (lf 9150422815860589019164) (lf 30239724216359) (lf 30239724216359)) (node (lf 15436791942) (lf 990868890211549196) (lf 15436791942) (lf 15436791942)) (node (lf 68727329300533) (lf 666609713886167052) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10537246859) (lf 756683904919994384) (lf 10537246859) (lf 10537246859)) (node (lf 1548459) (lf 1116985074618597416) (lf 1548459) (lf 1548459)) (node (lf 63228026200147) (lf 860280998456541222) (lf 63228026200147) (lf 63228026200147)) (node (lf 2105591) (lf 7231925398996240449556) (lf 2105591) (lf 2105591))) (node (node (lf 29138736029715) (lf 954842294161932304) (lf 29138736029715) (lf 29138736029715)) (node (lf 64325524299797) (lf 117654187327540) (lf 64325524299797) (lf 64325524299797)) (node (lf 8120967255) (lf 1098983324787834936) (lf 8120967255) (lf 8120967255)) (node (lf 3162407) (lf 882806686598234148) (lf 3162407) (lf 3162407))) (node (node (lf 121506840682645) (lf 963872580610506776) (lf 121506840682645) (lf 121506840682645)) (node (lf 138001394393267) (lf 981901275321548884) (lf 138001394393267) (lf 138001394393267)) (node (lf 1990819) (lf 6789032397843495747592) (lf 1990819) (lf 1990819)) (node (lf 3375457) (lf 8117504234619358806058) (lf 3375457) (lf 3375457)))) (node (node (node (lf 10000375941) (lf 92369916264488) (lf 9003056046445689634876) (lf 10000375941)) (node (lf 6715398561535624495238) (lf 981870487116922908) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 99740291233317385788735498) (lf 860288693830090772) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577880247) (lf 828739301008605196) (lf 16577880247) (lf 16577880247))) (node (node (lf 9731956875) (lf 702640713149677584) (lf 9731956875) (lf 9731956875)) (node (lf 8781505959233624260750) (lf 837765196524503086) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1089988771796639890) (lf 860285396771553322) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 8658067553) (lf 8117414150532183326740) (lf 8658067553) (lf 8658067553))) (node (node (lf 116558232961156) (lf 864776894657298456) (lf 116558232961156) (lf 116558232961156)) (node (lf 9076653869361651925158) (lf 954863183003811894) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1794139) (lf 936856487451033668) (lf 1794139) (lf 1794139)) (node (lf 3391797) (lf 936859778536783908) (lf 3391797) (lf 3391797))) (node (node (lf 778263) (lf 981901273039798296) (lf 778263) (lf 778263)) (node (lf 68723570860085) (lf 136347495825504) (lf 68723570860085) (lf 68723570860085)) (node (lf 16577781927) (lf 74770012209160) (lf 16577781927) (lf 16577781927)) (node (lf 3228021) (lf 1098979471933243440) (lf 3228021) (lf 3228021)))) (node (node (node (lf 13745036271623) (lf 100066497888310) (lf 9003002015344788996178) (lf 13745036271623)) (node (lf 31339370061861) (lf 819747494782468136) (lf 31339370061861) (lf 31339370061861)) (node (lf 1810641) (lf 1004423673115541524) (lf 1810641) (lf 1810641)) (node (lf 1153058410315284712) (lf 7674728317161321299980) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 44533509398541) (lf 7895990169053459496976) (lf 44533509398541) (lf 44533509398541)) (node (lf 63225878454323) (lf 1116988373153349678) (lf 63225878454323) (lf 63225878454323)) (node (lf 6241820693) (lf 103360468844592) (lf 6241820693) (lf 6241820693)) (node (lf 3178765) (lf 9003056024455457079316) (lf 3178765) (lf 3178765))) (node (node (lf 84626873552489231146975240) (lf 92366493253656) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 35737953542169) (lf 1116994970491748410) (lf 35737953542169) (lf 35737953542169)) (node (lf 68725718605909) (lf 945866978798223434) (lf 68725718605909) (lf 68725718605909)) (node (lf 3375425) (lf 990883183661023270) (lf 3375425) (lf 3375425))) (node (node (lf 1826959) (lf 136347495825432) (lf 1826959) (lf 1826959)) (node (lf 1581247) (lf 801715506838388744) (lf 1581247) (lf 1581247)) (node (lf 1957999) (lf 828737101985349640) (lf 1957999) (lf 1957999)) (node (lf 3473791) (lf 990906273405468720) (lf 3473791) (lf 3473791)))) (node (node (node (lf 2885787659) (lf 981901273039798307) (lf 2885787659) (lf 2885787659)) (node (lf 101166412513416) (lf 864783493874843688) (lf 101166412513416) (lf 101166412513416)) (node (lf 8781650092566125297806) (lf 107758515421220) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 68727329235005) (lf 1098959680723779604) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 3422724115) (lf 9150404794865009737744) (lf 3422724115) (lf 3422724115)) (node (lf 31339638579221) (lf 102262903357492) (lf 31339638579221) (lf 31339638579221)) (node (lf 134704470204565) (lf 134148203995184) (lf 134704470204565) (lf 134704470204565)) (node (lf 3375389) (lf 103358119936036) (lf 3375389) (lf 3375389))) (node (node (lf 14698373275) (lf 105557411659800) (lf 14698373275) (lf 14698373275)) (node (lf 105565532897448) (lf 8043735292514105196622) (lf 105565532897448) (lf 105565532897448)) (node (lf 778327) (lf 1099000918584492112) (lf 778327) (lf 778327)) (node (lf 3342667) (lf 8560172046994641551398) (lf 3342667) (lf 3342667))) (node (node (lf 105563922071696) (lf 783712104586002460) (lf 105563922071696) (lf 105563922071696)) (node (lf 1153027620231151776) (lf 105012755988492) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7852679251) (lf 9002839845076273135624) (lf 7852679251) (lf 7852679251)) (node (lf 89619862257680) (lf 9002920932959310135346) (lf 89619862257680) (lf 89619862257680)))))))
set_option maxRecDepth 524288 in
private def p26221 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cfa36cc7d90db11d463ec87508e871f643a147af8f5e1f023ccc7af0f311e3e3d7878e8eb71ebc3ad474d8f5e1d323cbc7c70f2d1de63e387788e6b1f1c39a46e38f8e1b8a3a5c7cd0e951c3e3e5870e8da31f2c36847858f961e1234dc7df0d351f6e3f1869a8f5b1f6c34d47ab8fc21a6a388c7dd0d3516663d685988e1f1eac2cc41c38e22070a386c70f03851c2638681c28db31c240e1400b8db2002a36ac6d500151b46368800a8e0307ac2bd858b0f421f4c3808167031e1f4433986830f3e1f643a8830d072f0f641cb439987b20e622a1c57d0a8511c62c084708873101421c443d880a10f2253c407094d41962719064a1ab170486a50e983ea43a2880c5dd220143b60fe90eca1b3185486c50a58806429233ac3d90ce90ae61f282b8857f0f9415f454d8b061532843c20f210d0cfe1f1833e86870f8c1a1434587c60d121d9c3e107650eb61f083ac87570f841d5424584160912123c20b048d0bc610782f085eb083c17a423f841608fa289c5850a250cf61f1833c86830f8c1a042f9841e0be2179c20f05e50bde10782f68537083414d43fb87be0fea1fec3df07f90fe61ef83f88aab160c2aa45518b0615422a7c5830a9d154e2c18552a143161485050b9841e42e2855c3e32155426e105909a8dfb1f2437e5135821e0502899c2b70196030c037470b8e16070a898c59b0c551c8e3e487228e8f1f243a3512da25a1892897c175035144b63b887c2a25707ec1ff51298dee1f0a893c05b0b821082063c0cb018e0082892ce951f920614723507782fa41da890c4cb09ca1384763470789b2411a1b6c76b0e0d0da601e841086ab0da41b6895506aa254a1b6c36b06b629ba1b4c36d06b20da44c74db9a24236e40c4818b1b3536e66dc81851b51448e2db85d2a24336d46d081871c09447e027803b00dd447676584cd209129ce76e904d09ae417a4ccca7313312ce60b9809f03510ebe1f083ae8e5b1d743964a7396720d9c1a98a7296732a0c1ab8b38933326644b083511365446e08784c0a233160c2c284ba8b7f16fc2dd86b8a22f0a541d642e584120b92564c2cb15911e262da841c8483082c2db82408e5f1e24397511581720aba1d8c3e10761444e0ba81aca2231aec30e8682a21f07e405480f6857b0f9415e510d87be07ec1fc510b857244262f485a0a20f081c03f829296173a340ac8dde95eb420c8838b0b15d60dac57a4b0b86a60d6c5855107a106262c4bd835512fd4416353869d0ccd440e1f086070c160eca848c4050bba4244880c20701060a4a87fc62f0c12140a3b8c79d0ee143f608080330642136485190fba13a04ba37bc79d0ded43e61b68624a16b100c0c390a5216a1dcc37cc75d0df143de2cd867ca113170484450f5892a1b1c879c5e30f4a1edc3da85f6a1e3178c1ee82cb01720ab2877c7d10fa61eca876c0c301ed43ae36083eea1d315ec36384950b15439e0fe83fea1cb1c9438950e381f61bca870c5870b0a108286fc6550cba1ae286ec15909ca04ba39bc083052103ee3e5873681eb03ec0e480f4a1b70b1416788da9edb3db413282591dcd3db67b6824f1e3d436608c84c286630f6c19850d780aa033c21050d586664222869c521138d4346010814b05da0d02867c7d90e5d43363d090cb8fa61c02864c1fd018603e2863cf051eba093c6f242438416090a844c20b211110061ef86cd06f21002862c3df0801430e32d85d2a18307f407d50bf8bc60b142fc447f8b0e033c23f50bd8ece1e9e3d487a6a17700fc84a80208ceb19d40b78396a173185408c82f4a16f030c0d8c1fd01e106be0d781c5036142d618684ed01fe04c236ec5a7043119a63e686dc8ccb19a434f8664a167060c09c50b184d241ca857c26320e542b6101802f043542ae3228153068142a600a800f00e1085e01882070b5a085a853c0ed00e142962d4803509da1032851c5ab0642086a850c64502a6144a84fc131213b1c6437ac7af0de91dde3bb87cb0dbd050e32886570d7104f60e481c7057a1abc1a140798286004409e407780f2003403b509b8b6e09e419b80570489426684a8138a12f16842f686070d714256085810903c111fe2f5847e85770f9415d5081841e4202849c58708fd1e263ec87b08e9f1f2c3bb47258f961c9236dc6db0e9d1b4e36987888e731de43e387868e431c843e68738a12310ec36bc6d70e551df63e68720856f0f9415b46d78dae1df2847c7210f9a1c9a38fc7cb0e3d1ca63e38728a11b1e94376c7b70dd9422e0a681510041052e0a7814b00410ffe1ef83fea113016c12243f187ae0fc2843c10d05e94216035806d0041420e841908506ca0d3c4c75085a1062ce41a689b2a1070d841a4835f133137ee72a80db1bf54206086860b05e941fe0e381cf035941f60e481d1035941ee1998382a0f310bc81550738406085a837c20b0b360bac1234ff39fe641bc8398f3505fa3fe283bc6a50d3a0a641d84ff39fe60c4c17d830f1e3541d6352869d02ea0eba839c301062e3c42838ceff06163e92837d06f1fe73fcc183831d1e1d3fce79583031fe541be78e8feb0616403a836c05300ae0782835c2c905a62392834d0690a5614645d45069977214545d55067807e0502832c4c909b63b5a831d06320ca00940148e1aa0cb418c6d6802f1b35418e013802d00663672830c1f707dd) (q (ReplayFast.packedGroup 6 0xf7c8ff83e324020f7c5758a5f07ca47ea908c18307a9483e27f920d808610428fdd1fb154548061f183df06fe4802905c6010c4948261f083e305e617f430586251975481e1f083e301fa03fc1788ca2a40348041ef8ca5240b48141a8835712fd48164a8835314c5480e1f183df06fd480663491b319460f8c1ef91ff85fa47f61bf8ca4a3f70b0465051b387c20f8c8d951f98cb632ea8d9c2f3235a182c6198cbb064231a2319c1c903a246ca0a4c3bb029218cc16d834906620f5c3a1875ea28f1b240f982d3228d47de2cd841ca3eb083410582b8a2cb184c8b251f38ce61a128f8ceaf20420c84791518b8042031c8c551ef8066084a8f6c2bd046a16828f5c1cf0aa947a605581f90359479e0bf867b0aa1479605f80c1004143f687e83f2a3c7059c8f0c673072d477e3218344a3bb1afc2ad843aa3b70f4c1ff51d983fa475e1be91d0832315a40c851d58e8e1d52547c569151d474e1328f0a8faf15a43eb47a18f421a1a8e8c6cd21891f5e1e087d6a39f473c8e88f2904c23ef28e8c26f04d23bf28e7cddf1bfa098c6e150bb810a083485d51cd8ac615845d24b91891e2e425d8cbb113b6148c4e54bb18a4a14ec5d851cb8a6a14a44e251c98a6e14d44a541178a6e045a8e3c51d12b525362ad894c939f19c489e41178a6a14744e74113822e044c0f051c5807a01d28d1c00f002a01d25a9c6730ce22d4a88ec1ef078a1b041af83eea1bb0f840ba81e0816315d4058817100412e362428b8c9723120c5c8417382e64236064911c8fc305248d14703a35a3fca37fc1f721b9038e84680e2831b1b1c0fa87e081b312a428940d782ce0f640f380d9031a035c06d86d98e121bf40af40d98e061bfc37e86d901b2057a8dcd1b902f60bc28d3c5eb234d470e15b81d7068946e685c91b905e5470609181e5031d46fe3388684a37b0b2c50046fb8ea61bea8c7d18f031d46ee1858deaa373184c2a851b7807601c28dac0b507a2444a0b8c171026a06aa8d9c0b5035146c616d8674a35f0b6c1cb50f3859643ca8d6c10d05e144f635f913ca357031c15e51a1a34212a43538550a3530b6c7d251a7819e0af28d2c60b0c55468e3198330a34312a42a78513088a422a8cfc071233b005c09c519b819601c28cbc441232d4666310812b1db9465e34e86a1232b154c8c9c1d1212546261bb90c50d3e1a848c4519186da06428c7c7050ead1f5e0b386730fae06428c6c36d0d051c062b48700a3170a5c15d518984620af40eb8342a30f170402d841ea30b087c1a58f588f3f0f343cf5183852a42460679090a30300ec8bc516787c2459a8bfc03b009600828bece051eee093c798517b83a203e28bcc4ff0821436e0fb90daa2ef043409f5171853245c28bac17505160ec28adce131b9209446eb47e18bc202ec3f0479f8f3e0a541ff81c50392456a8b9c6a9228145c61748020a2df05c40b99084a2db05c40b980208f6305dc0d646f18f6217da032c5cb00ca1bc28b5c6c10776451a8b4c63d0d71459e33c83af22cb183c35c515d82ea45728b1c05100e1458605c85e30fc1457e1e386c107e142fe2b486bf08751e7e14a869d0d420ec40e891408ddb1e943da86ed0f3e433c16880b90bc642fc3e4825d01c943d616590f4a2bb0a548add14122b31aa41d851578d820fc48aac68522a71f043b051518962008289bc177226d02c6058813703554186363906121d1453e38e87728dd7433c375514d80da029407a514b817a11c28a4c2a301e9026e052809b0041451e1f890fd01c50bbe33c82eea28b030407c42ef82f20bbc1d951438186450614a82baa197432c38547d78d0a0db61b687d6a27f013c121513da0c210ea89dc5b7048544e60bb85528a8b19c42a251378882154a88ec4430115445e220911582fe19ec2a9468d824a063a2fdc0ad01ed17d62fd868d0be9442e36483f0a1fb1bbc3b350eb81860aea86ec6cb07e1436e36583f1217b42f421d50d18f6a17e285ac7690f7542be21d90a38f4e1ee2848c5eb05752cae2f282ae8de3039437885f89317262c29b8b2a8a8719c42a150618d0a1e863e087a09333097478547e3815606aa025c04b009a07823d5c1c30f551f8607185f70de31bc43dd47df9e0216a478647dd8232185417b47d987c643423e9c3e522151f46890911c8f9b009c86e47cb810642423e4c3dd22291f1e1f2911686ab0d544cc47b785a2436a1ebc3d721d51ea610190fc8f3b00d485a47378bba1cda09ec1cb02791e4e01990a28dbb080c36e458b8b4e42ba109c20304250fce1eb83f2855b0f74156428f840e0a3a149c20705250a461038290887f101421f443b8af6162a117c205045d08ae102822a845b08141164229840a08a2157c3dd055d0e56202843a85cf0f641ca42198406086210ac2030429086e101821a84130824173476b87ae41821f7c3d707dd0fb61eb83ec87d70f5c1f5440d88061032252c4070949128620384a08947101c25145458afa15123b4c76b0ed11d663b587588e931dac3a446f18ed61bc20e1c7a903851c163d487048f071ea43c1475d8f521e4a377c7a90ddd002e3ae800a8e3b1d7438e46e98eba1ba236ac79d0da91b9e3ce86e68f171e743c547b58f6e1ed23c0c7b70f011cc63db87308e831f243a047758f921dd23e0c7d30fa11e463e987908ea71f4c3a9473f8fa6) (ReplayFast.packedGroup 6 0xf8c1f28aed15f22aa41718226980f310401b85ad1a0a0c246038713010a330439287a9040a3374154873708ae349a603c7a90432092c66e4a078e7a347c0e581d3140e304c6068bfb035200dc2d6830304361c4c07f840315d232cc92b838d2496301a92bc4030f5208141f083e5154a0894368807b248d492e3d4820507c20f941ef83b9154e089492b86d09967138c5054a078e7a347c5038d1f1a0e0c0c3d483e107ca0214661838d24b62a92635c5ad006e2ffe92f821a940f0f845038c6b187a0c0c57c838d17fd31ae1f083df06362be458183b9016a282a503ca0709c630f2503ca0709c62ffe0428c34940f0c0c3d483e107ca0e3455282a918720e341f0897d024a02d4503473d9a3e31f439e8cb318ee31cc5ff8c79060e326463e83e307be0e0c32d8429192d2ffe1f08cb318f2347c6398bff010a31ac1c687a907ca49945524cb1807232c2659c2a317fd324609886f50ede1032646ccb30f8530b661684ed1931069e0d383d48e7b2ffc39e8c8d07c20f7c26d83d5034e3242646cc7318f20bec3d4832b07c60f7c57583e918d92ba61f083e307be2ba457583b914091cf663987a906562ffc1f19263185a49c45768c7324c62ffc616927124de0d1c35283e30d660f7c92587a9065613dc6468603020e0b9439e878b24e71494252527187c20f7c17d8c7903420f52937c7a906560f8c4bd516b83e645aa931d26317fd49b6115859505c9498e6368c7305fe1ea419583e307ca021463582a91545347e68f8bff07c20f8c17891ad05e6006c30582a307c20f9414d8c6b193230b43d48c79063e498c932c2a918d9498e1f083e507be2a9455383bb1561498638f822c9a3f0b6468f85ad0b5648c268fd265051a347a852c24b1811347e9378d1f0c8e00dc65187a924c213b419090a50ee61dbc38e87af0432189412585ff19dd498601b87a909c610343b9871d24ce41cc1258cfc9a3f328c68f84d709da499c6c44d1f806e49c4931926d24c600dc93083e107c60c5468f5263a4c61ea2938c3e307be0e0401b824924d149be6518c5724ce319c26a8c39006e1ea41259268a4db0c8410c871b0ee24292934d25f20e5347e6198d1ea4cf0f841f18c32a4cb0a3465182d90f523514623803324ce4994934821924d7092c67052698bfe136408087130e361c643c286f70f5e129409785270c49499e1909230a4cb0b64918428d87c20f8c8d64227844e0a3438752638496093466c52618432497e659871aa4bb330c92dc2a919c102161f083e50109496604085410879495e03d829aa4ab056c0974d75831635d422f8d8c97972f2c015802518252f2e5f180311795494e2348ce0a4a3013c8db524f8dbe1d3c1ca524d85960b4c4b547a9a43a1ea2925c66315e949261ef8af4a48f0f841f2923ea48b191c312524380fe0204661922d1a71490632385d0a47f0a6c152523da47a169c2d28c7ca47b35442d68c968e131d1c384523b81da46da91cc2d305962b02902c76f0c021ebc3124a5fa40a297a91bc64b131548d60068017027d48ce17982f10b36005c123523187c20f8c6ab8c331a0d0216042829aa45f01fc049522d87c20f94915c089053548a62ee8394a44f14e45d44ca78b460c3465352258a422ee2911c5ab06160862910c5270a722482492c925116614844974ca78c02329a90fc6d50e351ab635681d309e613e42a8521d87c60f94894c5c100b6091a87cc0811949429e028841e9977020c2ee843c996f020404b4cb38ee21032658c051214d329e32484e50c49329638d86e7012d328e1f083e305f3046430a82f89943084c3dec6e301250d6630080ff06b20b9439e80fb0dee1ef487c812e86b30d5c1ac8c69825e44a431247a98f5231a264fcb09058e2aba619c60b05e52bfe1dc8afe980b01fc04b4bd7803604fa3d4c7a9049232c46518bd706120bf4181830b186632946538cbb1942196c65b85a719520684602802f20e6327c371c6e30e2d32a61f083df07a9327e1f083e503060684602809700f601fc14d8c9e994332c46518bd705fa47e46524bd799661ea4650827d17ae00a46588ca3049232a490e86470cb632ec2d586012426086290eccb323f30f8c1ef8382995348746548cb30f52328413e8bd7005209248fc92078e36084a8fcc4c50dee48343d4827d17ae0f8c1ef8c33240e1f348fc8382a43b32cc3d48ca104fa10ac5eb4ca1996e32842148ca8a43700ec90c52178c1218b2656ca09140e0eec5094ca1994232dc0ee81cb08d2116c6028cad01ee037c2f788f2a3fb00cc097909d043147ee2da841ea2f3180c08384a4996732943d4824903b20f8c35983df15ea47ec8bc91fd0b9e32cc65485ad085608645eb871b00a2107c37b8513242e30cc01d84f72433043c09f5217a40e056c271812e9967485c1b4841117ae010c0ae84311866260465684df08b232ca90bc6ad03a613fc27c84f3186632cc2a8815b2413261c900c9850ab626328fec2810f5145e60118037006632a48bc8c32a3f70f8c1ef8ca515ea46ce35286b30cc532c63d4824907c20f8c1ef82f3217246b43058cb1186632ec26c8321006616ac10c87190f5e4824323838315ea32923d4c3e107c60f7c9008c6923f6328c17990b9235a46cc3058cb118662bac52f8cbb0f520d9c8fe52158436484e31291ff8f5e1c628fdcc6907c6))) (q (q (ReplayFast.packedGroup 6 0x85e07984c509fe13dc10d839b00fe081c10b8d831aca353c20385dd0b4a00c4206876d0ee61c945fc8971184e343210bc0f3098a13fc27b821b073601fc10386a30d62289469e85a5006210343b9871d18ca342c305862b190a199c10b834704a22f22632c4f71ac2101c2c28587020e002c023841a984f041c301800b0e1e011c2d790e0944b17745128d490a8249643bf877b0e5a1b4c2018d0912e22fe61c59106944b17742d28031081a1db43b9874f0e3a4964647858b19e125c6305870b821a0bda1cdc429198d086e27b84ff098a03cc10d8c81192a323c64285a5006210342a080810eda1dcc3c286e9080631d4305810d05ee0e6c63d86ab8316025a10dc0f3053e131427f84f7011a1aac35181cd03aa160c0d6821b1a9234f46a78d250a82062c51f8a0d14860ffc1e28a24843700bc2d3840d005e169c3b687730e9e1e14374871d043641cc124826704a209a45fc8081012e024c06989711a6634b42a0870a97f334a41818bc88e171864201870b179332ac68c8d0b06664202385c403010210e404b843d0126165c06981e70176129c08181050e1625c60c58bf5223e32d2385c57917920c9439f870a922316b410d4461801e006c85940f39a6e2444079846109fe31940ac922117f1244667d8d55241233ec6aa846102b20da45fc40f381e633ec2348d5481e748844888d6919f6355435186b10cbe11245fc8c2708c2077c2c281cd1af203cc06e878a92232fe467d8d55122225c46c88461244a05642a08c652232361a4b8ccfb12e124464888bf9184e33ec6aa81df039a35e407980dd2496489c2328d90a44f15049138d86a497160c2418926a44f118488c815918c924465fc8c2708c2077c2c281cd0b0e489c6bc80f301ba24442908912a44f33ec22d8d54a44b118435185850d62160c32f9227244a2eaa913c5850b06149c913524589e6352a910c5850b0e3442904d20d18c9446627a84bca1a3160c51d8b9f0aba2e92852c5830b0e022604484469b83182c17b446188c2119469bcd5519f716142c3842b083601445fc497188b23552230c97113ba14742304b87816a06aa4e4c2d3139125c66c88b870b0a161c14f912712e12e1e6c88583129a1aac35181cd03aa34dc0d68b8705420efc1e283ff0762266a668d1530d0125c666886b503be32e415f89710ab633ec4b949718b0625c467dc2a919f536c62c2858321b136b62c285830b0e106c00a844693af00dc934494d929a36b44e9856913ad36b62ae856313b92e1e2c1920888c316144e584610d461ac4333811693a343145b749c98d9217840f9848d136f27241f9499f970a12145d7496f89062e1a230c585139a1614230895b1396161c4db86b50d4612243638cfb05a20b1416788ad12de26b48739143133d2726868876488c333ec2c289cb0b0e26dc35a81df0d4607344e684890d8e11846138dad17f209dc15e896f059226b41ff83cd133f0f4c4c183b5133e250c38089d088c3161c2c289b7139627342448d790b06272423080b51b2215744a14dad811a077c2c281cd00ba03c406d88ac9a0b34146134da3821e130a25ec5850b0612f26a5c609223112f608784bc9a8b0c8410c4d1180a2106a682c5850b0e10b420d80511799340e35f8686998328ec65fc55b146932ce33d817f0761319e1058280944b155c2ad8551144925364a2894d128d316e27983688f17488449244a58dee1e2c09785270949310606f8092987f1d4c1cb4c3d987a0c2c1868dac987b36c41908dc0981b165c2534c078dea1b925ffc5dd00fe10f43bf872d0dd21c741488093058641ca57cc0810125281e19982f4843700dc10d473b805e00a46d14591853205f41d543818b5a00dc83942e3849641ca147c3e107be06941ea42278e361dc4104c0370b5a10320d3c53b148d021639e8085034e347c1138209180e30f41908d10844f131410485ad006e10343b9871d15f20e0461e42098b5a00dc2628bfe810b069c39e8d1f18260a8c68387a9188e089c1958d1301fe0c240198d2105c6086c2c78591010a330c1c691ef0412087c39d8729051d0b8e6908d07188e03fc1848033098a0f8c1ef87130e361c643c286f70f5e04c409781891a960b8c6ab83830b56180492242e381fe13142778d450c0649ca113c7a924d603fc184803317f6355c1138d21042603fc26287130e3603ec37b82e50262180c0c48d4509de352a113c033061203fc3d48a070e41069e39e82e3044e069a5fdc5ab0c02086417280fb0e251c865fd8713043216442c682e50e4208aa5fdc71f01f649b2503c29d24b9069e6098d1f1a0e311c18483e5034e2aa414e8cc324b61ea20d3cc4709be069c6a5422785c61cf468f822717f6138c68f8c0d061216b401b87a924be429410c4227844e136c11384e3034e316a113c29d044e30d414e8a07197d089e61f87a9044e30f4688832107ca33541548aa8987f089c6358c0786160c246334af986122be2503c5ad006e0c245ff42278b5a00dc1138c3d24be0e02201c107140d0e062d680370f520f8c1ef821b20e60bf41248251187e0e0432d8c60844f16b401b840315f20c2410d82270e252be62d680370f520f8c1ef840d0ee61c7410d9073062a09241288d030702196c68741a787c20f7c0d34a078c06129a171c73d1a3e281c6908c071821089e3d4820507c2) (ReplayFast.packedGroup 6 0x4984389528f9b0e4a3600b8070a51707a4944c3c707ad1e463c88760a32314dc53f4c3d805e1a1c9174095805e0254343c6e320e506ce0b49191237d065661e8dbb061237c20c9c687032606cc0ca46878c3a1af438287d50d0d4a1e1909284a19b15a483390cd03294a162768c6aa5071afc380528194d62a844f990e11519435e89390d7056d4736121805b239949fe0bc9084a4fb09b41298ef0a4f749ec93e88a3069e229293ec35b06ca23a293dc8ff13160d344595279a4f2262c579835b131149e693c8365069e265a93ccb47069a277a93bc26b04a636f293ac1f1139d49ce4e18537174149c654c853712bd49be0bf83b28487016c121526d9b7a095c6e64b6396c6120c5ba526b8a7622c239fc73f0e89373e61e8dce8a5749ac4ec852b138549ae29c8533174149a659485391311472e29b91caa4cb2ca45228ba121c22f02931c9890a5a2c6a92fc5710952140292ec631028e1eaa92dc45d01f1495e7a483011e29423e35086af0cc508b6847822ca4ab11d402d841ca4971abc350865ea46f075c078409983fa431204ac09900060252913c0510f1148962139036a41307e405580f0a3ef030c15b47a58f4a1ed42f851ed856617b28f1c1c503a203c28edc1f90351474e028841ca39b17ac6a1519988ea350a8c5c4291e5945860048096a2bf07e40784e15a08a10b470a515d84ae3baa1acc31906b144de8fa918aa23f44248f65119859645825fdc30b17f5273e2ad89ce831b12340c6419183d60642870c56b23311c061df870081c707d407150bf805e41ca627c033189d42ce018840ca16315748e650ad87a2457211bc4ef242d053e0a782368f1b00a43c6473b806e1cea84fc3c123c542760f4915ea0cf07ac85f50618ae644da39bc2070e6d1e4e10187928ed71b2c3b54cb997b232e2752cfa105523e0a6d1c1c503a203da435cda31d4a21ac1dc88309d4b0eec1e388249b47218443a83c1104d36468e7825f04da37320a0d0950281361e01d813e9af316c42d986b89ad315a48304d6183f6476a6aac6310661352e14a8cb2922b19dc48a4d4980b2106a48ac177096a15cc2a84913802e47da243c9151226121c2498b8a92272454489848512592456248848f090624526a1c5b9083934f602a81e0846f08dc1a14d3784d609c48e94d339a662e9429889dc9a6714a429b89c69a5b07e406081e09a5334a41848321200134a676a830b1d413496692900506423a92692c30b06123b7a68cc7a9049e092c5ed4d0ba2ca0bda684c587018a0782409c8130b4134160f481f303de227267dc7970f0d222644485211125331e6638cfb1606048c4d54cfb825604944bf4cc7927e28240938a22864b0b6c1924cc18d52424a071c2cb0172125407190e89957125c06285fb83fa17ea647c1eb031d321630484c298f7013c0384c6585a2039262cc033213e086262accc1146d313e18a8218981b150460692589897080c3c990e50e6d2f669108bd8988b42745ff4c4189062ca261dc319246d30de08084cd24a930c626c8624984f148458a4bd9886a2f625ffc033025d2f662c28587224e2f625e4cd05182d28d605a906690ff28d4526400b801621fc5e44bd18a46350a5e4c451089a03cc2918c80978f006c0a04bbd8bfe18925d5c3250e821d5251acbbd0aba2f0243fc00b089a03cc291800b08a2339401780f30016160c2c3858b0e361b9c2268451088e148c03d8c411a85002e43f800a945f060c04b487f81e61194214887e93ab043409c458b805e162a43fc42f08be350a3c6c5a72161165e2d390728a4710b4212922117d9100e30584fd0c59085e3b981830dd2025a005c00b020b03cc21a922117a1002e0058105042e165c29180f30d461ac432f91190806150421a85dba4422fc2291c1050016085c2cb911901e619242c285831b16150429a85231751165e0798435043748845f44217820a002c07986a30b0a1ac42c3865f043634f46ad8649080615046a482170b361062201c5850b062eac5dc852113a9086e21480f2842f16142c18da2820b03cc21a8103a4422fd2023d1271969002e07982171a96100c906800b1b06353c264821701e6100c9068bc90016353c01885a5010210343b681031a96360c2028047020e2fe468640478da2011c2c285870835040e1018c948017002c2638d4b09b63522005cbc90102352c00585411a921694018840d0ee61ba404b81830ac64342005cbc90102352c0058d490b4a00c420687730dd228bc04b400b9792040c2c1887f01021014640862d005e166c3058d090436041c3c6800b008e4382081c5870b062dfc5cd808d1792020430c81cd03aa15e42d28031081a1db43b9876f0e9e1e14374879924b2086c2cb85db094e040c0828a2f146a15bc04881ad0d7e02ec0fa83b50d0218b43ea860b178e070a5e4cbc91a792fe6305862c979316142c3841b00a210b45f44a2f8b0628bc5cfcb9b0ad22e7a517c583144b159c2b58bba8807352c04681cd03aa317c62781ab18b21504512818b188a30c42d38402944b160c51a8407947e1594521421781e6131410b8c4f080e13cc62585a5006210343b9871d1876162c618440798be02340e681d50356160c2c38c590a8230c42d38403188a062c5178a3f1482122462a845b0a05100e017829f186e2ffc61d439b8b4e42b210dc5410805)) (q (ReplayFast.packedGroup 6 0xb2c4488a45178214ac99681230792422c0c780d9176d2b5e299884515ae27f45708ad12116048c1e480d9031e252a572cacb058e2b929a4c2c715a5064e35a933b268602343578973125a1ff445f893111e2079409183c9031e149c4a58193124215ac48d80a3016612a49a3d08b0a25237646e890483270f240c95345a03e192481048dd923a0b2446e534391ce24ba7f5cea91fd60c2478e48ad915a243a99dc53526754c4e1448281009e4c4a64fc53924992ade64f82d3156d4d0655682cb16510db636289691292268c4f081670ad219cc1b6819092d30b2c24a893b12d21c044bc533f92ca0b2c4c4533d85962ae299dc6b50a6e277a935c6b524d5147e850851ea4d74ce49358973255a24b2976c10d25d949ae29c926aa673277c956893286d70464260436186d60d84486836511510d861af836111650dae4c588ed06d6228a64fcc9f166d4cde35a906aa5cb28a416589f895972df41658acaa55f00e40384ac391ee2b0c47e4c9f85962aca5b8cb71078a0f1c45b4b7191860f0c47a4ad98ffe0b243f94ab7858e2ada561c2c911b1241e48388d6924b327c16982cb154d241e47982c911d9239e56f82cb177d22b647382c912691e2e3ee90a08a3f1e2c49289730a3e22b246fcac3120e237a491cad912452b0e56182cb058e2dc2935d26b11652b6695782d3266d2b0e56182d315b1248e972892c920f241c1648922a4d714d4457506b959241ac9358535255f2dd41638adca4d70b4c1658535158941ae935853525c92b269578ac916f60b1c5714ac9a0d62b22957d2af12654c964cb82cb12cd277e4ef8977059622ca926d325249a22a416488a0a66f0b2c5625325936222c4163897492e725cc4ec82cb115d4c662b884c30a0d4b9647082c912114abe835890ca55b14ec29b8adf059624ba56bc5390a4e2b5a953c10f0a014a6e0e3834297632efc5e28569149526ce49789370ad223024a5c927176e0b2c56d46fb85b6463a35ad29b0d421ad49728b768d6b1bec95393190df62ec499a911100d64c4c973806d0d4226cc87381fd079a0a7c31586b512964abc9569324a66b123c24289b8a64b171c75252ad81d24aa42e393251a49252e4ed8b9112952ec637d8cab136726cc5d846b585e60bc488880c50d691bee35086fb01322dda37dc3470df64a6e3508d6116ed1bee98c805d0d4214ec4c58b7721ce4b941e68537034e2d145ab8bc303ca048c0a382db0df6427a35ac6b70d6a044494d494b9316276c4a589e3255a269237dc6fb02bd4cce14c808aa4ff05f493f5331868209dc1a24087810e0a6a98cc0ad263203d2997c2c915a14cb629c8527175d4cae1648ae0a653182c17a5327895a144a49fc1f703d607c449f53258d6e1ad484c5323a64610a421a8e00a64740ac2158e0696ef4c8c5bb853b17614c8e29b89b38a6a26ca98bd317144d4c862dc8418a46f071c91b49b39366277a5a5cb7d14520f045a549b393660b244bb5319892e4c625d8c9d9135e0b244b94117822e2ec23ecc14f0fb14c7e1db83c3078a288297dc1c725f54c764d781e5144d4c36305930ca63317b49739318a63702b407a53198b760a0a866c1eb21994c5e52282c913f943865b48b79160e43845134a03a62e0b241e183c514054c5e1e183c514994c4e35b86a90d6a1a849894b77977e2ddc1648ade81a3003400780d0873b04541ce82f0a62b015420e53138b7e091a409c51f10254c4600f859f098145ee0e2917aa61f140c28586090c554c368c48506974714ec29b8ba2a61707441d952f98ae21532338c1c725f1063e338856302d2063a551c35b15452e8e2988ba2a613049453253078a3e14ac97989cca3870834105820f2385375e6eb82611dd549562dc9254a60b16c42ea530380321072980c20b04fd4bfe25a8616a223166c2f6418f831e0db61b69110a5fb071c28952fb83ae03e20b8c0ab0aea03d407b8da302e206ac01d91e4a5f3075c07b52f782a60d148c4851281af0ef406b52f580ba057a979c4ab0a254bc60fc80c50156125c07b52ef895e11042a652ed807e04e2975c575035d4ba6105820f067d463e84f83c102ce463a973c5b10ba14b961bb8098a5c7179c2d052e189564b7e28981510839462610786150b4104f61bb9189046204f296ec03900e94b6e106820b23ed36466c8826b239d4b6629d8bb8a5af14ec5e152d5824e27aa30dc61b0c3a2602969c36d031d4b4610e828085cf19cc1734a9b8a762a6a967c74706614b36131824b1bb14b2e0808c58a59307e48f290dca2bb45747a3824b1f054576131915ca58f09bc12a82611de14b1655a82db15754b0e29c898aa583054c1a252bf919e14dc44f47a18d8a18743d052af8a6a25ca3d0c56920ce0f243d04f1984620a026e7cd290bde349669292af1e323d42694cd291e9239e41868f14832b06546e752bd8f82340a95dc53916513c6618683211e314ae60fc8d08a5674acc13782631b914ade0e78344a56b051c6aa52b39e8e098470950bd8d9642f43b552b18a722d0a957cd251cf94ab63638700a557372479b842d1e8d4aa629a8986a54f276429a89de972f14845cb52a5806e1032951c537254314ec5df529f8a76262a94ec48516c14a6e08a81e0a5331abc3508666a52f0aa439b529582fe05e4260529382a60d0a948c037043131ee01e8c7aa4c3) (ReplayFast.packedGroup 6 0x14ae29588dc927f24fc21a84291bc5096e76b8f6104ce096c77052b58b7a1ae2529c5d118cd249695185d8920f249448348cb91960b4c16488c49197294c16588caa563461c15e85eb26412a0e54188d305a62a7a7b8c24b04be3dc215fc20b057d4ab6009801900e532160f98ae492f3142c642850287e307cc1f8472f8bc60abc39786c312f14a8e13f929d8b6e1742949c59b0ba149b62da85d0a4d7167498152698b364c525d5cbab1fa23f9c2768e949daf3ef476b8efca453107c02a9092a44b014403951ed87a6439a8e6c2cf0bc212142fc51cb816a06ba8dec21f1eb52c3e5ec80f2826716b426b810123f904b609980050259272658d8b0311de2724587518f8b6a17524f9c203049e012490f821293cb27944f982c913d1452e0c3818b1d1d28068a58a00a2b727a454283c114e929361dd8a4ca29742d41679121944e2de42b18b72a16b2edc5e085631489280654a8a9d0ac627c24feca0113f942be8088429203d292e0d18a4aa14718f4979435b86b64ad22f2c5e522953e0e32292928487170412144a582021292032c49300c93d867b0824d1e1516ee2dd91cc9daf09447ac4dd98b7216826dec02f04a2268a6aac64d0c9e3fa2444c011002e01d2409c8131112206a409c813102e149c44348138a72204a55acab509c2138c74c427584ea1c8c3b14b97a2ba2e5a64fc013003201d261fc0511a851f463e8912109c6132476c4b9197222e825e2c5b908f2474a2a8c1cf0aa100260c38131001202425d8c035006e39e25d5cbab1d32139c7484bab89d613a47ea4ad385820b3c5694b979e0a3f841288f5c926f030c07848c1918224da5c8cb911386273628a89cc972314b45cb4a0194020b041678adc95871b1c85785f693332b0c4cc49fd93fa29fa5c6c95f12aa0b244a74acb959624da5b1c51b15211e9636387a508752d6e2dd91ec968f142c2974ae78b7211d42f648c1a16a2302572cacb22152b5e7de8fb3085a377a565d0b512052b16041922895874b1c966926c957f295453e82c915192af62d48f50957709946e8425d84ba2aec6e68dbd04b6370a55dcabb04ce09346ec4abb957637f212ec25d04e209641328ef084bb2af4771825d1e512af6134824f1ee12aee1288dd28fbf1f7c2d585ad1fa92ad67ea84e51d21292e01f84f1226926664cc8de9149636fa4cccab513323b8255ac269049e3d8254dcde904ce36fa525c26904a23742501ca030862108c6f14a039bca10ac7e7496b858a25aa500cb75058a2b124feca990592295a4f1c9e31bca3f842168fce93c7278c21284331bc5278e6f484271fa5277e4ef915a93c340446fb842d203d25864f085350a6e25824f0ca9b12b9277e4ef825d04d23baa4efcf47049e3e0a4d9c9b31c0e38042128e02936726cc219842d204926ce912902a86d718541b549a380fe328249fcde908563f4a3d6c7ad127e4c724bcc5c70bf125ce35785b925be4c824b4ced709aa3b224a5c1690aba323a4a4cb63091e4a7249dc5a7187914be8e58ba3138214bc4ed49378d920fca481c6c90bed23fe85185f491cf2d0c1a989d891831b242f948b58d9217cc453d0b522151eb649f81ef03d2251a3d0c1190a0d0ec614a817507a20ec23acc08d05491d4e96986848e8b043c30b473f97222e345df47119bfe036c72b47018d2e280c1e492e48d8b0f64318834f05b61f6c3a487590d6b35540db83968d2f2b941698aca8d1b01c4141451f841a0a921b6c90f079223b2192d0a90535063e29a89e281af1ad435080d71ac22b2449186a11ac2327a06bc6b50d521a8435780d7266e0ddc1fd90c5076a0f340f181c5038e0d0416c87dd0a3e063c4ef933f12e61b141b6896901be25244d1870113c1063e0c783250e7e0b2c29c8a44864b46f4525418f864a1a3495d81230a722d545e0918f031e155c2a8894a8d1b0b2c45a8365024614e45708abb0c3a2eac84f43259316239c091832516b61eb45e2432585961b1c24a8abd0e022b9a0dfd24d0a6e248a0c9c56b0d19035e35a85df03260ed499b83cd0f421a5c06b933f264a0f6c318834f064a25244d189e105b619cc35d81be864b1b0c4b4897281af035c95882cb0a722ad206bc5df07b60d6c318832524d2035c5268a1d0d760b6c33992b50e8a1d1c3a9871103760e5a06bc0d70a722d5206bc123028e0d6c06b432585960c9439fc53913f90c9616588a7116a14e4091861d06b62aec96283250e7e4ad245ac5392681229e0a3835b15622afc09180d785b6059c06b92b50d2a30fc3a2469793be1a5c99e8b468d2f07b44c586970596292c5ad8bc502460b6c3d6cbb1231d1a5e0a3834d157a280457382db0246427c06b87550d2e4b3a3d0c5df24f61e8446088b1114a227445188a7116a1b0c1ed863105b619cc0dfd09f0eaa1d4c3a387ad037e3552460c53b0f43277c4c588ff1182240c49b81e502460b6c4d9918e83271ad40c98973255a4a8a0c9d26b03260a941068ac30d420ffc0e38ad70d5e1e8424a848b0a7226ec98392e28f4314e499f893b12921e844f0493b859624ec3d0897895af1ad44ef93390a6e239a561d2e715ad2ade55b8ac294570ef41df8a2aa65b0f245ac4193816a064a989c31b1da948e61658ad095af0e0c989452ba4724d245b541938d6a4cec4b981930166028c0f686b526764d0c357934115ae)))) (q (q (ReplayFast.packedGroup 6 0x1fc35d858f0b1a08b414846bba0e61aec38985930e4a0a4235dd26120e51ad61a782db0ce61aec30e86b50f9e1a0235ac7430ea21ad258fc243019e4c0a23ec1c72189054631385a0814f16d420c405588fa120402a841106d2010407a8151090d01562bd81510b0221e42bf8b850afa2e2402a84f9081e029c8d08641039e036223ec15118c6489c9ac447b9a62348c2748c4282a312040a8847d08f601548cb85710c592b6e5228493117d221e13d85d88af307f41fc447da69a2c7c23dc47b00aa15f42bd89d308fa189c96c447d8afa15ec6c2447b80aa18240a886a10d3a120423d415180aa120423e888702a21824302857915b633042894adb80aa15f42bd8b9b0c4e2b6a2bcc05502a2221c2bc847922a105464438d8f02a211f42bd93531105363e4438b1f8afa15ec4468883882616820a8c88700aa15f42bc857b110622340a8841308f245442d04151910615f423e857b1736015458f862702a12c7e441857b0afa2234971857b110615f42408d8f2125220e443847d00aa15ec24084412326182425484131106376433b9194910f2c7c23e857b0afe2e54443857d175243ec96985a0a1f715f42bd857f175211042be857b0afe2ea402a8481232613cc2da935896eb47bc01980ff21f52c7e2bf857b08fa2e542be8571175111f623e857f0af6272c2bf857b08fa015458f8a3d0afa2ea4262862d0c0e418258fc57f0af62c7c2bf857b0c321a540dd81b50d1e2ecc1e481928aab16d4853447d8afa15ec23e8d8f0aa911f6262852f08fa120422084130aaa07742bc805525ca033406281d7098a18e435c8cff0a26152423692af18c52d0686283d488fb11f42aa48e791ce2dd20c9c56b231a064a2aac57d0af64d6c24085551681454697286090c0a0764289455580aa12048a886090bce15542d051518d5e144c23c8cc08aab167c262862d00a9029e05385a08a1f14c44dc40a7896a454202ac57b0b02015443c857f170a029c287855522a318f496f40a7814e10bc32085b526b210c45fb8369007a15c406c81cf234115562bd858100aa21e42d0450f883a00348e980a7095210446314055814e110402a84130aaa029c25a84a90a1e33fe20880130b41143e240847f00aa104c2aa850f0af64d642118c6319fe424c0e480c50ba2175467191d7124533fe350930525ce09f4331405580aa4d642da90a718c5015621880a7088215fc2bd88870aaa10bc2408cff083e003402a841125f2424a67fc5e70b6a105c8498bf701920da401e91508aab029c220855498c710c42118be48aab15fc2bd91eb014e33fc240935518c615540e8909325f22e543108b1e98c7120405391930afe15ec8f58887085e33fc33b85b518c615c45ca4cc1839e075c6608554a3d7029c9a786af0d5211e48f58512a69f1204053934f03ae2d029a7c481014e144c353847b88f62d06220909288f7074423d8554814f33fc2be857b17764d5c053935095b715f42bd8151977214ec4e940a7814e15f42bd857f175218e4289888d0b022e24218815115b62d0422785049683010c221908a95b715f42bd857f175216045c480a70c72104c28981d70902424c23f86a115b64b143318bb7269e17545b9827d05922f720a8c57b0afa108c21880a70afe2ea431c89d30a2605448508b4126b2141c5f2803b00e201d48ec827d16e60d4c68a53578afa15ec9ab5155a2aa0fba9acc42f0846354a053c5810afa15ec5c480a71b1f03144938493176d029e2c0857d0af62e242409359212615fc5d48413082a22342178cff0886168425584b9173600846c7857b0afa12045db85d50926249c053935c9b1f363c22784e11aa54d762bd857d111a421407a53598afa15ec2bf8ba9111a16049ac8b88a6b714c44e95359a5c612ac9abc9d31b0b14c45cd4c63898a361426a84d918c54d562bf857b1765464e2a6854f0d52464a9a8d35117714d4e2b88882a5f315fc2bd88870b022e142be8ba90d524b8c25792f88cef19dc2d053518c3a2c8a9a7c57b0afa2edc249892723b2463a6c7cd8f09ce13ac631cd53241a318a9a6c57d0afe15ec5d4534b8b0215fc2bd844117094d26062910ea687004c00f813a978f003c5e353418b6618f42d0533f807a458a99ec04309ea104299ccd3b22361dfc38e933918fd10fe01d9162810716042be80830bba10fa99cc58b19c54bb60d092eca23716042be933889e313c488d44a18afa15fc2ff84a0a677099c6275339810210e267dc187264a33ec2b65337830e15b2992c57d0afe0404251531d88721d3c3ca4cff8846356498e8d6d264a1b7c2348c29010233fc64d80df005e024a992c5810afa1d3c21c808108d230a2990c10f00414c7621184511ab1180e30182e4a60f133c63542e38b5a0b8a21dc6c7087542f60fb90bc8de31b1c24a90cf0de14c0e02d9302a0db41b41234f139e260c841858e9ea607170420e4f139cee0c3478952f3a2ca0bca90ac5ab24291836308860d0d710b5e2c582630e2e1cd416b411f80d2047c8f752ef8b6e0912972c6070c0a1ae2969c67725dd4b3609a8137018d2cae05e8b2a8c6f18dc31a85a0a58f178424685f6a1fb07cc87e52c58c72197a95dc1f300c20b3487ed0fd01c93d8636680989daf06ac04680849bc7144402c841e950301042084a599196296446882c7150123767f384db1fa9) (q (ReplayFast.packedGroup 6 0x25c2301c6cd0c05266e4da83bf13352dee4c4834913612cde50a8b5495730d3455c4a83859a29aa486ca83166e0b44167890c966f24cc1668b7a951b422415e491d923a2cdc5464b6b969a3ae42708ec2969b138c272902c966f0b345b54a7d85a20b4c53e4a5b87922d32462c8c514320f1c8ad48d394b60b2c4694af3a026132c80b499795e6265c1af8b369aa33b2c26e8ec8884316f431c84209a9f131426484e31e96486c73e4d3f8c72144a569cd390992136c2708ad304ae092c7a58f4d046e3d42569cad304c63e147c382371f112b4e7798eed046e3bba560cad315820b145b5433581e6014418d831d06063a0c7c48f67007625c4840810d00de275419a92c89a7334e477382571e7534e6131824b1efd34c6698826304963e02698cf4104ae3ba2563c2571c6d238e3db88e305860b0448548e391c60b345634d239a263b8c12b8f289a434c642854d1384c63dc2686c69f25f9341e30485a0935717244d544a5899a129267bc7dd2155338685c8faa999b030c15e4cc392fe14c45814cc1a1de17ca65ac645258132b67d783091d311c863908f3c992b382406d8fcc8fc30efc16d91b123aa1f8263ec2e1224d31a6239930298c717fc90a4c5f86160c741908e9c988f311c184831b1ff1311e76183031d4d1c260a3870906b5310e1a982c9159506ce2b181b2921f0b4c47748d5921e23541698a84921f0b3c168890e984343fc3154c1389fe01e250cccad263e28ac50c4be3816a06b2355c0810d552ba619582fb15d12f4e3b287b5258d2f2e2c29168967302340c84abd85a612345724abb82a61914855834504620e22258c5ff020231a20bdc17b0962153a559d095027d2a962d690b294f700ec99048ff89be137474c46c78f522f4c12a8c6c8b93270c2e489c08d231a441cb45c98b92250447f88ab03ce12543638a7b087643cc4b689810f3e26742e4894111fe22ac24a9283138d29ee2e48a5d928215a44e348ff91fe14ba4e2c30d1e1923fe4e386cd03fa439c1e68401133a26444c082db0b9225041e481670ce60e5c3a887cf11fe270c35e91f291ff17244a08569138117262e489c510231b346b046f18b3618b230dc49511fe43a22e4c1fb07a6271c1ef88110de222ac87380a90d460fe42e483771302264450a899d02ea41d483b9113035204348bf845f218117264e186f1115629744b68959058a270c4ac85c90c8e271c317861b0bb23fa252ec1fb07a60fe487386a10152270c32389c7018624dc3cf82bd130218bc30d899d04ee0efc4ac85d90b9240fa378c3d31386191c4e386f10f3e267452e895905a22604317861b077e3f3252ec13d1322260450ac3bf0d691bc64e08d610d3a0f4c4e18647138e25b42f182cb130218bc30d8fcd077e1bc44ce917521e127ce168821f0dd702e42f187c90dd6039246dc24d049e377a46ccabb1eb123165508a8513ea0b241dc8a5d052a29ea301c3790c76199a083c1070c051df62e785a0888f111c23647278a26078408791e48e433c4c7fe83091d9516362d28abc88c316742e942bf841a0afa170d0a1211108b61218f82845718ec1a0422988e6489a102c0db0125023e1158ce107c20f9463e822918420a8414d8c13011e0c741819230811f31f4017801b0f52092c10987130e361b9c2c68d07011e118410242258036003c09c420598fa00bc1f283e1184248ac65b8d38811f0f941f08c21245634e40408405076a1ea410281cb07c60f7c6238b39030a03fc04786d1058e089450a422998fa08ac1f083e5045a330c91582a11a720a6c60984050102304c017801b19c21ea4125858d1a0e0c0c17082130e421c4c003871f045116361f083e305e10b866098ce107c20f941818aa50f52092c017830304260b844f98be30b1a034c854458d8e2e1cd438d86e705aa0ee4047422d98fa0ed41f083e505160a940468d1f1a0e0e341818aa4845733843d48d21053e330c610822b17c6012412a82a318262f2c1168c7c8457338469088d9053e308466187a90546304c63e88c5005e092c69c87370e4e1c943be87130b6a41cc2c685ab0ba208ac6ab92310cb60cac68948d999c234846a882a3182631f4017858b0e361b9c609924307c20f7c51783d4918b48b40468c7d0f5207740e583e519c23084125922711b211cc6898d3f01ee09f406f88c491b348b461083e307ca489c2398d3f1886236c55980df11b20d4c4504ab388ae304a46dc7a907c60f941ef8ab311b60cac06f8d1f1a0d310e91381dd0396310c239845701ed310e0ee92270d6e125c8494c218f520aa46614bf5a12a361a3a1c1ef03e622ba35dd14b1c3e0624720420781ee121a081c20700fe1b42023cc95008e040c6a7858708ba35cc291c0ad090d0a462c28587014d040e08186bb17e9040e02385870a4603b424c4047820630840238d970b560a446b28c430e8642946668449187a03746b94291808e365c2d58c210522310e1308cf68523020401790730e361b9c04980db19ed011e6108cf704c2011c01785850b0e449c65a82911aca429466682a904590a4614887438d76353a148c081080a036c023802f040649146c180930dbe1b44148810718be002c68684ff0b6a182c67f40478b0a161c02480468d7716142c3842d014e03ca291c5871ae6148c21380f3244e2fd2148c10101fe34346d88d82845b) (ReplayFast.packedGroup 6 0x11f2689c46104b5311e1068d128d2307b4030815e86631a441984a7d841e311c79a417f82fe29f27bfc013003201c27bcc37d00ed3dc658c849511dd3d9e47f8e949eb307240e880af035501ce01e80729eab2084426855d10953d4618592149e97138426590469e83137426d84c7209128962b08a248d771aec8924d8387822c32682ce5b206a061c75e4a7d841e083433d83b282931fbc3f987ed10061fc40a487f894b315a4342491d91c62962482c905078a0f0c51d4905963a0f1c50548cd923a29f448288cc87d734141f549b78d9226da5bdcd8316f53ca6313911e9e27018c87e4ef9892a446246cc27b0ba91d2e46d88d88e2b1d2c38a4ef38c760d0a4a5c12312953bc60fc80a9126d0f3e1e78d4280cb0b440324eefa59e1d52776c4cd208d2af62f08abc9dd3131c7634af395e6138426490229d071b2416485f89c7312242f087a49c5b1334271902698c700bc6314dcf8c76198a6cbc5ad2521353e31d833e9a8705d41d54d398b5a275a462c6cd21cd1c3e462870e9a631b341fd4d238d4e1a74331449f8a8232ea12dc49f04b5344e05682a495ff0f3c57f4cc398be311a632c1ed00c231925a3c14707b6432c8e04b1f8d520aea2d7c6730b5d273e0fb83bb139d2bfe83a912a95fb0de431d8341038e1002570d089234d2b4e58f82ba918b0f1c50c470f94324c7c57f45cda0423d2418790388a8f461c8d38d10817b463c05e80510b9a151c03b45c59a52349421287208a8f1c3c86a930300a202f41058b1f230e16ec84490910c8a4b7403a803d0076054c2e085c50a262b4c3c080f7212643b40fc8d0716960a7c462854725022dac6e78a6495bf2b7c18e8c4695bf2b7c73f83071ce12b7e182831f1e352b4e2dd91428e1f02f48c385bb211219140a990ab0e1e144a50ed1a71a860af2387d1430fb91716387930300ee16ec58f8a010b8924d657e8b09165e0eec85e45c58e1e082c2e091872112054c32285131a0e014403a803d0076142c2979221017a1c3c844864500ee014496e888900ea00ec01e89350b8a4c0c978820b0b82461c0a985131a0e142c33290d524ca498c24b8d288b8b4c0c84892f104162c7c2e091872112054c2898d070a1616ec1f284811b46424c87685c50d3a1b3c33290d524ca0a7c1d78a1d16d62b1e29b89c28b8b1ae42a585c4926b1c3c58f930300ee16ec5008934950f14ec9544a01892e258e22a9092926b0b3c387820b0b82461c84481530c8a144c683807700a201d401e803b168e1d6c33290d500a201d401d803d0a16330c2e58d248f03125c981475b83fa1002387c0bd00a217368d38d43057a030c03b40bd817a01da2e2c60d0981164e52b82c714fd10f61e8912e8797365c54c40bd8e1e0f9c2e6805100ea00f401191a325ba164c05e80d3048625845638d391dde457422f844d1a62020404986df0dca1ba4392874f0eb61dcc56990b31c72163c2e285ad053e0a6c21e8f4d1e660e2c0c5855b07951c3e05e870e8c8b16f432290a68e1f1c3c4b045cd817a258405e85cd058a4a844ec45cd80a2164c05e82430f02295c6558adf0b9a10742cd8ae115be2ab4315861d1ea2092c7c4478194ae1c3e2c980bd04860e2424f470d82fa4cca2eec3bb23e5164e2ec80bd926a02f416fc497244d02f61ca893501de01448cc848124420b7c2c983df0d9a10041ff86b90cd6125c2ee895d14ae29c454383cd23da0f740a385810bca02f453b89f10f02059c0f2870c8bbb0ed48f685dd0b5e14dc4b145dd8a6e24e22d7c56903d644f22c9c2df171a0e8629b89fc872b16f431c90a685bf090c028849f072a0b7c1d08d30893f344c93e8d228743113449a4395804601d216fc243126a03b4563808101a60cd469c82df0126164c2d786df23a61d3c2378394866b01448e242df81da2b1c04080e901de01448cc80d32442024c36f86e90dce1d3c3b9871b05be0834214849f049624442d687a9066a10347bc84c507423e242768bf51d050e863d4865925ca194c35c84c909b60e847c28f870a9219f224fc05101da2b1c214820d010203bc8cc9221192e353c859858f0b1a10f432c92e50ca614fc35c85a121ee117c14f91b51e9a0ffc4a6853714010b7e04080d301261b9c38d86e90ee61b7c3928e3908521d3c3928081080a38b4101824b122216b47aa85dd220e1c3c21e838b05be127c7b387dd1f0938e685985c50b5a38b677c92971de12b1e716824b158d38b671c82631c5924d60288ee907be1b340fe807525ba468c01e8da30ce2342491384211a22107432f8d3f0b3618b406c89349dd3463c77447219e261c82774c051048601d401e89fd1dda3ba4777c4231a713b9e7738a629ddb2e5c774c537171929be1af834d14dd3b9e53582c914a13a762b891a09bb315a494483c7257a1d826cbc8cf0596295a419c83b0fd60b1c4194d85929e0b2c44f4c7d8c8a4bda541cc7d1505360e6c182d1059e22a2541cb09150623ca63ecc7d11da0b445314c7d859e0b4c4634b7d8aee111a49ac4ef088d0b3649a82cd16f92416167890496f736144af4b5d8d3a185a2a3c5470aed2d2e22a850a949b11fc63e4a1d9696293450e83c716b929361dc8a4c932f265c5bd8353069a2c226c7c52d175d361645882cd1361360e44f895505a6257a6b9c14d1a7d359631c93269aaf0f4c88649b5879a))) (q (q (ReplayFast.packedGroup 6 0x87c07188750582082c7ad83c310a10cbe107820d075605d4071832f0722209c1e28820872700c460243918292038c107820d075605d4197839102de0e4c10f817f078e21b42b182a50292082c2358f5f058602b43f9439390aa0f1c411439190760f1c40f432f81c605241c9832f043e0e421c9c20f041a0eac0ba83ad0cd605bc0bf814910aa216441b8823058207a42b19156865f082c0b780e307220cbc1a5837f1ed50e46107820d075605d40bf883b107a207c36081e903650cbe071838b02fe083c10683ab02ea082c7a9816102920cbc413882905821b041a883ed0ece1d7c3ae90cf16560e3c3e58544871f156c415432f84163b941068f5307160cbc7bb845508ca3dd47b9910121ca24421adc2c103d2455a197c17f065b15a42b1888c81c7311c071416f841e082c10683ad07561a9c95b40e3841e083407183cf02920a9c00e83fc81c70e44071816f0772217435e87ef0292208c0f3851f011a3be442d40e381c60cb4071859f041e3fcc698862a865b21341fd86cd0659038e1c8816f02920f741be83db0bc61af41c987ed1316202c05c863103da038c19788470ce611c40dd869b0fb61cc43a490f1071e0d6a238c1490bc602e40f682cb07ba337c92e432f82920f74107820d02fe0eb41d5832f1095038e3f68391029211c441083c1108e05fc28f8f55011a038c426447182920a9c107801d041a11c21c9c16f06fa167c3158149054e083c00f801d041a004c1c98adf027211c61e783fd816a48fa1c9c16f07220df42cf862b07b605241c982cb041e08341fe83cf08e218747e64471841e46a443443fd841e007c009813914fa187462f882f1036048c73a4393841e007c10680130726200435a861d0fe229f41e7813887b7213c3ff81490172083c1068819112e07b450a886702fe0f3c1d5888f105a05842be856307922d1a1c8c39102dd0ee6107820b06ee0cfc19e869f038e0ff21c8c81d031a226c29c8894865f19ac0b0857d24b906361be8d3082df0524107820b07220ee40b78803113207d424a881d00c214844f9888b196a217a0b7c3b9255a0e441ed87ff02de223c0bf8867041e2064427806106c60efc6f7832f05b621720b7c1f5029202e42bd820f041616740c685d31032213c030836302de374c6a7821f10b905be42788190b3a174c0a483dd041e007c00990c306f2065442e811d0272051c36c8d4302de219a1edc3b9255a0e440a482c508e20f6c3fd818d0ab605242f186bf0b860e4c66091be87b70e4495683b908e21afc105859d02fe1fc433983db091211942b985710fd21fdc0f583c102ce1d4c5a684e3031a430c7b68e0088c311844cc448984160e4c8be43db8aae15a43f480b507b511c60a486bf03ea125437690e920ce47742ab8471011a4462238c14901720b142f185f70f721bbc6328815100a0f6e0fd87b087730e440a487eb1082210c16581f50bc612541dc883907b6207c0fd8ac30aae156c41e817717c50f6e33983c11ad10ee624a8149041e08341e790f520ce207a1c9c20f041a1fb41df83c90fe20f3c3f44391912a0e44426820f041a0efc1e48865079e20aa1c8c7fd0032082c0098393072201bc6ea43918ffa0e4c00c8013072201bc6e24393907e018440b4391907e052400c8013043e0934127885b00de0cbe2ce818d1be60de42e941499012082c10691f702910afe107820b196a167c2ce8d4f102506361058998829320247c3849910120cbc0a492db09120e4424587fe82930cbc2468809031a083c105820d25b647d415b87eb0d5e1aa40e881c903ae470c1d9814923ae1f9c29c880082931fcc0fb87ef057e200c3f68149069242f42ad85650fee03643fd42bf876a3e041dc418d831a0cbc2468809041e082c10691f5056e1a8435481d107660afc41c883b106a358440f928310850afe404832f031a0afc1c6c537101d0afe8fa820d04160adc0e491d7057e0cb6961880a857f1a842cf820f003e004c6b081390c5634a20c6c32f0af620247c3820b041a1b2c0c6839305a60e3437f82bf23ea0adc35785df016e470c1968856871b2024197818d07260b4c107820d1f560e347c6439387220e4c1dd8898872702ec8fa86af0bbe470c42e839306a620621c9c76b0ece1e0c238418d90120cbc0c6820f041608348fa82b70d524c2c43343919f0e21ea0c6c6cb1f0e0b4c0c690db0dfe0afc431817f10ee156c43e42bf85a62f4a0c6cf87076a0afc431851f011a0632197c8091f0e21e4246883f112217842c0820f0416083496d91f5056e1ff424486af0d421aa405b81d10392470c1d9885b10ca0f6c196886f07fe475c1da8817112621340f686c30d8a0b6c7c983930e110cb61ed820f0416083416986c903e63eac7c68f5d071e0e44196832f0f5512364048f8725b612345cb84890ffe122c43d4b978b3a092410585d5172d123640492db0492082c106801311221ff416884892266431a244c8091f0e123424487fc891b20247c38495091a21e23facf151e460bfc73c43b98fe61fc41dc87e8891312243fa4ff98ad2436a15fc20f041a0eac1d681d10d520afa55ec1f315790fc61dd83f09f130d9c95d4f87819e17ac15f41b3841a0a9404681b29f0b40f4798830b1fed211608e830d14f92026422853710113e0605a851e9a87083c10683d11a8511f619f833d0d3e) (ReplayFast.packedGroup 6 0x1bfc15f881b07ea05d400c801300c601c43a442bf857e1bfc3b042bf857e0fd437f817507121eac1b2868c857f0e1415f880d0a72216a15fc6ff0e521eac1bb82be8f570064105801300de1184403472987ea05d400c801306ca1a341bb806f00c61d221fac6ff02920b2c44b88190a7222421c2c6ff01c605243d583850596225c1e68899142a219a1c2c6ff070a0d3c1a6881a870b1eac19486ff02ea038c00c80130d1a0fd41c280710e511eae19486ff02ea05bc84183830d191d0e7178e3d0616392a398c20f04161d0a37fc6ff02de05d400c801300e2052410587490e62018c40c8807101e178c141827f03e6170c1a38493136d1cc603087308e93083c3a34731841626642e181491032203c2f181f306ba26dc24a88168dff0064009879100de082c2ce85d51332210424986fe8d1b083c336cfbf1dfa0c2c7d141758292167c0ba816f0d1a0b2c161866d10811a360b781490b3e1ffc16287eb0cdb1e4431541758d1a1d4c0a4859f041e082c31586ff0cda05d42e18d4f0e9221743f7885f0bc602e435e85f90f721bbc632880c8dff210c3f588410e621bfc41d473181c60f4c1e6883f0e62207a3b5c20b0ed51e4600c801306fa01c4980468d8032082c2ce80130f22174434647918032082c00980710ed70a0c32d827e8ec316742e881608ebb419476441698ac605a23a9c7530ffe124444847538926123c3fe47498292082c8c247479b7e46ec6ee47439eae3b841858f628e634a0c41c472b859607d405c87670dde10d407247298416167414191d70ba11bfe0a482cb0dfd1c3e74c8e8b061639ba384c13919591bfe2f180e3076a3212376c35f1e251b660e981cb1dad1b162b981770d891b5602c8d3c8d9707e405585750d8f45b40d546c583f21f8a2dfc21d0b7e16dc58745439e6a0c3478840af819a008204fc0af013e422a0b4c1690a861e44945400780a201ca000c001000e04ba361c3a307a9198635786a10cc11afe18782148d6b16dc105865725ca168234dc5b711b11a4e2dc92b486631d8c3af87470ea20cc2341cda3011519be4e28efa82eb05d4336c2490416327c4cc4635806618c63008f508bef0f4409c43f18d820fc22eec4dd1e95174e2f18e828b330f9c387458d818a28022a2c3b515bd147e12588da891b16148a842e3806e0b8a245c7b7119508462cf8210840318d410044899a321b1a238c5ad0b190ff62d3933a87db07dc3a143dd8ae24b4a1edc05518a50f3e02a8cec877301546a0439180aa2faa1c7c0551aed0d6e02a8d70865f0154657432d80aa346a193c05519910abe02a8c88855b015460c42ab80aa3572149c0551add096602a8d7c818f0a9c0a480c6801300b400442238b364c32110c02f1345084631f87d88403166c97041b3876e28aa0c8d09121ad05fe3a58ee11dfa09646df41758b3e196c315416f829205bc16382cb10e105be56c814882cb03148494163843e37420b0c0190416004c3464129865a0e3c41440e38252038c0b2801f002605844288f8110620f0c09c881d024605ba0b0c51f016a1b041a3819102c607a494581b30ec21f040b0884b02fe211c3398a59109905860ba820d0292083c105816120e20c2c77a82a91dc9058694587610f8207a43608dd902c21a020b7c149041608347478e8705523a020b1c19102ea1b041a3851f104208041bd882302c60b6c1eb88250ec205fc3e08829237e156c0b74201904205242cf820b041a18ac100882e83230f141e3882082df350c415416383e607bc3f380a910090586107820d0cd619cc1d6886481c704a4071820f041a21d428f8163032221840bf83ab02de350c436816110aa15f410880e3104e052400f820b00262124407813903ca048c5a38e8f05563a020b2c1650a3d08462b180b5104d0646071820f0416064442a821106f6353a108c0e3109221d40a4859f04160834439862b040318747e68f7b05523e520c8c0e302ea0b6c42441758292083c105820d1f223e941548f6482cb082c13f80ad1efd058e071816301c621d46a18827079221220b1cf8110d504a609480e302c63e0441341638252058c7c0883082c7038c094816302ea147c05a808d0292209441580ad0fd202e4248916a82c7052415382c11066147c054881e825305d407181490402060c435832f032206e40b3816502c6218441c87e510ca0e4416085690ec61d7c3a090cf06b61a4c337866d055e0ab410f822304420a4c429872b0e520afc36a8599068e211c108861f02520c9a1adc35b029106460718175030621ac197801f002606443ab87670faa0e44430886f0ce6427c35f85690d060f3c424830b07710f3e18688488723052436081e9213a0b0428f8839107e02343eb419181c605d40c1886b065e1c140c887510ebe1f3c1c883cf21390e46430886f0ce61afc52c41918e0a038c0ba818310d60cbc106839110de1d640c843918e0a083c1e7909d0ec21f041c888650ad2323c08e8d030c32211c62f88451e210e4638283cf213a1d843e08391213d0f3e0a482c10a3e2ce441f43918ce61b0434083910ad2060c00f80130c3221341858845077304e473a4391a13a1d843e086c10bb90cbe0718175030621ac107820b065e217c65a888b0a3a2252197c0e310ea210c0a482c1041646f20bac32f108605bc42f820f041a0eac0ba88310292)) (q (ReplayFast.packedGroup 6 0x82337c8050cdd20a62799216904f209c41488a302562272414c125024e22da413c8ab11de048c45d4825862a0c647864823862a3c12410c98b1546259240fcc4523dd20767818f091e0e1bcc717481b950e262a40bc1d3039606aa40ac1cb03ba03da3f5c6770a99013602687eb00e1204e0ad87ee830306040f045b38b660134038480f8c161df48d2480d862a0c647a4480b994a084a404c2c9116916ce77983430b661742403c5370fdd1f9647a87e5161920161908cac900716ac0198d44813b027484248018d0e163c400468781be00bc34387fe9003037c040924f0fff00bc57c47fd8c724b7a3fdc1510a451fe67918fb704963dba3fbc25304be3baa3f9c3211d791fc639882f4890b1fc42428c408fe32c4c2478b108fdf02040c3802d012e301c09647ed8cee154a379c101030e00b415f86f3026105f60be831505fa3a820beceaf06123fba0bcc17d02f200823f5c0ad0ce11fa62928a90840b009410247e7a022056c76247e585a62cba3f1c0c9017e12622a1ccc30a8639d23f0c05700a607823edc1190c2a281a2ddc5bb15a6090a3ecc7d90fb63b642738ec68fb7133c2688eca8fb325a476e43598b560c24019920b06b21f1438e8c4e8faf07848b686b08fab13dc90b47cf8e6216823dec6af0b7a059420e46d5a52618a2005c00b0da91ad600586b48d27002c34947b780164bca3d8c00b15651c9e00587268f57002c5fa479d8016342a306c00b0c191e4600592e48ec3002c8364141801605023a9c00b1a591d260058d788e63002c8b2472b80164372394c00b2175044e00581128e13002c8b3404b8016012a37fc00b21bd050e00581428d73002c84b46b180164262351c00b0d71078600581e08d1b0d1c69b8d91153505c60fc81708a2b14543468a8b0a422a22346c52d16c514564ac895b0a2a2572291c6370cc5065e005819721310e6e00586d508390a46027827b227504163de839a8017488400540f38a3a14dc4c140478b361752005c00b008e0414291829117ce03cc22c842f17d9148e20485228bb73234312410585220412291c523052203ca2c3c51d13791616006919c8b0722941a488a88a4f182c2d0400b8522002c35185850d62199c08b42bf8e9e1e14606421b857e15a42ad8a0c840f0d3459a400b801608745ec81d501e5076e01d813883ab16dc13c85d4839b16dc2ea4105886a03ca005c10501e6002c32d8585022d041600581050a464914217843503b6176c0e68dad043507362a0922117da11742ab81d5023a07340d58583179a061c4a241db8b0a160c29b8525175248846d68159040d04162e1800b03b6041427f8523885216142c384351a222f9a230c55b13dd095e017921483bf16ac18581de840f2fc42a08be880170a4400541dfa54a453c6cb400b81e6118465c81db0aae1a340ef82070a46095c2938c811806002c08e879d0a1236c463a45278a4e1bfc60b452781e6076c26292a50ee61c742c58bc88a4703cc0ed84c518e233946058251254a002c3b983210e3a365a103ccb90d1a077c07982070b0e02b424c42078b0e148c5e841df88d203cc23081db098a16142c181df18e2302c128800b030e0c8462c80ff0202149c66b41df81e6118412b87090dfe077c0e6858708b6081c645470988b6077c0e68587040e306a37fc0f303b61314005802f030e162c190871b18b21b9c8b0468d81e611842c38d01193a098c3468d5b0dfe30ac0058187012a034c06f84991afd1bfe2c3845d0a4635fa346c26303b613144eb4675918622f42ad88be8a33169401a840c898f02b40d844bd897a28da113c2271b2d101e32d85d883b7076c20384c721a1101e2c18a25080e15642af8a48880f160c5128406898f076c2c184c7197e28da263c5830ad2158c5cd44bd8a3a28ca24ec5a9225a4a920edc1db0aae07340ea8b8683b712f434681a1023a076c263855f0cea127459683d3183a002c37f8d1d0b0a2ecc28c84dd1786196c6c546ff96f20d7c4ee44c78cea076c3468557039a07542c180b507a606ac5918b73098e0d7c4e944c78b062c8c5dd8621097a047437f84c71a3a30746c5865b00151bfe2c2858320d119d60ed85650ab219d42c28583175919d628a81db8b0a160c0ed8b9b0a3a2e4a0edc1db174a16148698b9883b71a341da85570b0a07342c3855b172a46d41e98b4f16322da437f87e1167e449c0ed86b1068a0b6433a87510ebe44744e046ff86be2702346c557039a07545f1449d8b0a160c5d98bbb093a2e9230ec9190aca24aa2fcc2c915c9149e86c8cf088c3168c2d38c9c87eb0a0403b43858632055c25842bf941e158c59141758eca1ed435e85e3092a1cac2fc40198032213429b880a82df0c8474d41618dbe3012037c6390cc5006600c820b00260afc0b0816f00de1faa0b7c385057e0584400816f02ea0e0c107820b196a1fe429387e682eb0ddc3f7880302ea083c00f8013142a18743f88f0d15fe1c220b7c385057e058440080e302de0ddc3f783cd100628543f84385857e05842ce8a530416344c3f54161857e1ffc0ba8149041e082c3f381611a9e1fbc1a6868d02de0b143c887ea82c30afc3f387ff02ea0524107820b02c21fac1628731043e1fbc65a87f90a421ff20b0c347057e1f9c0a487ff0bc60df40b787f303de05842e18753136d01be0378460857f) (ReplayFast.packedGroup 6 0x20ca4ddc4b71a7d120e99a89bb09062762587cb0f006a00c470f4825904a39bc18b8e9896133c8c406901120424a14757443d83f210f2557cb0905822aba411c8231d2527fe4ff8f0a968f344485385e702c92ce619a80bd166d18c63188faa966f463c420cb3710823f3a59bc42308523f8259acf031f520c2c7ed4a51821e076a3d0c10d0f41235e46b8a6b118e0b2c52848d791ae0b0c1688aae91af23cc16288d696571bf43484ae39d260c847f14ac186ba0d8c4d549ff9d2e0c847f4470f8fbe2b8c337c66f0e1d27e601b8b2a8b7f0f8c2df49e5a06a399c0c28ed0939b27fc4fc82cf13c9152e01b854a845b014441f822d0835146e28d89cd13b1146e28d8d8e957f2b0455f4977806225da595c02f006638921d4c29b07c21a8c1d4896895c718d4635840d1e1a481477d4a9f9d2613ac7f14a2980a246624ffc9ff145127868f28832895f12bc3f548ff9c7e3ef477e89e11f69237647f88dc93c302044f048ff89c213747e848e591fe3d9c2728fe691a7239446949339aaa3ef43248fbe91cb24cc16282d111c924ce57182c31265234e4698a9e9627442415e4b0f9c8600b4748454b806238ba2a4c54b0a9211b24ffc9e5058227fa4fcc9e5058a27e211ec23d0b412bfe24b81648323090c2e0819095f33a5c78583091f591b5e39b86d719752bde602809701023e2a26cc1c703510e1626c838482eb0b4c0ba4ae595b23ca2341c0bf0d052b4e0f78ad295bf47d48d54ab98d922ae23fccad9223d1f4e56c87d2849b09343fc414d829a359256cd2db0031064e0f28192896313642584ad38bc6310a561c2d319092ae62e591cc9567083c8b84aa3a15608f48c44a9b86360c7475b48d989b62362430c8611aa12a1e5438eab099a404a547ce911e020c247d348d989c22362543c4c909c63ac252dcfd51e020c8474846359faa3e9c78086351d21203640691f0944f296c4aeca27078a0f1c5074307863a0c1c78b48a991520d7c1ae895c9153261c1b38a68867b22a4105833c94fb00848f2868287470e8c152487789a621dc8244a739bee098479143a591120a941d2879c944f2c1c1e48a2694b729245bc83c3165927765b683c91445276e30a92950fb9268630685129217261c4ed89a11216277252cc2990765081e103899594b2261c1a4899494b30d4c1af8af094a73c747d882611be5045608a81e0849b1ea4126825318d91fe63fc87a880eb014403a4a4386fa0f52360c1ef078a1b02520c2f112260bca360c6c122a928ce93f808694572e945a783bb16d10f5e3608cd107ad28565348a9d079227c2506c9af0a4a2dba503c9470a4a28f24bccd8315ed06ce0d98a5a90eb44a4141470794e621d438387d88227140c0898978940316648ad49f384c23d324f7c789244e45124b4c0ef01d20782320c6410d4519be08e866e8e97147c77e8dc304aa3b8a28fc74b0a3e098412f8dd28ff333641258c768fef1fe43fb896893d70e7c3ce427193d609c479982651c0d09c613382711b8927ae8068f1d04d237ca4f0c02f020920e620988388d031b0434091532239111e05f844693af4b142798d3e938b038c0d681af007645b24deca8f13d5052e0e7808b029502c63a980b0935b14844d549a3937e27042ad89c69073012c41c49838ace15944fa468d8d1a473a4bbc0351c3525a67828f5d049a3eda4b3cf011faa0c2c7d34141807e05024adc5591485252e4f0894b0866109c80a494b9bea10946fe4385804e0e124a2d303196924467e58de1085a3f02485ca15132923f601a8e6e908310bc7e9480d9082203418b8ed491d307b445f48a98c7e0d02410d1c712b90d964548b28869f20841a7836515710d3e1a789768ec31d8413f48db94ee19cc54e48d990c23b723b0c5b70ec1232e3c8860d0a0d230e159827e816302fc058487f90fe15a42ad8a408cf319e43be48bd8cf20eca325d0110c964112379ceaf2036394c80c86f3203922d628e89ac869f0d3c4b348a993b2048c522467b8cf649ba452c7910c55226e85591869133110c849489783960774078489599ee4282449cbbf166e2d0a3f0c7e1047d223e0fc81aa8b7f18fc351405387ca0ae415d80530b7d222e7958f0f061a39ca43ed1a7083921ee005841a8b7f16fc122487789d21f6243ac7d909da29ca103cb07040e26ba439c6790b4119065e586410b4121c647688a306a623a2436cf37085e3cea435c9ab16ca14845b448698abe2dca433c98b0a722c6230ec61d0ab2156c48f486583e222a2431c67725fd1c16382894a90c3138c27284df2099190e349841c8c7f190c31f85a08bd30a9c0a485e902a2492a42fc6530cb21a8a42ec45f0a15216e15f876c90b333348cd82bc8e4334942148720832b1c840ca842d1a49215e22d80f48237046c06348559be610ac80348538852401a427c84f0c9e193481f48519cb640d48178ebd0de640ca427d00f0c924032425c84b1cb5213647e83531215212e06f80db1c052126189898a8f9f08743d487ce908f08743d481e102961d82422d2ab108a371c2198f3a908b10942138dcc90873dc458d4841901a39e241fc0512606287241ec31523f920ee2299092907305540f04837a01e0c8475447f38fe640e241ac277227d20ce0fe80f6906337142168f32905f39646d0842d1cb920b618c8f34905701449574805821a))))) (q (q (q (ReplayFast.packedGroup 6 0x2dfe141837b22512c6e4788b07960e0b4c5944357826e0d5a487cb1b121e2c0a199c33324652d9e4838bab0c212af68c390a1225126769958bc087d7424498187d324d20ada1d6c8d903660eb43834175956a23647478de1104e331c0ac83eb1386271c4e0817512d9237e491924d0a42237a08dc2b703a2075c08d4919963a24644ce8b6917420b4c48d499da4ea267248ccb7f12322d9c55e8b9c933b26744d589cf137d2de62f48ab50cde210e421861096e308d411985a105de44da2f4c52b249a14b449142b98bd20ae245fd1a52172141a3a2c2b90fa60adc35786a9018e04343a24869944a256c43488bf1586291250cd2b31e0a3f841348de4940f17a44d3c0c7057525e67848fe504d2379a0cfc19f12f210a44cdc4351c1525e60cf90430856384a2ccce0f0866413a1dbc99b076e0f144d3447188e220c41c0914f216506ce4bc8a190b3206ca4a1ca070a6e14744a149798b3225e450c4b6d8ad2158c5db8b7317122af44934a8587922a12468c491091e23425b2c5a10826130a10fc21f11c102be06480ae96bf2b9c3514b599c2a417259cc6410a25067e2188423085e38320cdc19f03360782593c00f17ad28e6045908a945b13842648d888c2323bc5818aa9163607cc59c45458c221514181461196be18424c3cf2d1fea0c2c81643a7960e2bc4556898715a62ca217bc1e1074e0bda511ca39144622ec55e8a2c90bb36e458b885d085a3b6c0c28e6c963b2db45d38b83157a247a58bce05205210b481d45dd9e821772505cb1d0ab62c5a482cb19141615a458e45598ab21594593454589b613742a28f3c91ff241447f83c5076e2d624dec9bd15152d7e26d84dd20592d265b48a37078e2e92482c905160d0eb6659836b075917762ee904d0992417a308d03d09c240a22b3c6110ace15945094611941e15ac59643ad875a0eac30892949673178c5654b2182ee153a434c86916f12926524855f147d24ce30685a086070c0c7c247b786d6352c3ee42f385e644443db486d926621b2089c41302252c3e0408ef6943729241df8a1a91fb42e42a14307806238d2181c3071e9e0c0c80146418d4e1abc35986408fe71fcc47e8f49063e39e2585c56b13e1289e1e390da922b24542d0484b9096037c0708da0941b39047e280dd1bc12656513849106d91c2638485a08b07160c43848b99c3e0374749436d96e20db445c414b83ae052a0f3c1e7115d22760fa81eb113911862b48460916b283429b88b49327265407985370a3a0d244c942c7858e227a4d0c5b50b424d044d04afb9fda3c7c1859016858f2554163894e84d7097c1358dc895f302cc0224357826a44da1a5c34b06ad2bae91480a694bf37dc0ac8eae8e2b0dd438a821886af0d5c52f46398c722c2a410d30310412abe08a82f4954f10ac7d9435186a23fba547c20d02a20d723a5d2ef02fd147e7828de504ca3eda0bfc17f0e96147c93b497b8c7e0d0a410cf83083235242de83428fd3208429b87e88c7305740ad8dae863b0c7480443a38a221f5a1abc3a30c710d46810830b1e450d2e1a5835712fe0d444bd435786ce0d5c5754a6f8ac6249a526c6070c592776346896093b70d7c8c849b186023bea41bc8371e390bde08a82f6931f0ef41e48b5e92b728942b2895a920b2bec1dd8b2c91b324144ee8b028ebb41943ae84df1dd11d768328eed0eb921de32c879110ed218646c886092d710bc211904a8d271a4c20f49698a6e26024a2c485128a40924a9c42320f12516635893388523d1a47fcb49077e2de247ec31d26251fce3f98f2e91131c3401047bf8f2e1efa43bc67d10bd05a65078b23160e05a4596454586063ff22a1c5450a85217642e8e610312389242ec18b030a3b22349d0f70d2513660e784d880eb01d405680768c6b18d4387866f18d623f242dc6b30d4a197a3ecca4d04851bfe412893313150b065c686ff12ea0b044d84115822204523adc5e919991c1e38387d909d621da37fc2cf12d518e64a9834912a901d605e80748a372a9c77344bf87a606ba1d2c3d323b50e8e1b18a6e84b7146c5c8422d965226242908b2080eb468c116803b00e908b659c845b04b608b403b8b39092e1bc48e9435d8cae1e44316425b845a217403b8b39156a125c444835d0baa166c12d82f50cde2abc4c0425b80ee2ce442e822d092e0d742ea859b1112117c2268ab507c61d6c1d184bf074a20945b2825a874b01dc59c885d045a125c1ae9305156a191c32e86ff11122c3c38789eb07490d7659c86650c720dfc366835c8c7334441d1c3e302a642844a289db12d10d761ca865e84b73bf47468e3f1f663ed47dd8fb910b60822116d18f00ee2ce424b8d1104b62ce403b885d06ba117c2818497111203a41d1822d26520ea657c8429151d0e8e8e984a90c722ce490186590745096e59c8077092e344459c807710ba125c22683a91ec22ce407480d3045a4c0c12d8a5f11fd0ea659c807710ba0d7422f8503095218e424b8c9f240619640a883a381de03a40289199107e144434983a903c20e8c87b485d8a5e0cd442e485b8202216a42ecb3908be4c3a412c8251dfa3a341908fbe86bb217459c434b86c60d741a5898e955f14dc58c4aa7955e0b3c1628aa696df0c5c635495f9b0a257a5b2cb0313020d9c5324b63a2221e425a6ca391176125451b4833818a) (q (ReplayFast.packedGroup 6 0x3bc03a806d00a214bc2858501073629441c1916f141911de1d38537130a26344be89cf12fd0e6e1f181530fad07fe5e39135268d044e01080af113103460898087068e01d413b80d106fa0dec0ff839b084306fc42043a98de218b4246841e873719641ca805107ca151c1f58a1d052a1e440eb887701b218b20ffc05100e200ec0118647073607fc210850721721c3c3908906873701441f58a1d234e0a5414f863314820bde0d9854316d625120ffc4c50fa242e45bc40d18226021c02880d10c5644c4302860900e2107420f803b0a2630840eb896281a3021c03a811300a201c401d80d106ee14bc45f85c510350346043805100e200ec008807504ee09240898019068e0e0c1f183a90736141c28585750ae21b3c0ff88cb0b7e34845b28cb502a6034417b439b88ee0e6c2958a5b13fe34e42128f0488ef241c55a8842884314ac42043a98a8e0fac14a878b15750e6e55a924d0a662b2210bc2171421044e043805100e200441cd807506f60d1c7bc827700760e5485492af08be108499486590902006424c8477234e044c24d83d10db221dc35186770826237c1d4841a89370dec00c8a4303fe0f8435186c3107221ca089c0192396491c91f81ff0d461e4488b8873022618b2210c4810a1612648d38b6716f242e43e8852b14b610a44ff439b810e117c0288071007608f6987852e82d300c420687730dd21c74049922f07022c3a06bc5b9214d025605e8c3f234e035a043c39b03aa025404385b50ba21974501823d02d20a8c14f8497246e47dc21044719a1221ea1cdc93f012b021c98d839b05460254043889724da48dc0ea829f23ee125c32e84218b6a49ac57389a10831106e07983a6873705a404a423b87420b020b4d26d010e118c2da88c50cba196c07185c309020d1c44b923723c60a94226845f092e16843f691e9014e1e243d6820113421ff42c285df15ce126c3db8543052a05a42b387a512690256043823b012a0f7c0fe88c50d9a0a8c1e6923723c606c468480c108be11341cd841b0842190c2cd867d0a9e12a4378865e812b025411d829f07d62dfc4fe8b7f0a6e0b0204ac4630129085e4fb8a09127a2b4c5024095842e021c04a851b08e2090c4cc4471a3c6117c8f489cd08e24c8a04ac08723c63bc404a81b3264508ee231823b010e07f41ef923723c6342498190b710ea26644b0447187862a12034c02900d10fde1f5912884770e2410bc0870f020a0a04ad143052a4562043c217140602548c78087053e0fdc1be83eb037d085e04a83f7042e0df48c74217812a0fdc32a865d0cb6021c14f823b054600641a38471047a117c46e84b5089a1f7c8c785b515ce2d7c3be873110e62cd44b3874307aa0204859854b042d12d646e823d090200643088501231e2b9c306877c88e3021c14f823b037d0fde9368094876f262445182cb12c90cce7378c6b1d2108ee8488498812b067c04a823b16fe090c4cc8337127d08ee04a8087053e08ec2dd8999066624fa11dc09515ce00641418875243a17042d086cf0c1a2af204ac087053e0faa043c347012a021c8c78279076e196c1bd837d140606fc2e785c30032469c06583eb0f121ff43be891304020a5400690b9027e150c4e4823b16d50ede9368094847b023c2158bda82eb140452784c2810f02548c78095010e0df4936408788c6025424c8279234e117c00c834724da196c32e85cf0efa06fc152849908ea021c28084ab0c1a47ec00a9246810f006404381af02e9021e03c8b27010e0a6c0e28708832b2d642cc8425084e38620c0c6971159032e95880cb019e106a04ac19f0302065404a8811037e24fa04ac19508be0604231907d239612640c1801907ca42b48d385eb2562016c2e08357122a21dc49f8499234e118c22f809515c243541bc8a830a8a233204ac24906fa0dec8d6823d06060edc4178987106216b423884e7192a02521dbc8ff0a6e0eda11ec37d121e4c8c11dc52911fd065649f84630302117c11e82a5032a24740fd8086832b060422f91cb09322b848d385eb0476065211ec4990302117c8e5823d10ea41aa11ed1a70bd608cc0cac3570a5d06060cf818108c60a920c0c195030208f41bc837d211226641fb8911066f0cdc1e543f7832a060411e837906fa42244cc8a15127e0cde29b895e832b06040ca824313320cdc488833386660f2a19bc181032a090c4cc8a15127e0cce29a88d2832b06041418875032a278c0d689b2832b1b3c0ca8ae7170508f649f81ad26450656367821d0f520a6c19981b3001e005400d8911233204e448388a50329060614a898f264606cc1be8295052e0f9400c819f09322b8423b92b1234e17ac19b823d214224cc25a84b907ee06024c7c2952646206c50d8535131d2b865708498972743dc2df4a0d87a647a2425c84b14192e4612a824b1b912e36063811a970f44c42e84a618312062c7134a4fa54e142a2d7c9e714d229b42d78a609307260c4de40c78fa612cc0634905927a14e450745678ace2412063c0c7056d287e5c3891a931f263c52783bf143d286e50d83bd26592e1e498855f124d09be13782631b95219e43385c890eb0ddc43a4add9fbe399c06d8e108e030b441618adc86db270c45582d3135506b6483870106d9021e0d69113010d24ce1f292b10b8224cc1704b83841a170489488730b7d) (ReplayFast.packedGroup 6 0x12dc14f84512122126424381ad081e046c28287db018d046e043822d01aa103c04480190c6e114414f8d29171a2a0c0ea8235023616842598a0685df2c945828aef130a2b4c55542b59f1e1f2c7ec411b853e046c11a82b50b42072458f8616835b0d1c0d68f8d1d263f8c7eb8f0505de312c57182a7108506b61da85e9054e42441eb81ad07a20e2469487dd164224641bf84eb09a23b3a1c4c7e5121e159458d41ad876a0f5488a82a721220f5c0d6895b10d2289452285e1146106b65118b6d163903560438451096e0224116845b08d2472c223840f035a1aec06a899522c60e2206ac7f301aa3f120d6c2a5035a1314282849b090e11fc25d891c89371fcc72d8d05206a40bc75e8807141d111e1b484470d76126c4ca8388888f0a940d6884b088e121c23f85e88977241c1bd88fc896f119404344b59e0a3f8c17786308937126c7e24073809e01ca1c4c84b1dfe3f347478321116d035606a8a1285df2a7c7ef42b5853e0a8c11a82330b421b1c1ea8b7105de0ad4444408981120e2224dce931fc63f7c06a84eb1475123623f824288ef02bc971909288e34cfc1414089810e4cfc9368088888f1fcc68288b68113022414140d59fc619fc7ef4089810e11a4116821d04ee09e41c1907b046241ac337898b011214ec21a88a312ca2624724843101aa1cba222c445005a00cc71a44459cf200bc713442194c2341220dcfd71d263f8c6258f04859b23541668aa087af41447a28f9f20b6312c76843a39bce0374723437f9daa415c269905a845b08b48c78087074613d4116837f214201d4228845b0fb20e6e4cc87e8845b021c228839b0086116c2328019267a4834116829f07ae2c8409a83d1083619541bd877d0b9e46b430b86a9084210f63fe84150225106e1c185d125ce1b3c5c943d784f204e44ea83d502120f5c177877c845b021c00c839b241a4cf423484510086116c13e85c308ca0d1c20d8b21026a41fc83e926d0cba19541bd877d1a7e108414687f105e2184c2ef83b10e56078c46f88b5118208b421e83c510963f0c7e38fc90a8224a221ecbb50a3a2f02210c5cf0c2e1aa4575441b84f204e44ea858502120f5c0a691fa87af0e0c8ef85d087530e0c8508116874b0bdc14143a3a41a021a1cdc08708b6114499e82f7087e0a0a1b5c233226d0bde981847f15790ba630e8a1e811337ac3248de8810f021c044825b84fa01d20edc7d3056e074445e41ad83660a540d6404b833a0664025417580224a32094d029044e3cc2082c48f10fd03ce07988f309222ca2079c493091e23c2068cf091a723f4205fc8011d9902561f082f081130224043809501ae2f1451486af00ea01b4056804d08da144c11b8089010e02542dc8c3f0bd620d406b8c7d1956492c1c14095811216e40438c3f0bd620d451480951ef2108204aca29012a2102044c08701a2034c028834700ea092413b806d199a02fc30c8175015a01346d1881503b60e541be837b0cb2217c1d4866b098a03cc0a68d3f01b24ca43ea823708da223c4208089054a0ed40948113210a01ec08284850906252434082e8820b21b44fc8d391ff63b148218e5f06120412094c8410252096a044c20d02260222094c96b0b1204a44ce886e84b721040a48ea510da10a47fd8ec51efa397c7cc83091b7903ce02883a9098a02b440a8da30c322d1c2388d1108aa11040f181f901e60ed445a83d704b62104174c99d0b1225aa12dc841133a14dc4a690bc81e703cc12d89530533409469c8f2e84b722d41e1894281e7210445a841b01e626744ae895283b718ac898862f2146107a0bac0bf010e01d4068806d0492014407680e908be113424b91d324d6344489886f1029a0df426290850e1a05d43658503148606cc2548877011e34e463c41758faa076c69f8b2103b221da05fc08700ea09dc0688ccd00da01441cd82e906fa0dec056804d017e13140ba90a31a7e053492f90b904b6142c2c684550aea49ac53e9085053e0a642a181b31289096e0568a5109e2443c9a4844682eb2d1c68890a708aa11042cd8174817f0344043807504ee33341cd834700a201b4174837d06f602b46d1804d072a197c42d83a304b634fc85c83a524d602fc0fc843d0d8a1b1c2ab8d3305ee121424189490cde349436085ef16a50bde6948476817f474c2cd926b1a7e02b442d8051017e072417b846d088a006c1b54445a10a111426042f7815a01b422a8577096e421453e870d053e0bda1d2c58d0826465c98885a10972044a05fcda301ee342405f926b210a0dae4dd8b7c84b702b46d18b4708e23444853844103f2166c25d87d111b234cc12d84bd10d6210494582c90ece2aa44b68ad10e0a2b3a174c0d1010e01d413b8ccd073602b440a8da300ea01b402682e906d607f42fd883308e202fc8e9926b210a16f4993436b80a201d41c186cf0c8a4cc435187a10f3a27ac55982a485d302b440a8da300ea01b402683a305d207f42fd883308e202fc8e9926b210a16f428984b7074a2df2174c06d07061b3c32293310d460ba4850854906d50ba61078051168e3444220811305d21a4a1d1c0792432361c0fc801f08e21c9c34f8b388737021c03a806d00a2120407780e908be125c8e9926b1a22166c1cd837d06f6216c557848d0a160e8c280448d810e1eac430872112d20e9a1cdc08701d2))) (q (q (ReplayFast.packedGroup 6 0x9d62ff8c3084cb019c0f786c90b9609d434942638b6a199a127c6c70b6e05fa101c665187504860a983f6823f047c00f8f9d024210a47cb411f9bb6047c22d842b1f2d047e08f8dda8243116c7cd801f085e3e7208fc4311f3503761948372812316ac014831704ca0862024c049200a10b42179000809301246f8842d0e4101260248069803e10fa024cea7086613140248df106d2138c7fe4049885a400430e82631ed2012478d824f1d4e10b480084511ffe01a480184671c9a037408f40699d4e11447ff840504c63da40248f1b049e10cc2628033085a40041018a811c9a0374040818701221b7c37086d10cd2048403444339f5e098c7b48f1b049610cc69c8ffc88673a9c2198449803e4cfa219c2631ed23c6c125842d200237c4070804908a23ffc382811f880a00cc10180810ffe1b7c37086e70da219a438d811e885b3ebc1318f691e36092c22d8ffd1a72117c26d900284c711248028f1b1f5e098c2198ffd07021c6c3b8842d01a61c3c92885188e1f112480284330e1e3ff2384c2a107d510ce22d842d1f5e400406f8704885b3c6c7d78449200a098c2d3842d1ffa116c23490011c9a11443438ffe885b10b46f88449200a3ebc78d804f04c60e0438d84250dce1dc48008c690a3248ec384442d8892401478d878d0e361b9c21684331ffa3ffc23487ff1c9911267d784491c9a1a6c3958df08e1339343978f1a8893112434d8df0889311a47fe84270e1110ce216843308911cae78d826101b61cac7fe8381084e1c6c80086e7089a1cbe3ff8ffe8e57116c390c431200111267fe844920011c3e2168df08e1b007c03b470988c6400228ccea709c61462382c4691c991c0e13b807489b313641e483c714c513664f383c513d10fce2898116813f038c04f84d887db0fb41f946ff80ea2b5a371c28100e91b6601790f9217d1b2e12493050d8f0924362c0750d191b0e90e82828d8300ec94745598cca1bfa266c4cd09c61562266cf39099a39da35dd0b923ce46e2318c631218d1a5e13d91a68d270b3c1b383f28d0301d407a467d80ea03e2337c0752181174e0218086867f4ba4293833e871b27e44bb43718e9a0dc200fc0ad00ea49b48ec806d003e489c97887ad092e0da403585c30ce20e342aa814d21464b8c08942df8592229c2e9401f85be007a276c2b51fe627548bb857523d1007e00f922683c713b4113401f815a01d493681e3003e15543be84b91ae5078e03a806d00d619bc01080c501ee078c93691d90b860e361c6867d112214dc40c467d81c60ed40a485e310110e361c6886e8cdf19c403a926d00d601b413e801d0886044c31b855508da1a8433182370a2519ae0478d390e7919767d98d391df919567d98efd1f763efc2738d388b233f5469c8f0c8acf47ec2b345638b2226f2230c46113e22a7454884a90ac5118623085690aba2a4c2548a9688c327b44fa84a908c1133e26782088c97131469c46438d3e2d72320c56501e902c691b91e303f202c48af46338d520a7487545ef843617ba30bc617174118c65c88dd68c5f02b4860462b810e11a442b461d884e3ff230bd32f16d1184e3b082888c23082c02d80208c1b47ec0cf45fba3f624fa0bec17d0fe9159e8c3828484df09bc2b345ef95622cbc1648b0c8bc30f7c8f190b70fc1177e92d80f08b9b1f0c37b8bfe83eb0fb40fa41ed87da17340f689088ac7158c2b48a9483cf07940f3421f91f6087c46745cd87da07d44d745998b323f3a2e2c01b095a4d1a2dfc231234d07d60fa8864812b02543f845b9833204e22ccc4e31d25147e2bd857f0b022e12135c51f04d629ca2c8c98316162a722c6c4e30992315a2b8d10307a9159e4f98e168acb116c0434559899239ea2abc3d70a25152e439867c8a930dfc18e898a8747036c713434f95ba0d3c1d145479e623fdc17e900a896712cc2ac8b2d0abe2c8a2a2c84d1161065e0e981968a671c0c15a417395b22c4a050c0a102e51476107880489e308342d044d3841e203a261c20b108d130610787ce832f07140cb44bb95463e0a25bc3c50d0112d662a895b149112ce5058b188423084411c85a08937073c0eb8a38829718fc0a541898836062c0c48e20888f00bc4054137826e04d401044218842279220dcea92016061c727434f81c2037c6d44341869e49e4165927a8297052c1a0431f82b605746db41f183e22272189c2311f050aee88482ba856b0c7c15a8313105a39d2189c313062239fa18fc83715363cac18f8e7287af1a7c320431d863a173418983171e5d0e2e7a2905b1cce318c82a437f86fe4d121c4c68d224605fa18ec5cd063a3c8a1bfc64d0c9e417215ac315061e0c5c761422d8c96410a0eac74f087106f67f985910366213c4c541ad822a0bc208dc6c907e63e243b181bd1655035621784311c0d031e84985e7083d022611680d505460a7c0438451096e116c04480c7037e06b42438647023600640ea840f0a0a046630a811908ed0756043822d0112035406384b7037e2394151829f08a2116c0d684870c8e046c208801103aa0f547ac82f121260dec8c7924a83ab121c237838b07a2445415a8b4d05d242c42488b9a835b11147ef8e931fc63914782818715ee1b8c3c9411b8cde03cc22284b4818f021c22880d5053e08b415390910932121c063841b1f19031e043822d01aa) (ReplayFast.packedGroup 6 0x131436045498f5231cc1958c76851f007c44b4131811e04c41478d8d192e0764171c4db1a7104c63d4808f19f2325c171871b0dee31842a483e107be155c6cc92671a1e03fc18483d5011e00c40c1839d0261155e0478c97250e31822a4cc2303a7039c04241a987c2072c0e983df035206ca2a1cc35250e334a28dc0a902e6223a276c3d7268d0646170819089b314e4380439d89c6023a179c18519b90446178839d05e6044468444c3891a121a260c0751b5d12966b990a105e909d638c87af0e3600cc19085ff094a09d2257c1ef0d250e3600885c485df166c25742bb8b3e0bba0fac0e70e5107b6204838c83d707d40f641e783d6079a11fc2450b36082c15d823e875b0ed41d6411b859e046a1d3c01f0b650e26124838883ff4d0c0ff438390ea0a2208cc20f02310bbe2cd863c842f16d457541bd868e4bd43154189813a0a920b9d16f23c503be02184f5226903a63328548813b02742de84970aca208414f809d0b7a15942bc845f0542478c8f4844d08b6125c240817301d2003457c80790a0242e47f980ef0f121872074c57923c647a427680e901df16bc1a58295222a085c1d382ef0a3615747dd40e9a60609fa04ec2a1053e05cc00f807500da01ac04e849708b6117c2b280ef01d2150c4e286650af208745ad86cf0f5206f435882b5031106f614f8579003e199403a806d041a3c6411c84c1146606f4261409d80ea01ac036801f05420a7c0b9820d1b4619c404e863f26622acc3ee90a10706461c2a1438388ca0da48f489d50a09027615086711b4601d400f829f02e6155c371854308a211941b491e9013a0e0c925875b02ca05c45a38d3f14a2136204ec06d041a02748738cab0d3e171468845578e0601d48a6804f003e19942a48171018a44a410687f9056644dc8c384b90aad16f615080f48b5f06cc2d7834b14a506264c58af50312241226cc7f30842085a20dd2a30511098e83785a104720bd20c4c189083639540c28eb282e7098c150817300ea01ac00f854308a2116c62d8671168e1ef4289426384c61704278426382e601d4036820d0c1218141318297268e032a131c60b0b3605cc03a827700d6091c85590a682e716f40b9820d054203d444b8497170e18dc32b8263151e175446186b884c7195c31b826282e705cc2de86c705120a7c2bc82a101ea478c22d845f23d2158c03c885d162e13644fa41738b7a0a2414f8579054203d4106845b092e19040a8862702e61964410834a8cb308ec37f4173818617040b946418d8e25822dec2a10c81150e04386e2895b4b8c0b2409d813a27820b8c171003e080698186e282e31cf4398807500da02b424086711b461cbc00f926b095a12142de8171029a08044eb908505ea04e434e865914b2290c2a145bd86d21cf2256c73d06d21cbc03a806d0e6249ac0358383090202b433889e1095a144c2de841c8e7b1cc403a801f010e1cf489482808e7b030c41f473180ea20841bd873f0a76120a397c4830a4a267c247896e8e57089428e472188d2021a387c6c30e1e16d41438431085e37a2387c4130d8616d42e089df05061fa2386c431085e37f2382ceb9084a3b02361c5e702ca4cfc2da85c10d8516963828f470b4a3cda382c5a70b5a410a361c08707e90e6e7918d3920210a1e20982870b8216d405e839a850f179c20b8165050e17042da828300e200f404342878bce05942e085b507ea0a1a114c91d010e0fe2003c0071d9610ac2148228800f116c36180071b7610c476a46c39dbe116c2178ed4845336ec0038ede817f092403a4007800e3b2c11484231da9001e1148ed5003e489c003846f049239fc74c846908a202fc71542298452116c76542298e1a39fc74c827b1d0a0b8c38d87710dce1c4c3a785ad006e007c0288229244e4abc766846f1c5602048598439012e158422f8edc8cfb0bf4024466b853e0ffa32fc9d7070518f631e8862844f0c84113464b98a24a1c6bd44d59fa2089c78444cf83a207240d543f390fe42d2125c56914dd077e1fc8d0d07f5068e91c8ba0832f07440cb414199fa135467740e783be02340d1873d0f52092c0a0808f01ce292c5168d3883bf068c04780e703be138467e41df811a068c39e80e719fa02340d18d1f19aa068c047830b03b2089a0a0c08d0346347c04780e703b21cf40a08cfd19aa33cc27381de8283039c1f98d93011a068c0ec808f007e19ac26284d502810fce0d1808f03b2023439e80e70f520b8c38d8771007e19ac26784c509ce48646c441d9849201d424441a3834607640ee81cb08ba19f20ecc3e507be068c48e840924a5068e0d180e703b21adc35286b3267a197c69f845d0b9e114c57541a38a5e076435984f507e5039e07383e307be0d2c0739203015a0f941ef891d19b104ee4c988b481cf0924046920f011e1cf432583e307be039c09d865b070504ee3618d8700f202a40ba40e78f52087438281a304fe00fc09d8175003e039a382d20f011e0924046866b0e0a10ac26d8bf28e0b1c1400f817514691c1696887a8828348646c040e781d6039c0a0921d0dc51b8601a8c908b73138c26d8e94899b133418a82fd1d3e1324751410b821616e2334cdff061637b230ec62b051117de0ac84b08a3300bc9174467821a17dc8d6443388664b544f3443382464c22216c6cd06f2373a202d1730f8d)) (q (ReplayFast.packedGroup 6 0x2e844e08b49059e442c3b287b506ce0b3c1328ab9043a469c5c0438d81522a2c29b895883ef07dc0f789c0870b0e344c88349130105ce315827e815303c40618149070a07e40548173221e0e4c22f888e871b0d7c1a98aec870b03c41c28233046a14bc06180c107ce05241c6801f00da1c0c056818907aa450414a81790cc2440c2d0438d81e20e1429780c301820f9c30e8279071a02b40c483d5211e45021c6c0c30ff2072c05691e30ae206221c2c0f10186027415b425581520622078c96d0a6e2b42060c38d1356030429d8ad481830e148ec8075070a1b348f6838d070a476452a81fd04aa023420080f10bc203140608789025509561c68aa9135627ec0918079070a476452a81fd080202b42f08e1f1b36095470e438d870a030c1c691d900ea131a1c9c2a9007600fc078438d974626aa1c3c01f0c550e165b483818a6e26aa1b5c30916e90d7663d828082df222c0b78007061201220b7c30b02dd04466f28fe31d263c147ee85ab0709021604281108623021495c404b810a012a058c08501610bee0428612835b02140d6419b810a066a179c08506b90b1e0428a8e822b021408a42b3810a2d8a005c08500150aa604287b0851f0214393428d810a1e72128c0850f2109360428d08843f02143a941e1810a1d220a1c0850285077604286a283b302140f041d583aa14c42928b9483ab272c28b89c083a7036425485508397021415986b4835312d48588a25173d069e46888cf09262a620c0c00f003605820b4d2af054905861b58ade82832034619817c8207040c0b0409b813606ca096c4e109c6001a095c24900ea266206fc0df0256117c75e412b825a3ae409580df08d6388c0968eb91d1e115475d84251d82489c0b480bc8263007c07a412d88ca037e06f812d1d1e037c2348e2302623b040c0848101ea121c23784511d760a1c2ea8249028106062348e231d1e116c2288335244e3af475d8169849211bc0a0c8011ce904c606f845b085e3af2096c45b1d790416237880081bf3afc747812d02623af4243814108ae110471181af01be041456d824b1261050609681311d7a121c2378eb91d1e3aec23682a11d0e2b143bf872d0e3a1cdc1548e8102821232098c12d08c6113424c81311c45050612483811ce904c675d8eb908de3afc74780871d5239d404085ad04be1b641c08d390e2615840ea412d9d723afc74780d3013a3a1c0968463089a388c0d78ebb006248bc36f87250e9e1cdc65d853f07e6253416480870af214dc890412d9d723af4096801f0e0904b675e812b884e36d207cc30f05f60c4473840099c8a3a4c7ef83210b5600243b990b31f9e11447eb81590fdd00260c383210df21ba438e8009025a0184401409b852a0eac0e88404812f172449c812b12a1023e8e481a7128d0216047845b0109023e098809703ba072c359808f01f201ac07b814124d634441c6809a8283021435b81dd1075023e04783df07ca06fa098c08f00ea12241f283df02620b1c3d483e30a6e164c10f413180ea02140ee81cb0bbd025e0428369011e07740e583e507be177c2f4408f811e191c04b40e784fa0cd2047c0e7187231b40478cd9026233f49338cd50612050432d898a8283021467c842f08b633aa098cc6d01ce30e419085ab011e33641f183df09ca04c467c81d910061c6c38c82750dee1ebc6778ca319aa03fc90587cd0c8e2f6c13e8386826331b40738c39064216ac01987a904a21b7438c82750f5e33bc6538ca319a9039e09880e719f904c6907808481cf31b4073813119f230241468cd5010a0c2c3008649085e095c67584dd08b233ca098c08f19b20a3466a80e71812021404b86470cb633f4185860104ae13149064097811e47e466c408f811e025c1a391b2812f0f8c1ef834b18da0d1c04287a9043a0f8c1ef827f06d2483c27c86ad187233cc103831502b64802047c3e3249102160428429011d02160988169010a0504667809718460f941f0922b1ace34d40ec8c97247a1a1c6ba86d88283050404b83e507c248ac0d48d2718220a3c04783e507be076463c85ad1a721b643438d2b08be06042b58d2e835306a414787a9043a0f840e583e5247e00541148087236e09fa0a0c2a5012f02340e9408582d204c465e83e507c248ac673808f010a039c6048031010205040c180970dce1c6c04781d90aad05060438cdd010a1ea466c828d15d23352042c087049a0504042424d87ca0f849158ce7011e0214636824d0b5a1b620b4c169051604c43ac808482d30a2c09880e7054905061798c38826304c41c98141011e0f941ef8085011a0a3c14f88e3010e0e742a48ca3081614ac69c85091932115422f89230b5205a42488c8688170214047840b185a1c1c2a1845f187a037c325454987ca0f7c0c083e3156e238c042808d011e0f8435281cb168215244838183102e16b469c86210db211546b5439da4ce0214046828f0032023c1f183e507be24744718ab7010e152469c84c50daa1df4304858c82830e4c61c839d011e0f841ef8ca324ce33bc0a08cfd020216a42cf92110dc1167e1908c6c873b023c66a8c6d06120e746354557870231b21c9c1310aae0a7c65e80e71812023c63685ad03b200c4839871b0dce0e4c0c18ca88aaf021c1f183df01ce0a3c1f28ab7123a0764146808f0f52087413f85491a72) (ReplayFast.packedGroup 6 0xeec47640e1917203841d141ab857e1b7c65b41398cea092c495855d1261012e01d91b7009604e20c9c8251f663bf47df81e31d190616142825d034d05de0c38e92829307842ea413388ea1062085c2a70292442201cc039038503de7498fcf044e3c12076cfe31e0a39147eb85ab0db1036607a80f7018a05c2053c6650a5d020e12885a080cb16d43fe80a680ab226c1fb403980aa00e408580d880ab00e40768bdd00ca03b401c808317c20c540ad805517ee16d406c84e304be0dac0998bdf23122fba041c055007203b45fb85b50106019406c84e30cb605dc2eb40558852036201cc03901b2098465880548073015401c812481db10ac06cc0d908d20152032c05501da01940768083241e036606c83b881db0154076882b030a064a076c18507b60154076819388562f3a0c2c42900aa00fc21580d9071e04941c84177849234e2092c01f22c5042e2158bd481b3118c02a4065989211741ed405584a6117c032857b0afa064c0858a3f04a616045c4820d00aa125c4938bb701b210240bb847b053e289467a8ccb1ac60b2c36b4065832615f42bd8055021628fc032812513a5019602a819304a6112c06c810b098a06a462e4055841a064c2be857b04a616045c48497124e06d40e086990d1e2edc0328d3901b230bc2be857b0216064c51f82ad030a061c34a868f079e01543d987c10d0a2eea02ac57d0af6064c02a86990d1e17c45db419384a6117c0d585810af6042c1298497146205dc4dc80d301b20ab410680310106186434a81bb0d1e113404e807f171e024c0c986df05421d3c88d83268357094c24c8019041a10242208087010607ec26283dd035616841248075049d07ee31692170c0e15320d5c0d9041a0ab469c8259185d05de06c82ad030a062c62e410b81b2094c156820d006215ec0c1810b092e113422f81af053e0a4c0bb81ab03f642441ce892319d10a4e06c825308be06bc1da810b092e015434c857d0af62edc4938ac3097e2dca085c10b0afa15ec2c08b890a3e0364129820d0812112c14984a90a050a4e2bd858101b2042c129844b041a2e0414984db18b90a4e2bd8581170226e40938b10821715f42bd8581171205dc28f80830ae6153c254921681b3020c3ea810b0526036404182ab149a1532155c45f04a50366149810b04a60834204808300aa1a642bf857b09fa13dc88a854d0a9e2c84353869d038a073c06c851f147a2ecc5a88497078224845d78ac3010e2742149d357010615f42bd857f175216045c4888d13a614ec5dc86271105042e2bd82930b02042c5c085810af6143a149c47304a5042e129847305260aac2c0857d0af62e2443c83d707c2094c04184f7055616042bd8879171615f45c490a116760834634897309320cb45b0809903fa0ffc2e9810b1d390cb62c0857b13720d4c19682c9199a2b32196c0550d3206d421489b685574d2c9a642938896094e12983db041a10a4215838f00d20e42130c429071d094e041832f0526182410682ad0afe15ec1e7838f04c213bc22a86290556191c32d911b065a1dec271825284c30ab4106857d0af60d6c274818704c215b21e7c42904190cbe156820d09ae4c943c387790f2e15f42bd911b0556115499b835a864f15f42bd8d63189a33ec6af425999260964641420d841a114410682ad064e116c15543278106483c193845b07b50c9e22d83cf064e0da419743278106131427c825906b508361f182ad07be354c6718083077234ec88d83270efe2f94374820d0b6a28a40a1c5d10286181c33b854a87c711341dc43e18d3a074a1efc2ad0772113499c439da2361ddc65b42ad81060ab45fe839d241e30521cec3e1183e136c21483df18490ab61568c15073a0ab460a83e1183e137c1ef42ad88b60ab21f0c45f05590e762148c24855f0304153861684c31e643b78260854316042bd851f09522e0212cc0810b0215f498e8258841b083400c8cc518fe034c28c42598afa15ec99b425382b61e3c29e408381060964150825308b60ab422882ab055e0cbe1c883278102446c3bb8204855f15f42bd836908ca131488d835b0ef61b4c3cc84a10ada0a4c0c384f507b5094e1508327010e0e741dc832d07c20e3c157824904a6073419743e1873a0c9c1dc8087065a0a8413682af9a720aba1d5c28101790e761f08087054209641ce8d15089a34ec88d83ab0efd0e761f08087064e0a8412c85a900621134206876d0e9e446c68b80310b521134206876d0ee61d3c38e911b073a320a1f0c083064e0f8460a83dfa31e09241ef43e181060c9c60a8087181e3094150826d07bf34e4600432784b213841dc845f0106096415084e1182a13146a684eb09a231241938d4687571c7463f839d8b560e4e12f90be864f043c1dc844d1a76020488d877f0dd208146c38be4854309641e78c6f08be116c2b28cf519c6336c2738b6e81070964150846308ae11ac234832705560ee41ad808309ce1d3c3b6826184120aba12cc25908b6356464d82611ada117c2318d951852446c3a7876d09b62a92130c44d04b1047e130907280ff01fc040811e871b14dc2c342cf899a2a1a054cabf119a0a9c05441f7920223e448f891b0ad21bea005c00b0f11030607880a9818602a403a9209071a03040fb8ac7059e14dc4e3894114ba123c5134265815a1a020fbc1f707ce)))) (q (q (q (ReplayFast.packedGroup 6 0x9c6f2803d244e0da400f827b00323d74000860b25c61144049402780363a4c07f80fb1f6e017401380dd1fc6182c980827f0b6e168207fc01b1d2600d419a80fb1f6e056c411826b12a103ee06e8fe301ef196c936403580363a4c5018841006a056c03a827d1f6d00d678288411406006c7498fcf006a166407d8fb7104603dc37a812f186e03fc7ee8fab217219142aa85110d360d0a07dc1f5108103de38c8d97049207343fb40dd81ba280c05f80dd00363a4c27280f681bb037407d80e71fc2192403a801b1d263c14190898b0b561394124837b10061c6413a87af1fba482c67040fb81ba00f478285ab00363a4c190803309ca18647db85590c9a056c19a8359096209ec1d380fa81bb3c142d5801b1d260c8430c8de502b207647db826b189e19344a887190222009c3a680dd2171076600d8e931e0a379421a8fe102b216ac19084e503b218c440191fd04ea03fc2da8fdd23123eaa0ecc4351fc209e40ec86472245076600d8e9302b23c142d58321006613942fb8fdd0fb63eac07f85cd2415041e01286d10dbe28bc03c40ef8cca2122034c4351bc9006e0348fe103b2006c32482128037076423481d901de3eac02180691fc210d46f2805100361472077c1d900d2041c0778f051fc2084c2d3830b24161f1438e9223005e11a47224209886a3f820ecc0691081041e1248075143103be034884101de3f74265821281df03bc6f284c5243503be0348fe11e0a09a49078fe309ba132c7ef8fdd089e3f5c78280691fc2169c52580ef1c8a060c36c406984123f7403484c50992041a034c2091fba3c140ec8fdf045e3edc12280691fc617fc2d5864d012218946f287c50076007c092871d1f9e365c124922480d3095c7e7842b00d2379212bc1d91fbe13f49064245862e0bf47f184031f55085e27d920c83b3085c0ec821714063edc12282091e0a095c17e8fab210242842aa4257842e3f3c1048fdd260e3c12122cf05042e3f3c1048fdd1fc617fc1178fb7062e193424e422f84b6280c10bc2091fba3c149078fe3024a17fc6f280911f6e16d4315918f0ba20df404440918b560c5c32692130121084e9078fe2824b010c0924209a67a280c00f843f140507d67e7825b085637920ecc25b1405041e9068fce81f733847ee40279f560bfc07f811d049237940ab8f05004e3f3c2d6859923f9009e7d58de51e0a009c17f80ff0492481c78281570dee2ffc26f84651fbd00061a3821d04fe3eac19582ff01fe0924782803317f63f8c000836909e63f7408390e3186d000619582ff01fe04747e78d970e261c6c38f80fb0dee0b942ca822f0b32056c000419d863e297a0ccc25d12c1058609584c3143105567cf8f451cce24ec82c415382a6239c248854482a7124c24788fb12120d4c4574133a15e108c2179014822b243429d8b7a8147024c143926d02a2423a049c21724d901ee03d89c3059226aa03dc0c106d9015e02b807b0b6e09140a9918680f701ec049827b213606646ff842b202d01ee02b8109213609ec049820b00f6008401f8115026618642db8de315e605542ff924101450556809842b1bf1028e12b80a280f7015c0eb81c700f607d4090c121230d01ee049815504f6092408a909b00f604ce6cf842b1ca101ee03d80a30e7616ac223821303061c6c5e386e70ee21314102840d1be9028e6e1842b1e3d024e0aa827b0492042408a8057213616dc105920f0086483499e85d10042131427d864700f6028c0ce81611b8638c47938f2501b6009404986df0dca1d3c3d781330b1e49642288f20833b3cac6ff87111cae00a465041618b56085438c87af0c4a482c2fe85ff1fe20ce4843415584f6092408a909b0b6e377c77e8029154e483c906933d0ba23efc27d8fb90c8e16ac7dd821923fe04ca08ac1cd04f6015c84d81d7038e073c2db81610672045485c82f505e20bec0aa860f052a424496f416182c2066602b85b70ba247ec6f190a1003905860e6827b213616dc0b781090332378c9818abd0bd60584021842b15f506663348dc282ef06640ce81d881db05dc7224009816a3c142ba84c503064bac1048fe30a1600242288de500ea092407642099c8a3a4c78280331fbe131414f8f8d180a1b7c374874f0ee608247e7845109e63f5c24f8fdc84a701d46f241e183c2174200ed12903960fda00dc45b003a006c99f8051007a114404e8a7c84a307741cf828c84970c5c33e4217a126085c0a680ae844f461c13f4041808204920d5c3c71ff1061e0168187035504161258eaf08b604141138db284970944755824b086211246d9424b8902092a128c40904a10416746810500ea09241288252820b0414124833484a7094c7574259a3120cf2129c45f1ce63acc1718eaa84a3108c755410588b611a42288eaf1c423ab41259227020a39ca125ceb5085e3aba113c42b1d55083603a819e806300c41248075041a0de46c8420d849200c4844812a806309248c7402b806200ac01b8d9c80a707f4864893701620a74319805283f7494414041e3960226a41a68b308387019c6d74149813a43aa099c4d1177902c600f80b1070e176492a827e8163007c099862b211d02ae05580b082674b9c00f86a90d4205243b585b1015a168430486a1246e2ce4099407f81a601fc04941c18b72137c74841bb807613b40288a7a836b) (ReplayFast.packedGroup 6 0xfc006800f0022004c019803b04fe0a242db85d1010a0a94017877d00ae02dc6e0842d07a902de019803b04fe0a242db85d1001a003c0088013007e02143be8057054a00bc57e83d480af08c40098011001a098c02b88bc810b08c414f923f0cf2098c1d78057839e08aa01bcba105a62da2019c5d3006e00cc01d841a806f00cc01d8289001a09fc2db8247006e460c9814037807600cc144800d04fe16dc123803f00ae120407a848701e642440e580370a65015e01d80330512003413f85b7048e015c1f5407181ea02c40a44057806600ec144802f001a09fc2db8247007e0ac402b818903620f5202bc03300760a24006827f0b6e091c15887f903960044178802f0492010c00980371a6214cc0d987e500f2131414c845f089a0bbc10d8070806f00ec14480130c6e09fc461802f0b6e0f5436680848067003401985d3007600dc4b08d311ec2474414f81c9047e0adc19b40378e963642019d089006624741f58033123a00ec021808702fe00bc14a829f1402463c991403384764224061800d143900be01d8043007e004c007800d026e02dc019802f23c63bc40fc808705f602a429882c08067010c05b803700ae00ca05bc0871aad00de088803680af010c043803b04fe08c46ab8013001e003409b85e8806f00cc009800f001a04dc01d8043007e03d40c4923707a206940438289124a02c411582f30e1618542ee82af0a6e01ea019c03b008600fc019923723c60c4404388208067004c007800d026e00ca017c013001e003409b802f00672dec29880a8805f004c007800d026e00ec021803f00ae00bc1528087006e09fc4618925052a0ac417980330ef900be0218087053e00ba02bc03b0086021c1444037923a0a2413f85b7048d00ce29987e5121e0044178800d0b6e091c2e1803b007e01e40f59187057612cc019845f08aa066c23f8057132e081c4388e3905a6078a019c0331bf6402c0da88ea806714a4103402f801a00ec144827f0b6e0fac123402b84960d42011c023006e00bc72f4023860e3cda001c02d006600ac90780330006116c0154003800600cc01580230821000e019802b08de00b426284f509f602dc014802f1b56369c6d485ff000611446d24003800a000c2a084a70e7210e205bc033016e3724062842f1b99031601980f5005a00cc01580b71b9213d427d8dcb0b1211448c7847f05ee09fc6df837d124502de01284311c6900ae015873b1b8e009471940a59a460bcc88240338066008c8b14033892e00ca047c57708d901c62a3812880670144011802d0066458c062839500e2368c338831114a2144c063808f08aa29442288500811f460404340718046458c04e8033005a008c8b1801f0cca13dc8488abd0dc500ce01680230066031403c81f9055100ce0168023251d00b601981ed011e00b4052845b016d00b60f6808f08b6418c0f6808f244e007c00c8023082200cc03880e7005a03b471740e7a44e007c00c841101da39ba019c07103da023c8318023006600bc073801f0822489c00c8e1f08b603b622880a281cf07b4047845b006600bc71480b7885e1112038c0b703da023c831802308a2116c22280e70822119400d85050e1e194c03886710a26429a073c05120c502de83181ed011e008c05b805100e2116c222801b08a2059205bc1ed011e418c0738c5b2495029673e802d1c6d023e4fc8e33005a39da042c1dd220a0b1c33140678ce60b6c1df839680a7253c2f28956807307f407d8067011e0444076805323b201d41bc88c5076a0f3401c80310aca000201cc9f114ee236c53881e507b2059c06e8147098e1d5c05b803880cf03fc029808501da023c1bb81110a762d14523814703ca048c1e480ad03120f345ab867301ba1d5437e81bc80a7014c94f80ec80a71b34462837923b201d405280ed011e29a457880310b96019c6f480530482058c5564085810a023c596408581da021404792d6810b02940768111011e23141e686cd03fa0de404291d900ea04bc50b89f514420b6c01880671bb904be8ec8123025e2a72042c085018606b2097d1d900ea00c42e58067032e37a42e989d5080e1d1a052c08f1782023c59480ed0222023c097818f0149065e01881c2831f23141e6837923b201d4088808f06ca2d5454c8b430062019c16d8daf1bba174c4ea412f87922912088c3d304a9029604781fd02220f341ff818906ca1a7405280df032e27541d74111811e03fc1bb889281ff02b408840ed81da02b404780ff06ee04462b2866e81ff02b40c483cd1215023e076881b0a6e03b404780ff1956120c941818e81ff02b40c483cd0a6e14d44d2408f815a03b40c483d3011d03ee24080ad01b103b62b291d900ea18ba06ec167235d035e243800081270d7403b4069856a03ca026c469007a01440c48070806b0144026807102ca12b485180d6803705c4243400981be3fac18a82ff1e210006000801b04a500060008fe100d200241b480348037000410440099e0a006c06e8fe3006a002474984f31fba040427c8fdf098a09240008fe10b4e009c7db809306123eac30591a506f6129435d894302462532049c0011fc2169c00d8e93006603747f1803509e63f7408084f91fbe13148fe86dd25961c4c076878508a63f5c2a085250945009e0ad883c800303747f1803500363a4c07d8fb701fe)) (q (ReplayFast.packedGroup 6 0x7dc1bc8894819b0f9c4d640c987ce0e02063c8bb079223ba044c08900c21302047c16706be07a41e1814705b60cc41f786890d163bbc06e4089806202a2039c0d501c101ae06684cf019204da01cc06b007201cc043921708a2022400e8565074900e6044806b010e01cc00e808f0aca00e400c80c702a21144387828300ae08d40df40c780d6021c279808f075102260438039267d01ae0b080398aca1c8404e8073010e062423284510d0603d4036841104ee01ac3388131007204ac06c817103922bfc06386a10112197a095c0f504ee47dc6d18671026200e4000812b267a0ea469f8b46825709240698155111e0f5488a894d0bde092406980e7111e048c29b931681cf39e47138ed312763a22044c6af068a083c84282ed25c501ce0a980e7010e01cc0b1812b0aca286404b808910520b843f440e78aca01d40a9812b02c6277c938819f031e11a423281630256054c04b83eb01120a7c14a920f01ce03820c7c00102f7025c245416f84de25e20b1c153080e058604b8088825712040a9808708a2121c0d3848d231e04aa0a9c0750c5503062858861018103de0f381f111d1039e0d78a0081c3380c21a90368133021c04c918f0d89026604b80870132038424b891d01d2469a070c0530931026603a918f127d025e006808f810e0034041837d00ea00e4228845b011e463c0b0408f801a00e400c808306fa116c3668d6108ca11a42288075034e023c2078099012e4cf411284ed0fd1026603a80190fd202641a78e1102b2227a04cc6cd1ac214340738d3f038e19ac24d40979b6e038495f408f8d9a358403c80970ac63b42041c00d010e11442b28039010601d42ec816112c1020e936800d010e00e4041930308e1020e006808708a2159401c847f267e0e0a006c00d0132023c655808281d3090c84491870976428204cc59d013216d408d4099801a01d42ec89dc811f0034047849900ea4c54263408f811e00342ea820c811f003422d84690d02020e00c85d502361902006c00d1ec2006404c400d81ee020c047800d24da0a049818cab009608f2041c0f724da0a04633845108b60da401e803526050036936857901ee4cfc2bc80f7011e0034371804f236e308403480e8801b03dc04783fb0d3a1a7c1fc81c7038a15e46ab844d22c6154c006803b07ea05a404191870b8213c428990a32312182443381a9060503de20d93010133046c00e80f6811f117c2358099003201d40478237003a046c8d29131214e077c14f805507e9046e366811a811f117c2358455011e02640ba801901ee054c006816300d2006c07983cd0d86001c20f87dd21420bc20b1c80d1035054e22f846b22c602660988da30ce207f41268200811f117c235808f09fa021c009815302c619bc04c81311b4619c40fe824d18ce1a7c1478d1082c7117c047808708d615d427e81530026467a0a9c0f5003203dc492819e81ef1b34291408f80f2069489586cd0a5d020e43084c5242e1d72038c5b903823f4200ec0f7170e173c328865709a6007403880190efa1fec041860902c609ec19f8a2902a6023c86281c71a7e04e2047c27b06d20a8c14f85cf07aa076c33d85ed08f2023a0a9c29f1aae0da4124804b07d604440be82cf0a56054c32e411181e604420b1c0f7003a0a7c26980ed80aa09fa038cb870cae007415185cf003e4c6c038876b092e03b200ecb870cae173c0718083003a007c058931a803b03dc5c384d3003a04e62aa8226803b038c3be86090c0e195c2e780830ffa42ac59c84150bd600740e7827f075e0c940b4412f85d60a6a094c1290922124c4ec41299162123c457404b82ea012a029c0531ec22582029d271013a0fac0948a7f0a6e014a094c09d07d6014c24081ef025e14dc09483b501de295a097c09d07d60e8402941298af21204029853703de295c2f188a91595014e240894f058225542f189030f721e0c24b8052823f0a140cc40ef8bc617e2024c6190c9a03ba015c3510056495a003c16f000e0c5c024411b8c6e199a04bc433012d0446483800081af0d9c06b40dd877a037206cc48101b103fe014811e81f71b2425740ed85661682073c4610ac5035e0f7811a812b025419d825080930c0418c8e70800f001c02482ff02dd03462dd812a818b04e424983f2816711040bd83dd08ee103c059846c8187161401f872a816f124c0ce4085862a0c3c06f40578932035a01fc5d3002500ce44d8d4e802700cc8c78033001e00ec0218013001a09fc49285b70b4200fc0a8805708be140425585fa80af00ec0078043140500fe019803b124a09fc124800f008601e4501845f089a00fc92a82f2807f348c46e86552272164406884b3062e3c042158dbe806700ec0078043127d00be336824b13623c32008c8c914ea0b4c53c400f8ba600cc008802f08fa3e0c021800f002600fc3cf83cd0af208a40e3897a807f0034385859b083d00be008800f0066090c8c3879f11290046017803b007e004407a800f00862a0c48e8057129621141f58317052a25c40ca4057801e011c3858295039a1f4a017c03b002200cc021800d21561832008c00f002200cc0069199022e3e0c121814902290046007918f007636440078043005e004404e829f123a0a5450093228023003c008849921222472008c03b0066003c01f92371de619943ea8190801f) (ReplayFast.packedGroup 6 0x53c17a4053a31e0106020809d01a2014a039c03904210126024805080a700e4029404180720102028c03901b20194144803901b201942978073089a027405691e300c648dc00e85c3014a05247b0845b0902117c2a98051035201e43d683ad0182218493982df0bc61e948704073807202c494c40518072036498081f90a36087c028833d05f5019622d809880c71f8c045404981b202aa020c0d90511001602080230052001410b804900c601942348e5a80cb19fc2348e6680c7012410b80050072483c046831d00c619fc906901d267a1314326838a80c7483c026903509ba4cf40314049842e00e4907903920b611a473584510316414c040831d088e3d22002c217241e4834234933d098a1144024903920b639ac82b9053031615042b787950f360afc37480050d550126228933d08d2483401c920f00ca0dfc03984c50092402480e901f2036394c80c85a30bfe062c2a086230f7e15ba032c043241a4cf401c845101c60004051806524d901ce026807280cf016c17b841d08861842031ce031e5e402481c90330bfe0242020c0230082019c01c920f0416010c3328411039a4cf4031813880cf483c021929d0072019c27a81172142119c0634067a53a483c05340418052008c9078041007219941408960808300e40208067053e04c4000804324e2483c3a2817a80cf0ed408e808d25da0684609802b13ce29a48668a6c80c7173c847814d0879010601c8063008209fa031c131009601f202bc19d16f500a61248075007209aa011c029231e008a028c03f0a3900a60338023068e04e401480bd21220a5c2f5802300a2382c000834700c63cdc07580ff0e261e142da80e5003214340a1904501b6184402b810d021e3fec82084cb22f1015e1a38063005202f4848829701b6184407e80231e6e16d407280190bd6050c822831700a2092476280570172207a06dc02300520144000800f15f102f61a3930300c7008c014827f00a31a5c9134029800203940338029123a3cdc0118051062e0382028c02900020394483402980ce3cdc0728001017a235c033834700460394000802905220144031804b0fcd018e00080e500ce3cdc05e83b680533cdc000806704be02f401180eb042a1c643a6802907ce0d1c705827f00c644a4194836e80533cdc03380bd068e355c1f3800104be008c2e180e511ea22dc46388f120ce03ac3d18775086e00a40ae85350e2902f618b8315061e0bf48228ec5204a26d47fd406780724042028c34700cd008e821800100a20a9c0778e5f01e200e480883eb04da0a7c8128f370b4a008c1f486bf0e2e1cd416a80db1c1602f4153826d07d21afc38b873505aa0a7c18783e904da171c4c58715031a14dc58340f18072014482180ef1cbe0fac153800120223cdc16b83e9053e4092077c70900a1019e0c683fb07f2019c1a04051807240440778249208603940008f3705120a040289129230e0ca485580f707ce03c415181031cbe46dc2c58ec50e320c541b840f7807203bc14080f71e6d040e01c8647234a08b207bc039202203940008907062e0c548228ec50faa2af2078c039050244a48c390ab04720a2402880e5003205a4854812f0b4103be8218001017a266a075c5ab01c1039698d801f04ca03940758f370492410c0c48e5f01a60a7c49d8f9881cb099407292fb22f6093407789ef051103be31580e5815a007c6d18671049a4c0c06b40e1803a411206ec01f02e5036624b91d30b82007c06bc0390dc5033601f921881930be46b982f0818f19941bf802b131502ee429900c817304b482284e51d8902d6000802f01e5023e000819d2499022600e809880fb00e413f405982ee016409b40678d3e4a6a030c48f040d017e29481d480af382c0ab8ec4806f00748c7402d8202061a012c9c1005a02245b480c714562e940478183169e246c01b92730926047458c83f10ebe1d44440888501ae2a2c01281b9017202ec03380f1170216fc59f402587e21d7c3a887670dde19cc0f9914701ca009402f805705ba041c081807d0731015e8f082e702d6040a016cb1901122da448d8037018e2d3c5d283f10ebe1d44515808f016a00b4030830d05ce0a2c02b40618ce612da016c35f07e21d7c3a887630e821c8c37e867303e612dc0828881110a187c01682db00c22cfc0a2837b0d222a2a016d1e1064606dc0b5816d0d22057c016907300be487a030c2d905b60c2c59f863b06f60d14545821d00c209ca047d273123602245b480c7169e28dc58c808f167e270403c835f024604141bd8a8b0926035a047c08f1381015e48d81f324e6015c249909101de03c2063d27301122da448d8037018e03c458c80b909261b2437689c0818f246c04480372306015a044c811019212f440883e7135603dc06380c903aa01e40448123184d022693983e7135603341be852101122a22066c3e71356041406685210a2a2b0458a40cd820a0f9c4d580cd01e204f406e40cd820a0f9c4d580d90e66033406ec521167a0d3458a40d981720b2c24a86ef02ba0392066c42d0596178c3e4821d17f2353a064c81100f2031c1f389ab01ee49cc0648a371632048c066810515820d345458b3f1f0604f410e80f10346018c24986ea819b048c1be80891515031e1f389ab102203dc48d88bb123e01e441388ef018e037c0668917079a))) (q (q (ReplayFast.packedGroup 6 0x16a43268bb100b210343b986db0e3a01cc2fe8091001901ce2ec88870492000410c8e7902b6489c1ba91a707ce01ca02cc5a90bb5010602080928033006402c40d58082160a047c041011d015e020805681a7006408d402580820092068c0410251031e0209162802301040084069808201a2062c0190a45030e0208114818300640dd40bf803205e205ec041059902ee02083ec817301040f540b780820ba205ac04102e902ce02080f28163006408940af8082257a056c041079502ae02081a6814f010448740a58082234a051c04110e1028600c8d06813b01045bd409580822a0a048c0190ef9023600c8150811700649664087803218da042c0410a550206020890680ff01041b040798082493203bc041124501ce0208ac880df0104854406d8082121a035c0410931019e02088aa80c701044584061808223c202fc0190b41014602088e0809701044974049808224b2023c041119d011602088fa80870104450403d808222ba01ac041116500be02088f6805b0104484402b808224c200cc0410031009e020933e803701048db40078036001c02680272316037c01c86090036013401590070c9e056c133831507fa1c643a68373065200b402683ab1f8100b689485c109e20faa015c4290035009e01c80df000e013400d802b020238b4016918b0b4e099c013402d800e013405d402b8852409a003c0070056116c700402b9bc2001c2318dc50b5a10246d080871be60e4c38d87710055001e0038e010846380a003c02d1c0611a40988006805b0354701402b9b42380499185b50baa007470484e1154900a6030899680430e144d58b33069a2c0a00fc041000d006e00d80392019006e010902b003e037c271815b0036117c2268463207640c472e87ef003e0214799402188b6006a00fc01f068e09c400d84631e66006c22d902b0b5a381c72e90bf0e361b9c2269031010208147e5401f868e01d402081fa803740dc00d804d12a5006e0209037000e26ca00bc1d500be0e32006c02d00ed00268c385c102420fdc12c8512800f4cfc00484870032120423280b3081e001c2288039003e00342d084170826093c2b381a6801b121c00c84810072166c313800d015e424c35086cb0cc201bc09c81a6801b005c0a6841e8013001c22884810072119490683690012121c006801b0d52179c8c4854d211e007e01c80450836012200dc481090e006484981d70e1e16848c492290c1e144a006c60b0e1e33fa003c46908a200e40038465241a002425f8bf90902121c079847f0bd22092003c46508d2114400c84810072121c00d86a10d52179c00384f50019001e00c848709021144234801b25c600243058006803701ac849400789021144243847f003200e403590930d421aa42f3840f000e0464079800d035e12fc412829f07a24cfc48e80a104fe01cc919400d881e00642408135267e1fec03381e10309001e00d8009000e102401c8021000a1144010848502ca423c40d400988ca116c006846900720024003801f035e00ac07984210052279c017818d083500be45b8a110072282416980b48057003499f401f801a001c00f844901e60a7c01c800701da00a401c819d12a1007e01c80070d8e024c14488c714d602dc4a8400d88d200e4010809d054a452400f805501ad002601c800d08d211940158007001200bc228845b09e613140d780f30222026c428402b806e0a7c01c800d08a200bc004801908d200e4207814b267e116c228802f09e613142328469000e00e4015834b0e1a1bca017c009000e0da4015845108b600642328469007218b441486f10fd6011c34688c714da2994533855f069d00ae01c801d0511006e00380f2801311a4010800906d203d2004c09d08d20a942288021229200b400f801a800f00e4015802f00a200242288007004205f4021801b804200e48a4803d003601d46338034808700841b49148800f00e4017802b000e0da422d817d05121a340d34007805e00e40288009000e00642348451053e00ac22d840f02fa052c00c8039090e11fc387933f2252054408f402fa41e00ac01c8ff30812116c002802f0082012a017c0390cca3fcc8a482890712069a015c06308a2483422d920f024a00e40158ff30086452400c802f0146121a031c039006e001a029c00900a303e4082831b060a3c3a024c1a7018a05ba020c021008200b405680f502e217ac0a44041804202b434080f500da368c0988039013a035c0208c67211a01cc8944041805a0084056801b01e900b6056802101ea00840208029000a008c069803d003e119401c809d0822114407384c5005a0124734901f1f420c54110404980420104011800508ca00e42288029003e034c04e80e7007a1044262802d088a01242cb402d9c6a3d1479f8f23005a3d0c62d880d1025012601080410052007c00280d30046027407384510072119422287130e361d3c373807f1cce398c7298e3b197615047328c5b040639aa020c041017e010401c801f00ea1b8c63380490b820274293805480934c0c97880490186027402a4049804210240968d3910d901060568040808b00e4492404181ea008606c803900a600848ec841a8043014c01c80d92602010400e80b100a2027422d8925015a03740c491e300920f5422686790766018c3d080c3012a0114111869f0042) (ReplayFast.packedGroup 5 0x73403a8065000205fc0554007800a001c005801100ca0002008c0390d8e02aa003c039051200e400880390502013c00d80b5000a1994003801926520084059400780720a04027801b016a00143329329000e0086029829f07ed001e01c8005010e025c22f80410502013c00d8249220a001c038865d09aa0ccc010820702b604ec0e99200800f025c01c82810cca020411a805f011a1824003401980720104140804f0036199400093030b8244a48c180cf08fe2b940a080a108aa034c003c75d014d00160418039003249b4140802b000a045c2978b77046a08cc1fb829f09e2106c85184ab00ba010400d809f0a0e088c04d8006805749b400c80390502106c01c804f0082006c420845f1842156200cc0050072176403a8019012e0d547de84351bbd006604180c2800b49b401c8821000a00461408f1904722af46f18258800b00e403a8011033e102400f80050002020c02b40118072116c49f80e9234e004200ac015003200ac29b8034805700ac04b80a301aa0d7c1a6802e805700ac8c740198c8e020c03f4015802a012c29d803c802b012400a80470016172c04b80190bea120400f8b368033012401687bb0ed203ec01e401580720064019802b0cca0a043058014805700e4019863b029e173c8fd91892141006600c8039008a44a4140802b00921af42e180510bc6025c01680770be61eec3b4803d06a602ea00cc03901960fac189829f008a34c401680310cca0a2400c804d00c20d24099403187d60a5414f803901960c4c00e853300c1006622d80890032116c01c80990502170402a860b00bd006601c829f1a6200b4015845b089a117c882809905020054304860b00c215341e285470c4e02da00ac5c100bd004600880150016029400c82c500c614e40244019808614e402840158016029416882c309b225d2008c9610017002c11d8031015e14dc056400b8072002c01b8093002213fc00a90890122469c15c86cd00d601b414a8141012900560088093006e13cc85080ca8023002c069809d012a00441b189da8023027403a800b002204140ac8df5085237f2008c037012602f404a80730c4e042c03a800b001e01643638011077e21541ea808b06ae005400c4093806e024c04e80950152049c05f8105001e45dc91a813f02121bc4115908910f902fe04980a9012a02741b1835f0a5a29fa049c00b0d9a43140e492990c062a32048c0870ccd01ce005910480b30ec414a8585134e02fc08683b2806f1994005c037039a469c84782bd03a20724005400d80b20074006405984b6009c011880d025a31ac013802300e6203402c8f4880e7009c584405989c2)) (q (ReplayFast.packedGroup 4 0x1204035845f08b6025c02f808700122374001800d001e004428084ab0271004605c802524e617d43dc87a70876005c69981ff0ab6418429b89be801f237401c8d230c72142c4e189ab004a019c4e381ab0c36250483089a2801b00e40098af88007173c02f85fd08b6118c226845f00d6007412486470072031c0018591007620941998635242a462440e40098002025c003845b08be01ac002800b003a002434d80c7234e003c430850b0109002600380050016007401c8001018a173c02f845b00d6423c0088009046206048c180cb0192190c25c84ab0c22033457c4009812e0062000c0050072001c005800d04fe4c0c04b8009001a00040028007001600e400e908f002a023c0ce847f08aa11445a5886100f5005601f918700b6006a004c0050072001c005801d211e01b40438015230e016c004829f00d200fc00dc0b1021e35ca00ac00d00230014003807d0015003600080070d36025c0088015001a01b424891a700ed003600380050016007401c80970d360004847800d007e216400cc0770a6e01e2008c007012e001400580270d36000400e824900720044011902109c20e6a008c06d01a2469c29b80768003001c002800b003a092401c8001012e007c008869b00de04e47c180c10052064a008c001003e280a005c0390016) (ReplayFast.packedGroup 0 0xa00e400385c30016173c00e8d230002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26221 : (runProg 6 (evenMask 217) (s26221,get4 s26221 0) p26221).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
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
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h36 h44 h76 h82 h86 h88 h90 h99 h100 h102 h112 h118
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u35 := (R u99 Z1765 99)
  have u38 := (R u102 Z1924 102)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u117 := (R u118 (R u102 (R u86 Z2789 86) 102) 118)
  have u120 := (R u118 (R u102 (R u86 Z2795 86) 102) 118)
  have u114 := (R u118 (R u102 (R u86 Z2798 86) 102) 118)
  have u126 := (R u118 (R u102 (R u86 Z2799 86) 102) 118)
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s26221 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4042,Z7617,(R u1 Z3 1)⟩,⟨Z811,Z5100,Z811,Z811⟩,⟨(R Z1657 u88 88),(R Z6035 u82 82),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2921 49),Z6829,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4657 u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z5265 u120 120),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2030,(R Z6196 u82 82),Z2030,Z2030⟩,⟨(R Z3199 u54 54),Z7057,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u1 Z415 1),Z4842,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1292,(R Z5534 u90 90),Z1292,Z1292⟩,⟨(R Z2183 u108 108),(R Z6400 u88 88),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3452,(R (R Z7205 u82 82) u88 88),Z3452,Z3452⟩⟩,⟨⟨Z669,(R (R Z4972 u76 76) u90 90),Z669,Z669⟩,⟨(R Z1442 u90 90),(R Z5819 u112 112),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6658,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3684,Z7374,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R Z4134 u90 90),Z7672,(R (R u65 Z34 65) u97 97)⟩,⟨Z923,(R Z5137 u126 126),Z923,Z923⟩,⟨(R u99 (R Z1817 u97 97) 99),Z6088,(R u99 (R Z1817 u97 97) 99),(R u99 (R Z1817 u97 97) 99)⟩,⟨Z2984,Z6889,Z2984,Z2984⟩⟩,⟨⟨(R u102 Z282 102),(R Z4736 u76 76),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u118 (R u86 Z1112 86) 118),(R (R Z5311 u120 120) u126 126),(R u118 (R u86 Z1112 86) 118),(R u118 (R u86 Z1112 86) 118)⟩,⟨Z2104,(R Z6238 u88 88),Z2104,Z2104⟩,⟨(R u127 Z3250 127),Z7100,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z463,(R Z4890 u112 112),Z463,Z463⟩,⟨Z1308,(R (R Z5574 u90 90) u120 120),Z1308,Z1308⟩,⟨(R u44 Z2249 44),Z6494,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3500,(R Z7230 u82 82),Z3500,Z3500⟩⟩,⟨⟨Z714,(R (R Z4998 u76 76) u112 112),Z714,Z714⟩,⟨Z1482,(R (R Z5847 u112 112) u120 120),Z1482,Z1482⟩,⟨(R (R (R u113 (R Z2540 u97 97) 113) u114 114) u117 117),Z6720,(R (R (R u113 (R Z2540 u97 97) 113) u114 114) u117 117),(R (R (R u113 (R Z2540 u97 97) 113) u114 114) u117 117)⟩,⟨Z3759,Z7471,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4242 u120 120),Z7748,(R u65 Z68 65)⟩,⟨Z965,(R Z5184 u120 120),Z965,Z965⟩,⟨(R u102 Z1899 102),Z6126,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z3061 127),(R Z6948 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4766,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1187,Z5457,Z1187,Z1187⟩,⟨(R Z2134 u97 97),Z6306,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R u63 Z3268 63),Z7125,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4914 u76 76),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1390,(R Z5643 u112 112),Z1390,Z1390⟩,⟨Z2300,Z6543,Z2300,Z2300⟩,⟨Z3566,(R Z7269 u82 82),Z3566,Z3566⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z5038 u76 76) u112 112),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1510,(R (R (R Z5870 u112 112) u120 120) u126 126),Z1510,Z1510⟩,⟨(R u113 (R u99 Z2636 99) 113),(R Z6751 u82 82),(R u113 (R u99 Z2636 99) 113),(R u113 (R u99 Z2636 99) 113)⟩,⟨Z3847,(R Z7512 u88 88),Z3847,Z3847⟩⟩⟩,⟨⟨⟨Z158,Z4470,Z158,Z158⟩,⟨Z982,(R Z5223 u90 90),Z982,Z982⟩,⟨(R u102 Z1965 102),Z6158,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z3119,Z6997,Z3119,Z3119⟩⟩,⟨⟨Z372,(R Z4809 u112 112),Z372,Z372⟩,⟨Z1247,(R (R Z5505 u112 112) u126 126),Z1247,Z1247⟩,⟨(R u44 Z2150 44),(R Z6362 u88 88),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3373,(R (R Z7174 u82 82) u88 88),Z3373,Z3373⟩⟩,⟨⟨Z618,(R Z4935 u76 76),Z618,Z618⟩,⟨Z1407,(R Z5728 u112 112),Z1407,Z1407⟩,⟨Z2355,Z6608,Z2355,Z2355⟩,⟨Z3615,(R Z7317 u88 88),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z757 79),(R (R (R Z5055 u76 76) u120 120) u126 126),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5983,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 Z2814 63),(R Z6795 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3885,(R Z7549 u88 88),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4062 u76 76),Z7636,(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5104 u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1712,(R Z6046 u88 88),Z1712,Z1712⟩,⟨(R u113 Z2946 113),Z6838,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4686,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1022 u82 82) u88 88),Z5292,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2038,(R Z6207 u82 82),Z2038,Z2038⟩,⟨(R u63 Z3232 63),Z7075,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4855 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1296,(R (R Z5539 u90 90) u120 120),Z1296,Z1296⟩,⟨Z2187,Z6412,Z2187,Z2187⟩,⟨Z3460,(R (R Z7211 u82 82) u88 88),Z3460,Z3460⟩⟩,⟨⟨Z690,(R (R (R Z4976 u76 76) u90 90) u120 120),Z690,Z690⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z5828 u112 112),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u44 Z2465 44),Z6670,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3703,Z7396,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4170,Z7693,(R u1 Z38 1)⟩,⟨Z938,(R Z5145 u120 120),Z938,Z938⟩,⟨(R u44 (R u36 Z1832 36) 44),Z6099,(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R (R Z3012 u114 114) u126 126),Z6898,(R (R Z3012 u114 114) u126 126),(R (R Z3012 u114 114) u126 126)⟩⟩,⟨⟨(R u86 Z287 86),(R Z4740 u76 76),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1130,(R Z5424 u90 90),Z1130,Z1130⟩,⟨Z2110,Z6254,Z2110,Z2110⟩,⟨(R u127 Z3254 127),Z7107,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z476,(R Z4895 u120 120),Z476,Z476⟩,⟨Z1341,(R (R (R Z5581 u90 90) u112 112) u120 120),Z1341,Z1341⟩,⟨(R u44 (R u36 Z2253 36) 44),Z6504,(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨Z3521,(R Z7235 u82 82),Z3521,Z3521⟩⟩,⟨⟨Z718,(R Z5004 u76 76),Z718,Z718⟩,⟨Z1493,(R Z5853 u112 112),Z1493,Z1493⟩,⟨(R u49 Z2549 49),Z6727,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3763,(R Z7493 u88 88),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4378 u90 90),Z7758,(R u1 Z91 1)⟩,⟨Z970,(R (R Z5189 u112 112) u126 126),Z970,Z970⟩,⟨(R u102 Z1951 102),Z6131,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u44 Z3085 44),(R Z6956 u88 88),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u79 Z341 79),Z4772,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1191,Z5462,Z1191,Z1191⟩,⟨(R u44 Z2138 44),Z6323,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u63 Z3273 63),Z7133,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4918 u76 76) u120 120),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1395,(R Z5659 u112 112),Z1395,Z1395⟩,⟨Z2327,Z6548,Z2327,Z2327⟩,⟨Z3579,(R Z7277 u82 82),Z3579,Z3579⟩⟩,⟨⟨(R u79 Z744 79),(R Z5042 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1519,Z5910,Z1519,Z1519⟩,⟨Z2665,(R Z6757 u82 82),Z2665,Z2665⟩,⟨Z3861,(R Z7518 u88 88),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z162,Z4506,Z162,Z162⟩,⟨Z986,(R (R Z5231 u90 90) u112 112),Z986,Z986⟩,⟨(R u118 (R u102 Z1969 102) 118),(R Z6170 u82 82),(R u118 (R u102 Z1969 102) 118),(R u118 (R u102 Z1969 102) 118)⟩,⟨(R Z3123 u108 108),Z7019,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z386,(R Z4813 u90 90),Z386,Z386⟩,⟨Z1273,(R Z5509 u90 90),Z1273,Z1273⟩,⟨Z2154,(R Z6371 u88 88),Z2154,Z2154⟩,⟨Z3380,(R Z7180 u82 82),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z622 15),(R Z4954 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1412,(R Z5734 u112 112),Z1412,Z1412⟩,⟨Z2364,Z6620,Z2364,Z2364⟩,⟨Z3619,Z7331,Z3619,Z3619⟩⟩,⟨⟨(R u15 Z761 15),Z5062,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1617,Z6000,Z1617,Z1617⟩,⟨(R u127 Z2850 127),(R Z6803 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3978,(R Z7565 u88 88),Z3978,Z3978⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4094 u76 76),Z7645,(R u65 Z21 65)⟩,⟨Z878,(R (R Z5112 u90 90) u120 120),Z878,Z878⟩,⟨(R (R (R Z1762 u97 97) u100 100) u114 114),Z6058,(R (R (R Z1762 u97 97) u100 100) u114 114),(R (R (R Z1762 u97 97) u100 100) u114 114)⟩,⟨(R u113 Z2955 113),Z6865,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4710 u112 112) u120 120),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1046 u22 22),(R Z5299 u112 112),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u36 Z2048 36),(R Z6218 u82 82),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u63 Z3237 63),(R Z7085 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4877,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1300,(R (R Z5562 u90 90) u112 112),Z1300,Z1300⟩,⟨(R u99 Z2230 99),Z6446,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3465,(R Z7216 u82 82),Z3465,Z3465⟩⟩,⟨⟨Z695,(R Z4984 u76 76),Z695,Z695⟩,⟨Z1465,(R Z5835 u120 120),Z1465,Z1465⟩,⟨(R u49 Z2511 49),Z6692,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3735,Z7412,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4186 u126 126),Z7709,(R u1 Z42 1)⟩,⟨Z948,(R Z5168 u112 112),Z948,Z948⟩,⟨(R u44 (R u36 Z1836 36) 44),(R Z6104 u82 82),(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R u63 Z3025 63),(R Z6905 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z4748 u76 76) u120 120),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1167,(R (R Z5430 u90 90) u126 126),Z1167,Z1167⟩,⟨Z2116,Z6270,Z2116,Z2116⟩,⟨(R u127 Z3258 127),Z7112,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z484,(R (R Z4900 u112 112) u126 126),Z484,Z484⟩,⟨Z1364,Z5600,Z1364,Z1364⟩,⟨(R u44 (R u36 Z2257 36) 44),Z6519,(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨Z3540,(R Z7244 u82 82),Z3540,Z3540⟩⟩,⟨⟨Z723,(R (R Z5009 u76 76) u120 120),Z723,Z723⟩,⟨Z1497,(R Z5858 u112 112),Z1497,Z1497⟩,⟨(R u113 Z2621 113),Z6735,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3826,(R Z7501 u88 88),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),(R (R Z4418 u90 90) u126 126),Z7799,(R u99 (R u65 Z118 65) 99)⟩,⟨Z974,(R Z5208 u90 90),Z974,Z974⟩,⟨(R u118 (R u102 Z1956 102) 118),Z6142,(R u118 (R u102 Z1956 102) 118),(R u118 (R u102 Z1956 102) 118)⟩,⟨Z3099,Z6972,Z3099,Z3099⟩⟩,⟨⟨Z349,(R Z4781 u120 120),Z349,Z349⟩,⟨Z1201,(R Z5490 u112 112),Z1201,Z1201⟩,⟨Z2142,Z6340,Z2142,Z2142⟩,⟨Z3317,Z7154,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4923 u76 76) u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1399,(R Z5694 u112 112),Z1399,Z1399⟩,⟨Z2344,Z6558,Z2344,Z2344⟩,⟨Z3589,(R Z7291 u82 82),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5046 u76 76) u126 126),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u86 Z1534 86),Z5960,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R (R (R Z2694 u100 100) u114 114) u120 120),(R Z6765 u88 88),(R (R (R Z2694 u100 100) u114 114) u120 120),(R (R (R Z2694 u100 100) u114 114) u120 120)⟩,⟨Z3874,(R Z7527 u88 88),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4542 u120 120),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z990,(R Z5243 u112 112),Z990,Z990⟩,⟨(R Z2002 u35 35),(R (R Z6180 u82 82) u88 88),(R Z2002 u35 35),(R Z2002 u35 35)⟩,⟨(R u63 Z3127 63),(R Z7040 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4822 u90 90) u112 112),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1282 u90 90),(R (R Z5517 u90 90) u112 112),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2169,(R Z6380 u88 88),Z2169,Z2169⟩,⟨Z3399,(R Z7185 u82 82),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z645 79),(R Z4961 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1416,(R Z5740 u120 120),Z1416,Z1416⟩,⟨(R u102 Z2379 102),Z6639,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3639,Z7340,Z3639,Z3639⟩⟩,⟨⟨(R u15 Z765 15),(R Z5069 u112 112),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1630,Z6008,Z1630,Z1630⟩,⟨(R Z2880 u54 54),Z6817,(R Z2880 u54 54),(R Z2880 u54 54)⟩,⟨Z4002,Z7572,Z4002,Z4002⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4110 u76 76) u120 120),Z7660,(R u65 Z26 65)⟩,⟨Z888,Z5127,Z888,Z888⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u100 100),Z6075,(R (R u99 (R Z1812 u97 97) 99) u100 100),(R (R u99 (R Z1812 u97 97) 99) u100 100)⟩,⟨Z2965,Z6882,Z2965,Z2965⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z4726 u120 120) u126 126),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u86 Z1057 86),(R (R Z5307 u112 112) u120 120),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),(R Z6230 u82 82),(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨(R u63 Z3244 63),(R Z7094 u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4884,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1304,(R (R Z5568 u90 90) u112 112),Z1304,Z1304⟩,⟨(R u44 Z2245 44),Z6464,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3493,(R Z7224 u82 82),Z3493,Z3493⟩⟩,⟨⟨Z703,(R Z4989 u76 76),Z703,Z703⟩,⟨Z1471,(R Z5842 u126 126),Z1471,Z1471⟩,⟨(R u49 Z2524 49),Z6706,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3746,Z7446,Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4206,Z7717,(R u65 Z62 65)⟩,⟨Z952,(R Z5175 u120 120),Z952,Z952⟩,⟨(R Z1893 u38 38),(R Z6114 u88 88),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z3050 127),Z6929,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4757,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1177 u88 88),Z5441,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2125,Z6284,Z2125,Z2125⟩,⟨(R u127 Z3263 127),Z7118,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4904 u76 76),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1381,Z5606,Z1381,Z1381⟩,⟨(R u44 Z2261 44),Z6538,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3555,(R Z7251 u82 82),Z3555,Z3555⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5032 u76 76) u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1503,(R Z5864 u112 112),Z1503,Z1503⟩,⟨(R u113 (R u99 Z2632 99) 113),Z6744,(R u113 (R u99 Z2632 99) 113),(R u113 (R u99 Z2632 99) 113)⟩,⟨Z3831,(R Z7506 u88 88),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z4450,Z7827,(R u99 (R u65 Z129 65) 99)⟩,⟨Z978,(R Z5219 u120 120),Z978,Z978⟩,⟨(R u102 Z1961 102),Z6148,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z3110,Z6982,Z3110,Z3110⟩⟩,⟨⟨Z359,Z4800,Z359,Z359⟩,⟨Z1235,(R Z5496 u120 120),Z1235,Z1235⟩,⟨Z2146,(R Z6354 u88 88),Z2146,Z2146⟩,⟨Z3327,Z7162,Z3327,Z3327⟩⟩,⟨⟨(R u44 Z580 44),(R Z4930 u76 76),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1403,(R (R Z5704 u112 112) u126 126),Z1403,Z1403⟩,⟨Z2349,Z6567,Z2349,Z2349⟩,⟨Z3596,(R Z7308 u88 88),Z3596,Z3596⟩⟩,⟨⟨(R u79 Z752 79),(R (R (R Z5051 u76 76) u112 112) u120 120),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5968,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R (R Z2699 u100 100) u114 114) u120 120),Z6776,(R (R (R Z2699 u100 100) u114 114) u120 120),(R (R (R Z2699 u100 100) u114 114) u120 120)⟩,⟨Z3881,(R Z7542 u88 88),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R Z4634 u112 112),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1005,(R Z5255 u120 120),Z1005,Z1005⟩,⟨(R u99 Z2015 99),(R Z6190 u82 82),(R u99 Z2015 99),(R u99 Z2015 99)⟩,⟨(R u127 Z3163 127),(R Z7046 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z404 u88 88),Z4831,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1287,(R Z5525 u90 90),Z1287,Z1287⟩,⟨Z2179,(R Z6390 u88 88),Z2179,Z2179⟩,⟨Z3420,(R Z7199 u82 82),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4965 u76 76) u126 126),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1427,(R (R Z5749 u112 112) u126 126),Z1427,Z1427⟩,⟨Z2401,Z6644,Z2401,Z2401⟩,⟨Z3665,Z7350,Z3665,Z3665⟩⟩,⟨⟨(R u79 Z786 79),Z5091,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1653 u88 88),Z6020,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2884,Z6823,Z2884,Z2884⟩,⟨Z4026,Z7587,Z4026,Z4026⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4046 u126 126),Z7629,(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z5101 u126 126),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6036 u82 82),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2932 49),Z6832,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4658 u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1019 u82 82) u88 88),Z5266,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u36 Z2035 36),(R Z6203 u82 82),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z3200,Z7065,Z3200,Z3200⟩⟩,⟨⟨(R u1 Z421 1),Z4847,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1293,(R Z5535 u90 90),Z1293,Z1293⟩,⟨(R Z2184 u108 108),Z6402,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3454,(R (R Z7207 u82 82) u88 88),Z3454,Z3454⟩⟩,⟨⟨Z671,(R (R Z4973 u76 76) u90 90),Z671,Z671⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5822 u126 126),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6660,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3686,Z7380,Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z35,Z4138,Z7677,Z35⟩,⟨Z924,Z5141,Z924,Z924⟩,⟨(R u44 (R u36 Z1829 36) 44),Z6090,(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨Z2986,Z6890,Z2986,Z2986⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),(R (R Z4737 u76 76) u90 90),(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨(R u118 (R u86 Z1122 86) 118),(R Z5418 u90 90),(R u118 (R u86 Z1122 86) 118),(R u118 (R u86 Z1122 86) 118)⟩,⟨Z2105,Z6242,Z2105,Z2105⟩,⟨(R u127 Z3251 127),Z7101,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z471,(R Z4891 u120 120),Z471,Z471⟩,⟨Z1309,(R (R Z5577 u90 90) u112 112),Z1309,Z1309⟩,⟨(R u44 (R u36 Z2250 36) 44),Z6495,(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨Z3510,(R Z7231 u82 82),Z3510,Z3510⟩⟩,⟨⟨Z715,(R (R Z4999 u76 76) u120 120),Z715,Z715⟩,⟨Z1483,(R Z5848 u112 112),Z1483,Z1483⟩,⟨(R u49 Z2543 49),Z6721,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3760,(R Z7489 u88 88),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4250 u126 126),Z7751,(R u65 Z70 65)⟩,⟨Z966,(R Z5186 u126 126),Z966,Z966⟩,⟨(R u102 Z1901 102),Z6127,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z3062 127),(R Z6949 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4767 u126 126),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1188,Z5458,Z1188,Z1188⟩,⟨(R Z2135 u97 97),Z6310,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u63 Z3269 63),Z7127,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4915 u76 76),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1392,(R (R Z5647 u112 112) u120 120),Z1392,Z1392⟩,⟨Z2318,Z6544,Z2318,Z2318⟩,⟨Z3572,(R Z7272 u82 82),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5039 u76 76) u120 120),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1512,(R (R Z5871 u112 112) u126 126),Z1512,Z1512⟩,⟨Z2647,(R Z6752 u82 82),Z2647,Z2647⟩,⟨Z3848,(R Z7514 u88 88),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4482,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z983,(R Z5224 u90 90),Z983,Z983⟩,⟨(R u118 (R u102 Z1966 102) 118),Z6159,(R u118 (R u102 Z1966 102) 118),(R u118 (R u102 Z1966 102) 118)⟩,⟨(R Z3120 u108 108),Z7009,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z377,(R Z4810 u120 120),Z377,Z377⟩,⟨Z1248,(R Z5506 u120 120),Z1248,Z1248⟩,⟨(R u44 Z2151 44),(R Z6363 u88 88),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3375,(R Z7176 u82 82),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4936 u76 76) u126 126),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1408,(R Z5729 u120 120),Z1408,Z1408⟩,⟨Z2358,Z6615,Z2358,Z2358⟩,⟨Z3616,(R Z7319 u88 88),Z3616,Z3616⟩⟩,⟨⟨Z758,(R (R Z5056 u76 76) u126 126),Z758,Z758⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5990,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 Z2815 63),(R Z6796 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3886,(R Z7551 u88 88),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4066 u76 76) u90 90),Z7639,(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5108 u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u36 Z1726 36),(R Z6048 u88 88),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u113 Z2947 113),Z6841,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z244,(R Z4690 u126 126),Z244,Z244⟩,⟨Z1023,(R Z5294 u112 112),Z1023,Z1023⟩,⟨Z2039,(R Z6208 u82 82),Z2039,Z2039⟩,⟨(R u63 Z3233 63),(R Z7082 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4856 u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1297,(R Z5540 u90 90),Z1297,Z1297⟩,⟨(R Z2188 u108 108),Z6420,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3462,(R (R Z7212 u82 82) u88 88),Z3462,Z3462⟩⟩,⟨⟨Z691,(R (R Z4977 u76 76) u90 90),Z691,Z691⟩,⟨Z1447,(R (R Z5832 u112 112) u120 120),Z1447,Z1447⟩,⟨Z2478,Z6672,Z2478,Z2478⟩,⟨Z3704,(R Z7403 u88 88),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4174 u112 112),Z7694,(R u1 Z39 1)⟩,⟨Z939,(R Z5147 u126 126),Z939,Z939⟩,⟨(R u44 (R u36 Z1833 36) 44),Z6100,(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R (R (R Z3013 u90 90) u114 114) u126 126),Z6900,(R (R (R Z3013 u90 90) u114 114) u126 126),(R (R (R Z3013 u90 90) u114 114) u126 126)⟩⟩,⟨⟨(R u102 Z288 102),(R Z4744 u76 76),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1135,(R Z5426 u90 90),Z1135,Z1135⟩,⟨Z2112,Z6264,Z2112,Z2112⟩,⟨(R u127 Z3255 127),Z7108,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z478,(R Z4897 u126 126),Z478,Z478⟩,⟨Z1343,(R (R Z5582 u90 90) u112 112),Z1343,Z1343⟩,⟨(R u44 Z2254 44),Z6506,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3524,(R Z7237 u82 82),Z3524,Z3524⟩⟩,⟨⟨Z719,(R Z5005 u76 76),Z719,Z719⟩,⟨Z1494,Z5855,Z1494,Z1494⟩,⟨(R u49 Z2550 49),Z6730,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3765,(R Z7494 u88 88),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4402 u90 90),Z7763,(R u65 Z115 65)⟩,⟨Z971,(R Z5190 u120 120),Z971,Z971⟩,⟨(R u102 Z1952 102),Z6132,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z3086,(R Z6958 u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z343 79),Z4773,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1192,(R Z5463 u126 126),Z1192,Z1192⟩,⟨(R u44 Z2139 44),Z6335,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u63 Z3274 63),Z7136,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4919 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1396,(R Z5660 u120 120),Z1396,Z1396⟩,⟨Z2338,Z6554,Z2338,Z2338⟩,⟨Z3582,(R Z7280 u82 82),Z3582,Z3582⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5043 u76 76) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1524 u22 22),Z5954,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u36 Z2666 36),(R Z6760 u82 82),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3866,(R Z7519 u88 88),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z173,(R Z4510 u126 126),Z173,Z173⟩,⟨Z987,(R (R Z5232 u90 90) u120 120),Z987,Z987⟩,⟨(R u118 (R u102 Z1970 102) 118),(R Z6174 u82 82),(R u118 (R u102 Z1970 102) 118),(R u118 (R u102 Z1970 102) 118)⟩,⟨Z3124,Z7021,Z3124,Z3124⟩⟩,⟨⟨Z390,(R Z4814 u90 90),Z390,Z390⟩,⟨Z1274,(R Z5510 u90 90),Z1274,Z1274⟩,⟨Z2155,(R Z6374 u88 88),Z2155,Z2155⟩,⟨Z3392,(R Z7181 u82 82),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z630 15),(R Z4955 u76 76),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1413,(R Z5735 u120 120),Z1413,Z1413⟩,⟨Z2367,Z6626,Z2367,Z2367⟩,⟨Z3620,Z7332,Z3620,Z3620⟩⟩,⟨⟨(R u15 Z762 15),Z5066,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1627,Z6003,Z1627,Z1627⟩,⟨(R u127 Z2852 127),(R Z6805 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3982,Z7567,Z3982,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4098 u76 76),Z7646,(R u65 Z22 65)⟩,⟨(R Z885 u22 22),(R (R Z5114 u90 90) u126 126),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u99 Z1808 99),Z6062,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R u113 Z2956 113),Z6866,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4714 u112 112),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1048 u22 22),(R Z5302 u126 126),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u36 Z2049 36),(R Z6219 u82 82),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u63 Z3238 63),(R Z7088 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4879 u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1301,(R (R Z5563 u90 90) u120 120),Z1301,Z1301⟩,⟨(R Z2238 u108 108),Z6454,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3488,(R Z7217 u82 82),Z3488,Z3488⟩⟩,⟨⟨Z696,(R Z4985 u76 76),Z696,Z696⟩,⟨Z1467,Z5838,Z1467,Z1467⟩,⟨(R u49 Z2514 49),Z6698,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3739,Z7416,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4194,Z7712,(R u1 Z43 1)⟩,⟨Z949,Z5172,Z949,Z949⟩,⟨(R u36 Z1837 36),Z6106,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u63 Z3037 63),(R Z6907 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),(R Z4749 u76 76),(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1168,Z5432,Z1168,Z1168⟩,⟨Z2119,Z6278,Z2119,Z2119⟩,⟨(R u127 Z3259 127),Z7114,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z485,(R Z4901 u120 120),Z485,Z485⟩,⟨Z1369,Z5601,Z1369,Z1369⟩,⟨(R u44 Z2258 44),Z6520,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3542,(R Z7245 u82 82),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z726 15),(R Z5010 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1499,(R (R Z5859 u112 112) u126 126),Z1499,Z1499⟩,⟨(R u113 Z2622 113),Z6736,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3827,(R Z7502 u88 88),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4422,Z7802,(R u65 Z126 65)⟩,⟨Z975,Z5211,Z975,Z975⟩,⟨(R u102 Z1957 102),Z6143,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z3101,Z6975,Z3101,Z3101⟩⟩,⟨⟨Z353,Z4782,Z353,Z353⟩,⟨Z1202,(R Z5491 u120 120),Z1202,Z1202⟩,⟨Z2143,Z6346,Z2143,Z2143⟩,⟨Z3324,Z7155,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z557 79),(R Z4924 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1400,(R Z5699 u120 120),Z1400,Z1400⟩,⟨Z2345,Z6559,Z2345,Z2345⟩,⟨Z3591,Z7296,Z3591,Z3591⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5047 u76 76) u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u86 Z1540 86),(R Z5962 u82 82),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R (R Z2695 u114 114) u120 120),Z6767,(R (R Z2695 u114 114) u120 120),(R (R Z2695 u114 114) u120 120)⟩,⟨Z3875,(R Z7528 u88 88),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4546,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z991,Z5245,Z991,Z991⟩,⟨(R u99 Z2004 99),(R Z6182 u82 82),(R u99 Z2004 99),(R u99 Z2004 99)⟩,⟨(R u63 Z3128 63),(R Z7041 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z401,(R (R Z4823 u90 90) u120 120),Z401,Z401⟩,⟨(R Z1283 u90 90),(R (R Z5518 u90 90) u120 120),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2170,(R Z6386 u88 88),Z2170,Z2170⟩,⟨Z3412,(R Z7187 u82 82),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4962 u76 76) u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1418,(R Z5743 u112 112),Z1418,Z1418⟩,⟨(R u102 Z2383 102),Z6640,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3641,Z7343,Z3641,Z3641⟩⟩,⟨⟨(R u15 Z766 15),(R Z5070 u120 120),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1631,Z6014,Z1631,Z1631⟩,⟨(R Z2881 u54 54),Z6818,(R Z2881 u54 54),(R Z2881 u54 54)⟩,⟨Z4006,Z7577,Z4006,Z4006⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4114 u76 76),Z7667,(R u65 Z28 65)⟩,⟨(R Z889 u22 22),(R Z5134 u112 112),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R (R u99 (R Z1813 u97 97) 99) u100 100),Z6076,(R (R u99 (R Z1813 u97 97) 99) u100 100),(R (R u99 (R Z1813 u97 97) 99) u100 100)⟩,⟨Z2977,(R Z6884 u82 82),Z2977,Z2977⟩⟩,⟨⟨(R u86 Z276 86),(R Z4730 u126 126),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R Z1075 u117 117),(R Z5308 u112 112),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2083,(R Z6231 u82 82),Z2083,Z2083⟩,⟨(R u63 Z3247 63),Z7095,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z455,(R Z4885 u112 112),Z455,Z455⟩,⟨Z1305,(R (R Z5569 u90 90) u120 120),Z1305,Z1305⟩,⟨(R u44 Z2246 44),Z6467,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3495,(R Z7226 u82 82),Z3495,Z3495⟩⟩,⟨⟨Z704,(R Z4991 u76 76),Z704,Z704⟩,⟨Z1478,(R Z5843 u112 112),Z1478,Z1478⟩,⟨(R u113 Z2531 113),Z6713,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3749,Z7461,Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4210,Z7727,(R u65 Z63 65)⟩,⟨Z960,(R Z5177 u126 126),Z960,Z960⟩,⟨(R Z1894 u38 38),(R Z6116 u88 88),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z3051 127),Z6939,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4761,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1179 u88 88),(R Z5450 u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2130 u97 97),Z6290,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u63 Z3265 63),Z7120,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4906 u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1382,(R Z5628 u112 112),Z1382,Z1382⟩,⟨(R u44 (R u36 Z2262 36) 44),Z6539,(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,⟨Z3557,(R Z7254 u82 82),Z3557,Z3557⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z5033 u76 76) u120 120),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1504,(R (R Z5865 u112 112) u126 126),Z1504,Z1504⟩,⟨(R u113 Z2633 113),Z6747,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3832,(R Z7508 u88 88),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R Z4454 u112 112),Z7829,(R u99 (R u65 Z130 65) 99)⟩,⟨Z979,Z5220,Z979,Z979⟩,⟨(R u118 (R u102 Z1962 102) 118),Z6154,(R u118 (R u102 Z1962 102) 118),(R u118 (R u102 Z1962 102) 118)⟩,⟨Z3112,Z6985,Z3112,Z3112⟩⟩,⟨⟨Z365,Z4802,Z365,Z365⟩,⟨Z1236,(R Z5499 u112 112),Z1236,Z1236⟩,⟨(R u44 Z2147 44),(R Z6355 u88 88),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3328,Z7167,Z3328,Z3328⟩⟩,⟨⟨(R u44 Z581 44),(R Z4931 u76 76),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1404,(R Z5705 u120 120),Z1404,Z1404⟩,⟨Z2351,Z6568,Z2351,Z2351⟩,⟨Z3602,(R Z7309 u88 88),Z3602,Z3602⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5052 u76 76) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5974 u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2717 49),Z6785,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3882,(R Z7545 u88 88),Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z194,(R Z4638 u120 120),Z194,Z194⟩,⟨Z1006,(R Z5257 u126 126),Z1006,Z1006⟩,⟨(R u99 Z2016 99),(R Z6192 u82 82),(R u99 Z2016 99),(R u99 Z2016 99)⟩,⟨(R u127 Z3166 127),(R Z7047 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4834 u112 112),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1289,(R (R Z5528 u90 90) u112 112),Z1289,Z1289⟩,⟨Z2180,(R Z6392 u88 88),Z2180,Z2180⟩,⟨Z3433,(R (R Z7202 u82 82) u88 88),Z3433,Z3433⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4966 u76 76) u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1429,(R Z5750 u120 120),Z1429,Z1429⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6650,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3666,Z7352,Z3666,Z3666⟩⟩,⟨⟨(R u79 Z787 79),Z5095,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1654 u88 88),Z6030,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2885 u54 54),Z6825,(R Z2885 u54 54),(R Z2885 u54 54)⟩,⟨Z4030,Z7590,Z4030,Z4030⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4050 u76 76),Z7631,(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5102 u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6038,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2940 113),Z6835,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4659 u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1020 u82 82),(R Z5267 u126 126),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨(R u36 Z2036 36),(R Z6204 u82 82),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R Z3201 u54 54),Z7067,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u1 Z424 1),Z4852,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1294,(R Z5537 u90 90),Z1294,Z1294⟩,⟨(R Z2185 u108 108),Z6406,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3456,(R (R Z7208 u82 82) u88 88),Z3456,Z3456⟩⟩,⟨⟨Z688,(R (R Z4974 u76 76) u90 90),Z688,Z688⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5824 u112 112),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6663,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3697,Z7385,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4142,Z7690,(R u1 Z36 1)⟩,⟨Z934,Z5143,Z934,Z934⟩,⟨(R u36 Z1830 36),Z6091,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2989,Z6891,Z2989,Z2989⟩⟩,⟨⟨(R u86 Z285 86),(R Z4738 u76 76),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z5419 u90 90),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2107,Z6246,Z2107,Z2107⟩,⟨(R u127 Z3252 127),Z7104,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z472,Z4892,Z472,Z472⟩,⟨Z1311,(R (R Z5578 u90 90) u120 120),Z1311,Z1311⟩,⟨(R u44 (R u36 Z2251 36) 44),Z6496,(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨Z3517,(R Z7232 u82 82),Z3517,Z3517⟩⟩,⟨⟨Z716,(R Z5000 u76 76),Z716,Z716⟩,⟨Z1491,(R (R Z5849 u112 112) u126 126),Z1491,Z1491⟩,⟨(R u49 Z2544 49),Z6723,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3761,(R Z7490 u88 88),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z4354 u112 112),Z7753,(R Z87 u82 82)⟩,⟨Z967,(R (R Z5187 u112 112) u120 120),Z967,Z967⟩,⟨(R u102 Z1906 102),Z6128,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z3063 127),(R Z6952 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4769,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1189,(R Z5460 u112 112),Z1189,Z1189⟩,⟨Z2136,Z6311,Z2136,Z2136⟩,⟨(R u63 Z3270 63),Z7130,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z512,(R Z4916 u76 76),Z512,Z512⟩,⟨Z1393,(R Z5648 u112 112),Z1393,Z1393⟩,⟨Z2319,Z6546,Z2319,Z2319⟩,⟨Z3574,(R Z7274 u82 82),Z3574,Z3574⟩⟩,⟨⟨(R u79 Z742 79),(R Z5040 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1513,(R (R Z5872 u120 120) u126 126),Z1513,Z1513⟩,⟨(R u36 Z2663 36),(R Z6753 u82 82),(R u36 Z2663 36),(R u36 Z2663 36)⟩,⟨Z3849,(R Z7515 u88 88),Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4498 u112 112),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z984,(R Z5228 u90 90),Z984,Z984⟩,⟨(R u118 (R u102 Z1967 102) 118),Z6160,(R u118 (R u102 Z1967 102) 118),(R u118 (R u102 Z1967 102) 118)⟩,⟨(R Z3121 u108 108),Z7016,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z378,Z4811,Z378,Z378⟩,⟨Z1259,(R (R Z5507 u120 120) u126 126),Z1259,Z1259⟩,⟨(R u44 Z2152 44),(R Z6364 u88 88),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3376,(R Z7177 u82 82),Z3376,Z3376⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4952 u76 76) u90 90),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1410,Z5732,Z1410,Z1410⟩,⟨Z2360,Z6616,Z2360,Z2360⟩,⟨Z3617,Z7321,Z3617,Z3617⟩⟩,⟨⟨(R u15 Z759 15),Z5058,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5991,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u63 Z2826 63),(R Z6799 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3927,(R Z7561 u88 88),Z3927,Z3927⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4070 u76 76),Z7640,(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5110 u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1737 u38 38),Z6050,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2952 113),Z6845,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z247,(R Z4694 u112 112),Z247,Z247⟩,⟨Z1038,(R Z5295 u120 120),Z1038,Z1038⟩,⟨Z2040,(R Z6210 u82 82),Z2040,Z2040⟩,⟨(R u63 Z3234 63),(R Z7083 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4857,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1298,(R (R Z5541 u90 90) u126 126),Z1298,Z1298⟩,⟨Z2189,Z6436,Z2189,Z2189⟩,⟨Z3463,(R (R Z7214 u82 82) u88 88),Z3463,Z3463⟩⟩,⟨⟨Z692,(R (R (R Z4978 u76 76) u90 90) u126 126),Z692,Z692⟩,⟨Z1452,(R Z5833 u112 112),Z1452,Z1452⟩,⟨(R u49 Z2509 49),Z6690,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3706,(R Z7404 u88 88),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4178 u120 120),Z7696,(R u1 Z40 1)⟩,⟨Z940,Z5165,Z940,Z940⟩,⟨(R u36 Z1834 36),(R Z6102 u82 82),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R (R (R Z3016 u90 90) u114 114) u126 126),(R Z6901 u82 82),(R (R (R Z3016 u90 90) u114 114) u126 126),(R (R (R Z3016 u90 90) u114 114) u126 126)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),(R Z4745 u76 76),(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨Z1153,(R (R Z5427 u90 90) u112 112),Z1153,Z1153⟩,⟨Z2113,Z6266,Z2113,Z2113⟩,⟨(R u127 Z3256 127),Z7110,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z482,(R (R Z4898 u112 112) u120 120),Z482,Z482⟩,⟨Z1355,(R (R (R Z5583 u90 90) u112 112) u126 126),Z1355,Z1355⟩,⟨(R u44 Z2255 44),Z6512,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3525,(R Z7238 u82 82),Z3525,Z3525⟩⟩,⟨⟨Z721,(R Z5006 u76 76),Z721,Z721⟩,⟨Z1495,(R Z5856 u126 126),Z1495,Z1495⟩,⟨(R u49 Z2551 49),(R Z6731 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3769,(R Z7498 u88 88),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4406 u90 90) u112 112),Z7765,(R u65 Z116 65)⟩,⟨Z972,(R (R Z5191 u120 120) u126 126),Z972,Z972⟩,⟨(R u118 (R u102 Z1953 102) 118),Z6139,(R u118 (R u102 Z1953 102) 118),(R u118 (R u102 Z1953 102) 118)⟩,⟨(R u44 Z3087 44),Z6970,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u79 Z344 79),Z4777,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1199,(R Z5484 u112 112),Z1199,Z1199⟩,⟨(R u44 Z2140 44),Z6336,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u127 Z3297 127),Z7151,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4920 u76 76) u126 126),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1397,(R Z5662 u126 126),Z1397,Z1397⟩,⟨Z2342,Z6555,Z2342,Z2342⟩,⟨Z3585,(R Z7287 u82 82),Z3585,Z3585⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5044 u76 76) u120 120),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u86 Z1528 86),Z5956,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u36 Z2667 36),(R Z6761 u82 82),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3868,(R Z7521 u88 88),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z179,Z4534,Z179,Z179⟩,⟨Z988,(R (R Z5234 u90 90) u126 126),Z988,Z988⟩,⟨(R u102 Z1972 102),(R (R Z6178 u82 82) u88 88),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u63 Z3125 63),Z7031,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z392,(R Z4815 u90 90),Z392,Z392⟩,⟨Z1277,(R Z5514 u90 90),Z1277,Z1277⟩,⟨Z2156,(R Z6375 u88 88),Z2156,Z2156⟩,⟨Z3395,(R Z7182 u82 82),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z632 15),(R Z4959 u76 76),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1414,(R Z5737 u126 126),Z1414,Z1414⟩,⟨(R Z2370 u38 38),Z6627,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3632,Z7333,Z3632,Z3632⟩⟩,⟨⟨(R u15 Z763 15),Z5067,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1628,Z6004,Z1628,Z1628⟩,⟨(R (R Z2855 u117 117) u120 120),Z6806,(R (R Z2855 u117 117) u120 120),(R (R Z2855 u117 117) u120 120)⟩,⟨(R Z3994 u90 90),Z7568,(R Z3994 u90 90),(R Z3994 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4102 u76 76),Z7649,(R u65 Z24 65)⟩,⟨(R Z886 u22 22),Z5116,(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R u99 Z1809 99),Z6063,(R u99 Z1809 99),(R u99 Z1809 99)⟩,⟨(R u113 Z2958 113),Z6868,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z4718 u112 112) u126 126),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u86 Z1051 86),(R Z5303 u112 112),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2050,(R Z6220 u82 82),Z2050,Z2050⟩,⟨(R u63 Z3239 63),(R Z7091 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4880 u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1302,(R Z5566 u90 90),Z1302,Z1302⟩,⟨(R u44 Z2243 44),Z6455,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3489,(R Z7220 u82 82),Z3489,Z3489⟩⟩,⟨⟨Z697,(R (R Z4987 u76 76) u112 112),Z697,Z697⟩,⟨Z1469,(R Z5839 u112 112),Z1469,Z1469⟩,⟨(R u49 Z2515 49),Z6699,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3742,Z7443,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4198 u90 90),Z7714,(R u1 Z44 1)⟩,⟨Z950,Z5173,Z950,Z950⟩,⟨(R u44 (R u36 Z1838 36) 44),Z6110,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨(R u127 Z3045 127),(R Z6910 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),(R (R Z4750 u76 76) u126 126),(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1174,(R Z5439 u112 112),Z1174,Z1174⟩,⟨Z2121,Z6280,Z2121,Z2121⟩,⟨(R u127 Z3260 127),Z7115,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z492,(R (R Z4902 u120 120) u126 126),Z492,Z492⟩,⟨Z1370,(R Z5604 u112 112),Z1370,Z1370⟩,⟨(R u44 (R u36 Z2259 36) 44),Z6522,(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,⟨Z3547,(R Z7247 u82 82),Z3547,Z3547⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5011 u76 76) u126 126),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1500,(R (R Z5861 u120 120) u126 126),Z1500,Z1500⟩,⟨(R u113 (R u99 Z2623 99) 113),Z6737,(R u113 (R u99 Z2623 99) 113),(R u113 (R u99 Z2623 99) 113)⟩,⟨Z3829,(R Z7504 u88 88),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z4426,Z7819,(R u99 (R u65 Z127 65) 99)⟩,⟨Z976,Z5215,Z976,Z976⟩,⟨(R u118 (R u102 Z1958 102) 118),Z6144,(R u118 (R u102 Z1958 102) 118),(R u118 (R u102 Z1958 102) 118)⟩,⟨Z3106,Z6978,Z3106,Z3106⟩⟩,⟨⟨Z354,(R Z4783 u126 126),Z354,Z354⟩,⟨(R Z1203 u22 22),Z5492,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2144,(R Z6350 u88 88),Z2144,Z2144⟩,⟨Z3325,Z7157,Z3325,Z3325⟩⟩,⟨⟨(R Z562 u76 76),(R Z4926 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1401,(R (R Z5702 u112 112) u120 120),Z1401,Z1401⟩,⟨Z2347,Z6560,Z2347,Z2347⟩,⟨Z3593,Z7304,Z3593,Z3593⟩⟩,⟨⟨(R u79 Z750 79),(R Z5049 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1549 u90 90) u126 126),(R Z5963 u82 82),(R (R Z1549 u90 90) u126 126),(R (R Z1549 u90 90) u126 126)⟩,⟨(R (R (R Z2696 u100 100) u114 114) u120 120),Z6768,(R (R (R Z2696 u100 100) u114 114) u120 120),(R (R (R Z2696 u100 100) u114 114) u120 120)⟩,⟨Z3878,(R Z7530 u88 88),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z4550 u126 126),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z995,Z5247,Z995,Z995⟩,⟨(R u99 Z2009 99),(R Z6184 u82 82),(R u99 Z2009 99),(R u99 Z2009 99)⟩,⟨(R u63 Z3140 63),(R Z7042 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4825 u90 90) u126 126),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1285 u90 90),(R Z5519 u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2171,(R Z6387 u88 88),Z2171,Z2171⟩,⟨Z3417,(R Z7191 u82 82),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4963 u76 76) u120 120),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1420,(R (R Z5747 u112 112) u120 120),Z1420,Z1420⟩,⟨(R u102 Z2392 102),Z6642,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3654,Z7345,Z3654,Z3654⟩⟩,⟨⟨(R u15 Z767 15),(R Z5072 u126 126),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1644,Z6016,Z1644,Z1644⟩,⟨(R Z2882 u54 54),Z6819,(R Z2882 u54 54),(R Z2882 u54 54)⟩,⟨Z4018,Z7578,Z4018,Z4018⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4118 u76 76) u126 126),Z7669,(R u65 Z29 65)⟩,⟨Z917,(R Z5135 u120 120),Z917,Z917⟩,⟨(R (R u99 (R Z1814 u97 97) 99) u100 100),Z6080,(R (R u99 (R Z1814 u97 97) 99) u100 100),(R (R u99 (R Z1814 u97 97) 99) u100 100)⟩,⟨Z2978,Z6885,Z2978,Z2978⟩⟩,⟨⟨(R u102 Z277 102),(R Z4733 u76 76),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u86 Z1110 86),(R (R Z5309 u112 112) u126 126),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2084,(R Z6232 u82 82),Z2084,Z2084⟩,⟨(R u127 Z3248 127),Z7096,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z459,(R Z4886 u120 120),Z459,Z459⟩,⟨Z1306,(R (R Z5571 u90 90) u126 126),Z1306,Z1306⟩,⟨(R u44 (R u36 Z2247 36) 44),Z6472,(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨Z3496,(R Z7227 u82 82),Z3496,Z3496⟩⟩,⟨⟨Z709,(R Z4995 u76 76),Z709,Z709⟩,⟨Z1479,(R Z5844 u120 120),Z1479,Z1479⟩,⟨(R u113 Z2533 113),(R Z6714 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3756,Z7465,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4234,Z7729,(R u65 Z65 65)⟩,⟨Z961,(R Z5179 u112 112),Z961,Z961⟩,⟨(R Z1896 u38 38),Z6118,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z3056 127),(R Z6946 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4763,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1180 u88 88),Z5452,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2131 u97 97),(R Z6294 u88 88),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R u63 Z3266 63),Z7121,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z4907 u76 76) u90 90),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1388,Z5632,Z1388,Z1388⟩,⟨(R u44 Z2265 44),Z6540,(R u44 Z2265 44),(R u44 Z2265 44)⟩,⟨Z3560,(R Z7256 u82 82),Z3560,Z3560⟩⟩,⟨⟨(R u15 Z735 15),(R Z5036 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1506,(R (R Z5867 u120 120) u126 126),Z1506,Z1506⟩,⟨(R u113 (R u99 Z2634 99) 113),(R Z6748 u82 82),(R u113 (R u99 Z2634 99) 113),(R u113 (R u99 Z2634 99) 113)⟩,⟨Z3842,(R Z7509 u88 88),Z3842,Z3842⟩⟩⟩,⟨⟨⟨Z141,(R Z4458 u120 120),Z7831,Z141⟩,⟨Z980,(R Z5221 u126 126),Z980,Z980⟩,⟨(R u102 Z1963 102),Z6155,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z3115,Z6989,Z3115,Z3115⟩⟩,⟨⟨Z366,Z4806,Z366,Z366⟩,⟨Z1241,(R (R Z5503 u112 112) u120 120),Z1241,Z1241⟩,⟨(R u44 Z2148 44),(R Z6358 u88 88),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z3352,Z7169,Z3352,Z3352⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4933 u76 76) u112 112),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1405,(R (R Z5706 u120 120) u126 126),Z1405,Z1405⟩,⟨Z2352,Z6603,Z2352,Z2352⟩,⟨Z3613,(R Z7313 u88 88),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z754 79),(R (R (R Z5053 u76 76) u112 112) u126 126),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5975 u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2719 49),(R Z6793 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3883,(R Z7546 u88 88),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4646 u126 126),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1016,Z5261,Z1016,Z1016⟩,⟨(R u99 Z2022 99),(R Z6194 u82 82),(R u99 Z2022 99),(R u99 Z2022 99)⟩,⟨(R (R Z3175 u117 117) u126 126),(R Z7050 u82 82),(R (R Z3175 u117 117) u126 126),(R (R Z3175 u117 117) u126 126)⟩⟩,⟨⟨Z406,(R Z4835 u120 120),Z406,Z406⟩,⟨Z1290,(R (R Z5529 u90 90) u120 120),Z1290,Z1290⟩,⟨Z2181,(R Z6398 u88 88),Z2181,Z2181⟩,⟨Z3434,(R (R Z7203 u82 82) u88 88),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4967 u76 76) u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1438,(R (R Z5751 u120 120) u126 126),Z1438,Z1438⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6651,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3668,Z7355,Z3668,Z3668⟩⟩,⟨⟨(R u79 Z792 79),(R Z5098 u112 112),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1655,Z6031,Z1655,Z1655⟩,⟨Z2912,Z6826,Z2912,Z2912⟩,⟨(R Z4034 u112 112),Z7596,(R Z4034 u112 112),(R Z4034 u112 112)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4054 u76 76),Z7633,(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5103 u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6042,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2943 113),Z6836,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4678 u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1021 u88 88),(R Z5288 u112 112),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u36 Z2037 36),(R Z6206 u82 82),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R Z3203 u54 54),Z7071,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u1 Z426 1),Z4853,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1295,(R (R Z5538 u90 90) u112 112),Z1295,Z1295⟩,⟨(R Z2186 u108 108),Z6410,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3458,(R (R Z7209 u82 82) u88 88),Z3458,Z3458⟩⟩,⟨⟨Z689,(R (R (R Z4975 u76 76) u90 90) u112 112),Z689,Z689⟩,⟨(R Z1445 u76 76),(R Z5825 u120 120),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6664,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3701,Z7392,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4146,Z7691,(R u1 Z37 1)⟩,⟨Z935,(R Z5144 u112 112),Z935,Z935⟩,⟨(R u36 Z1831 36),Z6092,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2994,Z6894,Z2994,Z2994⟩⟩,⟨⟨(R u102 Z286 102),(R Z4739 u76 76),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1129,(R Z5420 u90 90),Z1129,Z1129⟩,⟨Z2108,Z6250,Z2108,Z2108⟩,⟨(R u127 Z3253 127),Z7106,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z475,(R Z4894 u112 112),Z475,Z475⟩,⟨Z1314,(R (R Z5580 u90 90) u126 126),Z1314,Z1314⟩,⟨(R u44 Z2252 44),Z6502,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3519,(R Z7234 u82 82),Z3519,Z3519⟩⟩,⟨⟨Z717,(R (R Z5001 u76 76) u126 126),Z717,Z717⟩,⟨Z1492,(R (R Z5851 u120 120) u126 126),Z1492,Z1492⟩,⟨(R u49 Z2545 49),Z6725,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3762,(R Z7491 u88 88),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z88,(R Z4374 u90 90),Z7755,Z88⟩,⟨Z969,(R Z5188 u112 112),Z969,Z969⟩,⟨(R (R Z1923 u97 97) u117 117),Z6130,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨Z3071,(R Z6955 u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z340 79),(R Z4770 u90 90),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1190,(R Z5461 u120 120),Z1190,Z1190⟩,⟨(R u44 Z2137 44),Z6312,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u63 Z3272 63),Z7131,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4917 u76 76) u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1394,(R Z5650 u120 120),Z1394,Z1394⟩,⟨Z2326,Z6547,Z2326,Z2326⟩,⟨Z3575,(R Z7275 u82 82),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5041 u76 76) u126 126),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1516,Z5902,Z1516,Z1516⟩,⟨(R u36 Z2664 36),(R Z6754 u82 82),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3854,(R Z7516 u88 88),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z4502 u120 120),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z985,(R Z5230 u90 90),Z985,Z985⟩,⟨(R u102 Z1968 102),Z6166,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R Z3122 u108 108),Z7018,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z380,(R Z4812 u126 126),Z380,Z380⟩,⟨Z1260,(R Z5508 u126 126),Z1260,Z1260⟩,⟨Z2153,(R Z6370 u88 88),Z2153,Z2153⟩,⟨Z3378,(R Z7178 u82 82),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z621 15),(R Z4953 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1411,Z5733,Z1411,Z1411⟩,⟨Z2361,Z6618,Z2361,Z2361⟩,⟨Z3618,Z7329,Z3618,Z3618⟩⟩,⟨⟨(R u15 Z760 15),(R Z5059 u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1606,Z5992,Z1606,Z1606⟩,⟨(R u127 Z2849 127),(R Z6802 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨(R Z3974 u76 76),(R Z7563 u88 88),(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4078 u76 76),Z7642,(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5111 u90 90) u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1756 102),Z6055,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2953 113),Z6847,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4698 u120 120),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1045 u22 22),(R Z5297 u126 126),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u36 Z2047 36),(R Z6212 u82 82),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u63 Z3235 63),(R Z7084 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4858 u126 126),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1299,(R Z5559 u90 90),Z1299,Z1299⟩,⟨(R u99 Z2229 99),Z6438,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z3464,(R Z7215 u82 82),Z3464,Z3464⟩⟩,⟨⟨Z694,(R Z4980 u76 76),Z694,Z694⟩,⟨Z1464,(R (R Z5834 u112 112) u126 126),Z1464,Z1464⟩,⟨(R u49 Z2510 49),Z6691,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3729,(R Z7407 u88 88),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4182,Z7705,(R u1 Z41 1)⟩,⟨Z941,Z5167,Z941,Z941⟩,⟨(R u44 (R u36 Z1835 36) 44),(R Z6103 u82 82),(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨(R (R (R Z3017 u90 90) u114 114) u126 126),(R (R Z6903 u82 82) u88 88),(R (R (R Z3017 u90 90) u114 114) u126 126),(R (R (R Z3017 u90 90) u114 114) u126 126)⟩⟩,⟨⟨(R u86 Z290 86),(R (R Z4747 u76 76) u112 112),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1154,(R (R Z5428 u90 90) u120 120),Z1154,Z1154⟩,⟨Z2115,Z6267,Z2115,Z2115⟩,⟨(R u127 Z3257 127),Z7111,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z483,(R Z4899 u112 112),Z483,Z483⟩,⟨Z1356,(R (R (R Z5585 u90 90) u120 120) u126 126),Z1356,Z1356⟩,⟨(R u44 (R u36 Z2256 36) 44),Z6518,(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨Z3536,(R Z7241 u82 82),Z3536,Z3536⟩⟩,⟨⟨Z722,(R (R Z5008 u76 76) u112 112),Z722,Z722⟩,⟨Z1496,(R (R Z5857 u112 112) u120 120),Z1496,Z1496⟩,⟨Z2594,(R Z6734 u88 88),Z2594,Z2594⟩,⟨Z3823,(R Z7500 u88 88),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4410 u90 90) u120 120),Z7767,(R u65 Z117 65)⟩,⟨Z973,(R Z5192 u126 126),Z973,Z973⟩,⟨(R u102 Z1955 102),Z6140,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u44 Z3091 44),Z6971,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4780 u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1200,Z5489,Z1200,Z1200⟩,⟨Z2141,Z6338,Z2141,Z2141⟩,⟨(R (R (R Z3316 u112 112) u120 120) u126 126),Z7152,(R (R (R Z3316 u112 112) u120 120) u126 126),(R (R (R Z3316 u112 112) u120 120) u126 126)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4922 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1398,(R Z5689 u112 112),Z1398,Z1398⟩,⟨Z2343,Z6556,Z2343,Z2343⟩,⟨Z3587,(R Z7289 u82 82),Z3587,Z3587⟩⟩,⟨⟨(R u79 Z747 79),(R Z5045 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1529,Z5959,Z1529,Z1529⟩,⟨Z2682,(R Z6763 u82 82),Z2682,Z2682⟩,⟨Z3873,(R Z7524 u88 88),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4538 u112 112),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z989,Z5236,Z989,Z989⟩,⟨Z1977,(R (R Z6179 u82 82) u88 88),Z1977,Z1977⟩,⟨(R u63 Z3126 63),(R (R Z7039 u82 82) u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z397,(R Z4819 u90 90),Z397,Z397⟩,⟨Z1280,(R Z5516 u90 90),Z1280,Z1280⟩,⟨Z2168,(R Z6378 u88 88),Z2168,Z2168⟩,⟨Z3397,(R Z7184 u82 82),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z634 15),(R Z4960 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1415,(R Z5739 u112 112),Z1415,Z1415⟩,⟨(R Z2373 u38 38),Z6631,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3637,Z7336,Z3637,Z3637⟩⟩,⟨⟨(R u15 Z764 15),Z5068,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1629,Z6007,Z1629,Z1629⟩,⟨Z2878,Z6807,Z2878,Z2878⟩,⟨Z3998,Z7571,Z3998,Z3998⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4106 u76 76) u112 112),Z7651,(R u65 Z25 65)⟩,⟨(R Z887 u22 22),(R Z5126 u126 126),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u99 Z1810 99),Z6064,(R u99 Z1810 99),(R u99 Z1810 99)⟩,⟨Z2961,Z6878,Z2961,Z2961⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4722 u120 120),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u86 Z1052 86),(R Z5306 u126 126),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u102 Z2060 102),(R Z6222 u82 82),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u63 Z3242 63),(R Z7092 u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4883,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1303,(R Z5567 u90 90),Z1303,Z1303⟩,⟨(R u44 (R u36 Z2244 36) 44),Z6463,(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨Z3491,(R Z7223 u82 82),Z3491,Z3491⟩⟩,⟨⟨Z702,(R (R Z4988 u76 76) u120 120),Z702,Z702⟩,⟨Z1470,(R Z5840 u120 120),Z1470,Z1470⟩,⟨(R u49 Z2518 49),Z6700,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3745,Z7445,Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4202,Z7715,(R u1 Z45 1)⟩,⟨Z951,(R Z5174 u112 112),Z951,Z951⟩,⟨(R u36 (R Z1841 u35 35) 36),Z6112,(R u36 (R Z1841 u35 35) 36),(R u36 (R Z1841 u35 35) 36)⟩,⟨(R u127 Z3049 127),(R Z6914 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z300,(R Z4754 u90 90),Z300,Z300⟩,⟨(R Z1176 u88 88),(R Z5440 u120 120),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2122,Z6282,Z2122,Z2122⟩,⟨(R u127 Z3261 127),Z7117,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z503,(R Z4903 u126 126),Z503,Z503⟩,⟨Z1375,(R Z5605 u120 120),Z1375,Z1375⟩,⟨(R u44 (R u36 Z2260 36) 44),Z6524,(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨Z3553,(R Z7250 u82 82),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z731 15),(R Z5030 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1501,(R (R Z5863 u112 112) u120 120),Z1501,Z1501⟩,⟨(R u113 Z2624 113),Z6741,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3830,(R Z7505 u88 88),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4438,Z7822,(R u65 Z128 65)⟩,⟨Z977,(R Z5218 u112 112),Z977,Z977⟩,⟨(R u118 (R u102 Z1960 102) 118),Z6146,(R u118 (R u102 Z1960 102) 118),(R u118 (R u102 Z1960 102) 118)⟩,⟨Z3108,Z6981,Z3108,Z3108⟩⟩,⟨⟨Z356,(R Z4799 u90 90),Z356,Z356⟩,⟨(R Z1204 u22 22),(R Z5495 u112 112),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2145,(R Z6352 u88 88),Z2145,Z2145⟩,⟨Z3326,Z7159,Z3326,Z3326⟩⟩,⟨⟨Z579,(R Z4929 u76 76),Z579,Z579⟩,⟨Z1402,(R Z5703 u112 112),Z1402,Z1402⟩,⟨Z2348,Z6566,Z2348,Z2348⟩,⟨Z3595,(R Z7307 u88 88),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5050 u76 76) u126 126),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5966,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2697 u100 100) u114 114),Z6772,(R (R Z2697 u100 100) u114 114),(R (R Z2697 u100 100) u114 114)⟩,⟨Z3879,(R Z7539 u88 88),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4630,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1004,(R Z5254 u112 112),Z1004,Z1004⟩,⟨(R u99 Z2010 99),(R Z6186 u82 82),(R u99 Z2010 99),(R u99 Z2010 99)⟩,⟨(R u127 Z3162 127),(R Z7043 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z403 u88 88),Z4827,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R Z1286 u90 90),(R Z5521 u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2172,(R Z6388 u88 88),Z2172,Z2172⟩,⟨Z3418,(R Z7194 u82 82),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z648 79),(R Z4964 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1425,(R Z5748 u112 112),Z1425,Z1425⟩,⟨(R (R Z2397 u112 112) u126 126),Z6643,(R (R Z2397 u112 112) u126 126),(R (R Z2397 u112 112) u126 126)⟩,⟨Z3661,Z7349,Z3661,Z3661⟩⟩,⟨⟨(R u15 Z768 15),(R Z5088 u90 90),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1651,Z6019,Z1651,Z1651⟩,⟨(R Z2883 u54 54),Z6822,(R Z2883 u54 54),(R Z2883 u54 54)⟩,⟨Z4022,Z7584,Z4022,Z4022⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4122,Z7670,(R u65 Z31 65)⟩,⟨Z922,Z5136,Z922,Z922⟩,⟨(R (R u99 (R Z1815 u97 97) 99) u100 100),Z6087,(R (R u99 (R Z1815 u97 97) 99) u100 100),(R (R u99 (R Z1815 u97 97) 99) u100 100)⟩,⟨Z2983,(R Z6887 u88 88),Z2983,Z2983⟩⟩,⟨⟨(R u86 Z281 86),(R Z4734 u76 76),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u118 (R u86 Z1111 86) 118),(R Z5310 u120 120),(R u118 (R u86 Z1111 86) 118),(R u118 (R u86 Z1111 86) 118)⟩,⟨Z2089,Z6234,Z2089,Z2089⟩,⟨(R u127 Z3249 127),Z7097,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z462,(R Z4888 u126 126),Z462,Z462⟩,⟨Z1307,(R (R Z5573 u90 90) u112 112),Z1307,Z1307⟩,⟨(R u44 Z2248 44),Z6490,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3498,(R Z7228 u82 82),Z3498,Z3498⟩⟩,⟨⟨Z710,(R Z4996 u76 76),Z710,Z710⟩,⟨Z1480,(R Z5846 u126 126),Z1480,Z1480⟩,⟨(R u113 Z2538 113),Z6719,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3758,Z7470,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4238 u112 112),Z7731,(R u65 Z66 65)⟩,⟨Z964,(R Z5183 u112 112),Z964,Z964⟩,⟨Z1897,Z6122,Z1897,Z1897⟩,⟨(R u127 Z3057 127),(R Z6947 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4764 u112 112),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1181,(R Z5453 u126 126),Z1181,Z1181⟩,⟨(R Z2133 u97 97),Z6298,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u63 Z3267 63),Z7124,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4910 u76 76),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1389,(R Z5634 u112 112),Z1389,Z1389⟩,⟨Z2295,Z6542,Z2295,Z2295⟩,⟨Z3564,(R Z7265 u82 82),Z3564,Z3564⟩⟩,⟨⟨(R u15 Z737 15),(R Z5037 u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1507,(R (R Z5869 u112 112) u120 120),Z1507,Z1507⟩,⟨(R u113 Z2635 113),(R (R Z6750 u82 82) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3845,(R Z7511 u88 88),Z3845,Z3845⟩⟩⟩,⟨⟨⟨Z146,(R Z4466 u126 126),Z7839,Z146⟩,⟨Z981,(R Z5222 u90 90),Z981,Z981⟩,⟨(R u118 (R u102 Z1964 102) 118),Z6156,(R u118 (R u102 Z1964 102) 118),(R u118 (R u102 Z1964 102) 118)⟩,⟨(R Z3118 u108 108),Z6994,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z369,Z4807,Z369,Z369⟩,⟨Z1242,(R Z5504 u112 112),Z1242,Z1242⟩,⟨(R u44 Z2149 44),(R Z6359 u88 88),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3372,Z7171,Z3372,Z3372⟩⟩,⟨⟨Z586,(R (R Z4934 u76 76) u120 120),Z586,Z586⟩,⟨Z1406,(R Z5707 u126 126),Z1406,Z1406⟩,⟨Z2354,Z6607,Z2354,Z2354⟩,⟨Z3614,(R Z7316 u88 88),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5054 u76 76) u120 120),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5979,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2806,(R Z6794 u88 88),Z2806,Z2806⟩,⟨Z3884,(R Z7548 u88 88),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4653,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z5264 u112 112),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2027,(R Z6195 u82 82),Z2027,Z2027⟩,⟨Z3196,(R Z7052 u82 82),Z3196,Z3196⟩⟩,⟨⟨(R u1 Z414 1),Z4836,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1291,(R (R Z5531 u90 90) u126 126),Z1291,Z1291⟩,⟨Z2182,(R Z6399 u88 88),Z2182,Z2182⟩,⟨Z3451,(R (R Z7204 u82 82) u88 88),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4968 u76 76) u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1441 u76 76) u90 90),Z5818,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6652,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3670,Z7359,Z3670,Z3670⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z5099 u120 120),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R Z1656 u88 88),(R Z6034 u82 82),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2920 49),Z6828,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨(R Z4038 u120 120),Z7611,(R Z4038 u120 120),(R Z4038 u120 120)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26221 ok26221)
