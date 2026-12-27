import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s22923 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138551552344108) (lf 57349) (lf 57349)) (node (lf 303139) (lf 8855301948771138011194) (lf 303139) (lf 303139)) (node (lf 4765294601) (lf 945837292588253204) (lf 4765294601) (lf 4765294601)) (lf 15906726059)) (node (node (lf 1138699) (lf 1135030264486920288) (lf 1138699) (lf 1138699)) (node (lf 129204361715851) (lf 666607518621007880) (lf 129204361715851) (lf 129204361715851)) (node (lf 1712209) (lf 909818391173873702) (lf 1712209) (lf 1712209)) (lf 8121131065)) (node (node (lf 3422724115) (lf 85767007600668) (lf 3422724115) (lf 3422724115)) (node (lf 16308920467) (lf 936823496263729160) (lf 16308920467) (lf 16308920467)) (node (lf 134705007206549) (lf 846777891995222072) (lf 134705007206549) (lf 134705007206549)) (lf 3326245)) (node (node (lf 12550627475) (lf 9150593959243499175976) (lf 12550627475) (lf 12550627475)) (node (lf 103366643761306) (lf 891789699013197836) (lf 103366643761306) (lf 103366643761306)) (node (lf 778331) (lf 990900776652734534) (lf 778331) (lf 778331)) (lf 3457393))) (node (node (node (lf 1204363) (lf 107214866579514) (lf 1204363) (lf 1204363)) (node (lf 1026913085091496068) (lf 8855446067257749012544) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 860169) (lf 6567806592340562624548) (lf 860169) (lf 860169)) (lf 131957302051044)) (node (node (lf 24740957921293) (lf 8043537100045640073232) (lf 24740957921293) (lf 24740957921293)) (node (lf 4094009381) (lf 8117315064743311228936) (lf 4094009381) (lf 4094009381)) (node (lf 6510223377) (lf 846770195413827626) (lf 6510223377) (lf 6510223377)) (lf 16980549821)) (node (node (lf 1243039678521843730) (lf 9298023790048298139676) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 12416491669) (lf 7748299120674179547148) (lf 12416491669) (lf 12416491669)) (node (lf 8120885333) (lf 9003074058645175894072) (lf 8120885333) (lf 8120885333)) (lf 3391803)) (node (node (lf 85837127663781805736280084) (lf 1116994970222805036) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12953559227) (lf 9003001976861882023948) (lf 12953559227) (lf 12953559227)) (node (lf 1876163) (lf 1062963868517335120) (lf 1876163) (lf 1876163)) (lf 3359103))) (node (node (node (lf 10000343173) (lf 1080971125838446656) (lf 10000343173) (lf 10000343173)) (node (lf 2751782949) (lf 9150593983432754987092) (lf 2751782949) (lf 2751782949)) (node (lf 59928551710789) (lf 8117396144929766834212) (lf 59928551710789) (lf 59928551710789)) (lf 7986913395)) (node (node (lf 3154239495) (lf 1116971880478507024) (lf 3154239495) (lf 3154239495)) (node (lf 11745411214) (lf 8117369107938839773192) (lf 11745411214) (lf 11745411214)) (node (lf 102158438020455122562727954) (lf 8707854088174666743850) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 1974497)) (node (node (lf 1237015) (lf 1116985074618040360) (lf 1237015) (lf 1237015)) (node (lf 828762948696850582) (lf 747674510937079820) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 120960977617098) (lf 8707800054874742849596) (lf 120960977617098) (lf 120960977617098)) (lf 3457357)) (node (node (lf 121508719730829) (lf 1080977167783411756) (lf 121508719730829) (lf 121508719730829)) (node (lf 12953559225) (lf 7453286327881157722132) (lf 12953559225) (lf 12953559225)) (lf 7047258181) (lf 864780749122306076))) (node (node (node (lf 13355786375) (lf 963886881576763476) (lf 13355786375) (lf 13355786375)) (node (lf 101716168335525) (lf 7453115184498247565320) (lf 101716168335525) (lf 101716168335525)) (node (lf 100344827939109294114947084) (lf 8707755005684329529380) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16712114419)) (node (node (lf 82209907356971112272592904) (lf 9150449830861283524624) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 7583834157) (lf 9002857859474782650376) (lf 7583834157) (lf 7583834157)) (node (lf 6241820741) (lf 891810589734125618) (lf 6241820741) (lf 6241820741)) (lf 3326221)) (node (node (lf 12416360585) (lf 7822284270745919422504) (lf 12416360585) (lf 12416360585)) (node (lf 12953526441) (lf 7231970430594467725324) (lf 12953526441) (lf 12953526441)) (node (lf 68725718491165) (lf 8707773037675025088580) (lf 68725718491165) (lf 68725718491165)) (lf 3490145)) (node (node (lf 87971266216078) (lf 864786791067549742) (lf 87971266216078) (lf 87971266216078)) (node (lf 125357547602052) (lf 7453367392674450538516) (lf 125357547602052) (lf 125357547602052)) (lf 7047274535) (lf 1116985077504344104)))) (node (node (node (node (lf 155655) (lf 878307492130979886) (lf 155655) (lf 155655)) (node (lf 1351843) (lf 9150666026733141884986) (lf 1351843) (lf 1351843)) (node (lf 860231) (lf 8707854076080038838292) (lf 860231) (lf 860231)) (lf 68726792478765)) (node (node (lf 9597722763) (lf 6198808649475800924176) (lf 9597722763) (lf 9597722763)) (node (lf 1053937981793255562) (lf 6272631650169745866760) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 44535523155985) (lf 1062940778773151782) (lf 44535523155985) (lf 44535523155985)) (lf 8389615675)) (node (node (lf 10134659219) (lf 1080949679992438812) (lf 10134659219) (lf 10134659219)) (node (lf 12416606373) (lf 9002956938666584981512) (lf 12416606373) (lf 12416606373)) (node (lf 1098995421161226388) (lf 7674728341350577111096) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3244331)) (node (node (lf 14698373275) (lf 95662612267052) (lf 14698373275) (lf 14698373275)) (node (lf 35738222026781) (lf 7748542315054057996300) (lf 35738222026781) (lf 35738222026781)) (node (lf 12986944728738600452128) (lf 8117504252211544850506) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3228021))) (node (node (node (lf 7158066364012550996100) (lf 1080966176089964602) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 100617059377319) (lf 1008919572671742028) (lf 100617059377319) (lf 100617059377319)) (node (lf 99740291233316286277107722) (lf 7305676355290286866468) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 7584211023)) (node (node (lf 80999653353768227677749252) (lf 9297915697060171284496) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7315365933) (lf 6936741458422261956616) (lf 7315365933) (lf 7315365933)) (node (lf 132505178595473) (lf 7674728333653995716650) (lf 132505178595473) (lf 132505178595473)) (lf 139104664395965)) (node (node (lf 10537312403) (lf 9150666010240467468316) (lf 10537312403) (lf 10537312403)) (node (lf 16443220117) (lf 9002677717688710758412) (lf 16443220117) (lf 16443220117)) (node (lf 794709) (lf 882808888037507132) (lf 794709) (lf 794709)) (lf 3244349)) (node (node (lf 86322065875085) (lf 963875879145439276) (lf 86322065875085) (lf 86322065875085)) (node (lf 139100906021021) (lf 6567779561946705330196) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892547) (lf 1098993765584797778) (lf 1892547) (lf 1892547)) (lf 3506559))) (node (node (node (lf 11074117765) (lf 116553870311459) (lf 11074117765) (lf 11074117765)) (node (lf 3825541159) (lf 666607515869544456) (lf 3825541159) (lf 3825541159)) (node (lf 59928551710733) (lf 7305757420083579682852) (lf 59928551710733) (lf 59928551710733)) (lf 8255332435)) (node (node (lf 11745239183) (lf 7822203192758487072784) (lf 11745239183) (lf 11745239183)) (node (lf 3154485265) (lf 7231952413996934955016) (lf 3154485265) (lf 3154485265)) (node (lf 8043744303020015894674) (lf 7231970451485188653106) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3162371)) (node (node (lf 1237127) (lf 783718699239850024) (lf 1237127) (lf 1237127)) (node (lf 1515577) (lf 7674611223571009454092) (lf 1515577) (lf 1515577)) (node (lf 120410617757850) (lf 990895279094595644) (lf 120410617757850) (lf 120410617757850)) (lf 3162451)) (node (node (lf 8117414157133615939724) (lf 1117009263874179116) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 614467) (lf 9002812830075578630164) (lf 614467) (lf 614467)) (lf 7315693605) (lf 963877533110681628))) (node (node (node (lf 13355901063) (lf 981902379597906006) (lf 13355901063) (lf 13355901063)) (node (lf 828755251310133384) (lf 8707493781512778776584) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 100949364644900102929465414) (lf 8707800041680603316260) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16712114405)) (node (node (lf 88520417976457) (lf 1116971880478769168) (lf 88520417976457) (lf 88520417976457)) (node (lf 7583637521) (lf 7748515291257270468616) (lf 7583637521) (lf 7583637521)) (node (lf 5704818709) (lf 8117477217419641045042) (lf 5704818709) (lf 5704818709)) (lf 3293461)) (node (node (lf 101165808402580) (lf 9150449844055423057960) (lf 101165808402580) (lf 101165808402580)) (node (lf 2039993) (lf 846753702739410956) (lf 2039993) (lf 2039993)) (node (lf 121510733455517) (lf 945863680867319876) (lf 121510733455517) (lf 121510733455517)) (lf 3228003)) (node (node (lf 4362346513) (lf 9150449847353957941294) (lf 4362346513) (lf 4362346513)) (node (lf 5839118407) (lf 8707745989688981749780) (lf 5839118407) (lf 5839118407)) (lf 66528037642343) (lf 105564055535660)))) (node (node (node (node (lf 1138821) (lf 1008901984982138926) (lf 1138821) (lf 1138821)) (node (lf 1351717) (lf 1080969471202000960) (lf 1351717) (lf 1351717)) (node (lf 7047094341) (lf 9003074038853966594068) (lf 7047094341) (lf 7047094341)) (lf 68726792233005)) (node (node (lf 11476787339) (lf 8855139796094808195088) (lf 11476787339) (lf 11476787339)) (node (lf 4094009387) (lf 7231862342004387381256) (lf 4094009387) (lf 4094009387)) (node (lf 62127843434513) (lf 7231952432688632627242) (lf 62127843434513) (lf 62127843434513)) (lf 68727329366077)) (node (node (lf 12013723795) (lf 7084387479601361141788) (lf 12013723795) (lf 12013723795)) (node (lf 12685041813) (lf 1062924286098735112) (lf 12685041813) (lf 12685041813)) (node (lf 118211661586583) (lf 891813888269008952) (lf 118211661586583) (lf 118211661586583)) (lf 3211569)) (node (node (lf 33537051025429) (lf 864791188308672556) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723570860061) (lf 9002920912068589207564) (lf 68723570860061) (lf 68723570860061)) (node (lf 876645) (lf 8707809069770579001418) (lf 876645) (lf 876645)) (lf 3187075))) (node (node (node (lf 2483101701) (lf 107215269232704) (lf 2483101701) (lf 2483101701)) (node (lf 100617059360903) (lf 1117009263874179148) (lf 100617059360903) (lf 100617059360903)) (node (lf 981897982089117834) (lf 7231925407792333471780) (lf 981897982089117834) (lf 981897982089117834)) (lf 1974385)) (node (node (lf 86321394720901) (lf 864770297587662864) (lf 86321394720901) (lf 86321394720901)) (node (lf 59926403915789) (lf 7674611221371986198536) (lf 59926403915789) (lf 59926403915789)) (node (lf 131955422773392) (lf 7674737340853250474026) (lf 131955422773392) (lf 131955422773392)) (lf 14093861976347205419070)) (node (node (lf 10537312389) (lf 837761893560320040) (lf 10537312389) (lf 10537312389)) (node (lf 1098981675520901268) (lf 6936714439023520940044) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 1794139) (lf 7674737350748855124028) (lf 1794139) (lf 1794139)) (lf 3408193)) (node (node (lf 121506572230797) (lf 1135012667535654956) (lf 121506572230797) (lf 121506572230797)) (node (lf 1135012671898730652) (lf 747678908983590932) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1925283) (lf 1099008059235991656) (lf 1925283) (lf 1925283)) (lf 878307490117713936))) (node (node (node (lf 13221798021) (lf 119859854393420) (lf 13221798021) (lf 13221798021)) (node (lf 3825541157) (lf 107759119401023) (lf 3825541157) (lf 3825541157)) (node (lf 51132727140365) (lf 8707709969688055742500) (lf 51132727140365) (lf 51132727140365)) (lf 16309182643)) (node (node (lf 11745222791) (lf 9297942718657935556624) (lf 11745222791) (lf 11745222791)) (node (lf 7583686697) (lf 7231970428395444469768) (lf 7583686697) (lf 7583686697)) (node (lf 1744981) (lf 7674728338052042227762) (lf 1744981) (lf 1744981)) (lf 3293443)) (node (node (lf 14429642899) (lf 8264925063722461151272) (lf 14429642899) (lf 14429642899)) (node (lf 66524816023593) (lf 7305712370893166362636) (lf 66524816023593) (lf 66524816023593)) (node (lf 68725987057755) (lf 7674737355146901635140) (lf 68725987057755) (lf 68725987057755)) (lf 3359067)) (node (node (lf 221199) (lf 1135024762163740716) (lf 221199) (lf 221199)) (node (lf 1663171) (lf 7305757411287486660628) (lf 1663171) (lf 1663171)) (lf 16443613413) (lf 92369915838504))) (node (node (node (lf 9731907719) (lf 1117010366271782998) (lf 9731907719) (lf 9731907719)) (node (lf 101166412497032) (lf 6567707497755597504520) (lf 101166412497032) (lf 101166412497032)) (node (lf 114912858300615) (lf 1062939679261524004) (lf 114912858300615) (lf 114912858300615)) (lf 16443547861)) (node (node (lf 720655664502898824) (lf 8855446040869469945872) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 11289668611578869858322) (lf 9002893888271801679880) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 64327672045589) (lf 8117504239017405317170) (lf 64327672045589) (lf 64327672045589)) (lf 3522845)) (node (node (lf 1946378259) (lf 8265069178910537269288) (lf 1946378259) (lf 1946378259)) (node (lf 94905178124558541550665754) (lf 7674728317161321299980) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103322218653) (lf 8707854102468317904964) (lf 139103322218653) (lf 139103322218653)) (lf 3211625)) (node (node (lf 10805813393) (lf 8855364992568851546158) (lf 10805813393) (lf 10805813393)) (node (lf 127008023109831) (lf 8117477200926966628372) (lf 127008023109831) (lf 127008023109831)) (lf 7584161833) (lf 116561319460908)))) (node (node (node (node (lf 1138823) (lf 1116988376039227438) (lf 1138823) (lf 1138823)) (node (lf 10773348921001831055364) (lf 7896161332227578953792) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7046995977) (lf 7674593222366639472676) (lf 7046995977) (lf 7046995977)) (lf 110016824868412175078228012)) (node (node (lf 13624500363) (lf 7084306408210998558736) (lf 13624500363) (lf 13624500363)) (node (lf 24741897609229) (lf 8117306057544056471560) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192781) (lf 7231970447087142141994) (lf 62128917192781) (lf 62128917192781)) (lf 14020088513050675216444)) (node (node (lf 14161436819) (lf 9297996768450533867548) (lf 14161436819) (lf 14161436819)) (node (lf 16443138197) (lf 6567707499954620760076) (lf 16443138197) (lf 16443138197)) (node (lf 14430027926) (lf 990893080071340088) (lf 14430027926) (lf 14430027926)) (lf 3309875)) (node (node (lf 51129237020685) (lf 1116992771199516716) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723570745373) (lf 945832894541742092) (lf 68723570745373) (lf 68723570745373)) (node (lf 106994141370981130044981282) (lf 1098989367538286666) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3416479))) (node (node (node (lf 2483200005) (lf 981891934036115520) (lf 2483200005) (lf 2483200005)) (node (lf 8486285992611741450374) (lf 1135043453861691468) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535388921925) (lf 7748434241857140441124) (lf 44535388921925) (lf 44535388921925)) (lf 7584161873)) (node (node (lf 85771571798154) (lf 963849490866208784) (lf 85771571798154) (lf 85771571798154)) (node (lf 96218744414351) (lf 6936777487219280986120) (lf 96218744414351) (lf 96218744414351)) (node (lf 1728595) (lf 909820590197129258) (lf 1728595) (lf 1728595)) (lf 2072769)) (node (node (lf 14295408773) (lf 963862685005742120) (lf 14295408773) (lf 14295408773)) (node (lf 1499191) (lf 7674584201973245181964) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357895706) (lf 909830485801779260) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3293509)) (node (node (lf 121506840682637) (lf 131948912148524) (lf 121506840682637) (lf 121506840682637)) (node (lf 516143) (lf 7453250299084138692628) (lf 516143) (lf 516143)) (lf 8929278100447367282850) (lf 1116999919636250640))) (node (node (node (lf 79187223900077411688054791) (lf 138551552344140) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 57727112224777) (lf 6272523563778688778248) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928551661581) (lf 882795693897973796) (lf 59928551661581) (lf 59928551661581)) (lf 13724936103172250681428)) (node (node (lf 1187857) (lf 7822284257551779889168) (lf 1187857) (lf 1187857)) (node (lf 4362444841) (lf 7748479262460251439112) (lf 4362444841) (lf 4362444841)) (node (lf 51132995625029) (lf 9002893911361545863218) (lf 51132995625029) (lf 51132995625029)) (lf 3457287)) (node (node (lf 10134659209) (lf 7822239234749645635624) (lf 10134659209) (lf 10134659209)) (node (lf 1515703) (lf 7305739392490930634764) (lf 1515703) (lf 1515703)) (node (lf 68725987057741) (lf 7674755369545411149892) (lf 68725987057741) (lf 68725987057741)) (lf 3318163)) (node (node (lf 1319055) (lf 1135039055815114796) (lf 1319055) (lf 1319055)) (node (lf 97926681115943859833552900) (lf 8117414150532183326740) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16443547813) (lf 864783498371137576))) (node (node (node (lf 92918464454789) (lf 1080983770423492698) (lf 92918464454789) (lf 92918464454789)) (node (lf 90068884478223274941366282) (lf 7305577260705321746440) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 936862535504150670) (lf 7231925408891845099558) (lf 936862535504150670) (lf 936862535504150670)) (lf 7986798679)) (node (node (lf 936836693155217544) (lf 7084306414808068325404) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 12282388627) (lf 8707754990291166740488) (lf 12282388627) (lf 12282388627)) (node (lf 121510330785941) (lf 9002956961756329164850) (lf 121510330785941) (lf 121510330785941)) (lf 3195173)) (node (node (lf 10537361555) (lf 9150539916047970631720) (lf 10537361555) (lf 10537361555)) (node (lf 102816351084699) (lf 8707745985290935238668) (lf 102816351084699) (lf 102816351084699)) (node (lf 1135030266232520860) (lf 9003074065242245660740) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3309933)) (node (node (lf 1581217) (lf 9298239972726016966702) (lf 1581217) (lf 1581217)) (node (lf 8486466157489704943750) (lf 8117504222524730900500) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 7315742795) (lf 123158389325868))))) (node (node (node (node (node (lf 90117) (lf 819750800632234030) (lf 90117) (lf 90117)) (node (lf 319523) (lf 9150449853951027707962) (lf 319523) (lf 319523)) (node (lf 663623) (lf 8707809040083765051412) (lf 663623) (lf 663623)) (lf 15772246187)) (node (node (lf 2885787659) (lf 1117024662070427760) (lf 2885787659) (lf 2885787659)) (node (lf 129205167022219) (lf 8707529810309797806088) (lf 129205167022219) (lf 129205167022219)) (node (lf 5436465229) (lf 936839988938145830) (lf 5436465229) (lf 5436465229)) (lf 8121032761)) (node (node (lf 5570207763) (lf 954848888547016732) (lf 5570207763) (lf 5570207763)) (node (lf 102816619585683) (lf 9002947931467330224136) (lf 102816619585683) (lf 102816619585683)) (node (lf 134704470204565) (lf 8707709980683172020280) (lf 134704470204565) (lf 134704470204565)) (lf 3211559)) (node (node (lf 14698111123) (lf 9150666016837537234984) (lf 14698111123) (lf 14698111123)) (node (lf 102816283967642) (lf 8707754992490189996044) (lf 102816283967642) (lf 102816283967642)) (node (lf 778319) (lf 8707854103567829532742) (lf 778319) (lf 778319)) (lf 3482023))) (node (node (node (lf 1335435) (lf 954870335869190202) (lf 1335435) (lf 1335435)) (node (lf 56628003266567) (lf 9298167925027583557696) (lf 56628003266567) (lf 56628003266567)) (node (lf 50033081294923) (lf 6789167521225479897124) (lf 50033081294923) (lf 50033081294923)) (lf 138554573168874)) (node (node (lf 42333143965709) (lf 8264898028930557345808) (lf 42333143965709) (lf 42333143965709)) (node (lf 3020201997) (lf 747672311913824264) (lf 3020201997) (lf 3020201997)) (node (lf 62128917192721) (lf 8707709972986590625834) (lf 62128917192721) (lf 62128917192721)) (lf 16980484285)) (node (node (lf 1243039678052057092) (lf 1116978477548535836) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 16443187365) (lf 8117234002149041668108) (lf 16443187365) (lf 16443187365)) (node (lf 794711) (lf 7305793462074738245692) (lf 794711) (lf 794711)) (lf 3506491)) (node (node (lf 85837127663781805736280076) (lf 1135009369000722476) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 106115557187741) (lf 1062926485121990668) (lf 106115557187741) (lf 106115557187741)) (node (lf 1876131) (lf 1098992666073170000) (lf 1876131) (lf 1876131)) (lf 3383707))) (node (node (node (lf 11074084997) (lf 1116999922857476160) (lf 11074084997) (lf 11074084997)) (node (lf 31338833174565) (lf 9150666041026793046100) (lf 31338833174565) (lf 31338833174565)) (node (lf 42336231399437) (lf 828752498369429540) (lf 42336231399437) (lf 42336231399437)) (lf 8255348851)) (node (node (lf 5301985295) (lf 1134986279256424464) (lf 5301985295) (lf 5301985295)) (node (lf 96218677297294) (lf 801715507442368520) (lf 96218677297294) (lf 96218677297294)) (node (lf 120410953392339) (lf 1062942977796407338) (lf 120410953392339) (lf 120410953392339)) (lf 1974465)) (node (node (lf 5838659591) (lf 1134999473395957800) (lf 5838659591) (lf 5838659591)) (node (lf 101167352135846) (lf 6936741460621285212172) (lf 101167352135846) (lf 101167352135846)) (node (lf 990912328639266970) (lf 9002947960054632546364) (lf 990912328639266970) (lf 990912328639266970)) (lf 3359055)) (node (node (lf 6936696433977169445004) (lf 963886874261880876) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115490054304) (lf 7674647256766074994708) (lf 106115490054304) (lf 106115490054304)) (lf 7047258149) (lf 878307490923020316))) (node (node (node (lf 11208351879) (lf 1008922877850550356) (lf 11208351879) (lf 11208351879)) (node (lf 92919941079177) (lf 7748263089678137262088) (lf 92919941079177) (lf 92919941079177)) (node (lf 1695823) (lf 909817291662245924) (lf 1695823) (lf 1695823)) (lf 16980549875)) (node (node (lf 79724190736521) (lf 9298023783451228373008) (lf 79724190736521) (lf 79724190736521)) (node (lf 7583670289) (lf 7305793433487435923464) (lf 7583670289) (lf 7583670289)) (node (lf 7852499029) (lf 9002902918560800620594) (lf 7852499029) (lf 7852499029)) (lf 3457297)) (node (node (lf 12416458889) (lf 7896071247040891846696) (lf 12416458889) (lf 12416458889)) (node (lf 1581241) (lf 7305757406889440149516) (lf 1581241) (lf 1581241)) (node (lf 123709890978005) (lf 936856481612562500) (lf 123709890978005) (lf 123709890978005)) (lf 3514795)) (node (node (lf 2214830097) (lf 7822284274044454305838) (lf 2214830097) (lf 2214830097)) (node (lf 1026937276495052932) (lf 7748515297854340235284) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 6912794663) (lf 95668450738220)))) (node (node (node (node (lf 155659) (lf 95668450983982) (lf 155659) (lf 155659)) (node (lf 1368227) (lf 9298276008120105762874) (lf 1368227) (lf 1368227)) (node (lf 581641) (lf 9003001981259928535060) (lf 581641) (lf 581641)) (lf 68727060930637)) (node (node (lf 10403029131) (lf 702640709660016656) (lf 10403029131) (lf 10403029131)) (node (lf 1053944578863022218) (lf 6567779555349635563528) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 6510223439) (lf 1098969576328986662) (lf 6510223439) (lf 6510223439)) (lf 8255135803)) (node (node (lf 10403094675) (lf 1116978477548273692) (lf 10403094675) (lf 10403094675)) (node (lf 12416606357) (lf 990866691792273416) (lf 12416606357) (lf 12416606357)) (node (lf 1098999269653250196) (lf 882806689014251576) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3260715)) (node (node (lf 8043618171440365453450) (lf 1008901980485435436) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723839311931) (lf 8117477196528920117260) (lf 68723839311931) (lf 68723839311931)) (node (lf 15101305041) (lf 936859780147445834) (lf 15101305041) (lf 15101305041)) (lf 3277173))) (node (node (node (lf 1089541) (lf 1080971125435793466) (lf 1089541) (lf 1089541)) (node (lf 96218610196615) (lf 1080977167783411788) (lf 96218610196615) (lf 96218610196615)) (node (lf 99740291233317385788735498) (lf 7674611236765148987428) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 7584210991)) (node (node (lf 81000834017446539126980612) (lf 783705503087034384) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7315234829) (lf 7231889363602151653384) (lf 7315234829) (lf 7315234829)) (node (lf 132506252353681) (lf 882798992432857130) (lf 132506252353681) (lf 132506252353681)) (lf 139104127525053)) (node (node (lf 1220755) (lf 9298275991627431346204) (lf 1220755) (lf 1220755)) (node (lf 16443023509) (lf 6125057699778824273932) (lf 16443023509) (lf 16443023509)) (node (lf 8120967253) (lf 8707746011679214305340) (lf 8120967253) (lf 8120967253)) (lf 3277117)) (node (node (lf 103914386186389) (lf 1008911876090232876) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953559197) (lf 738671709728833556) (lf 12953559197) (lf 12953559197)) (node (lf 1892515) (lf 1062970465587101788) (lf 1892515) (lf 1892515)) (lf 89619861700624))) (node (node (node (lf 13221601413) (lf 116561319460940) (lf 13221601413) (lf 13221601413)) (node (lf 2751782921) (lf 666607518017028104) (lf 2751782921) (lf 2751782921)) (node (lf 59928820162629) (lf 7453331372673524531236) (lf 59928820162629) (lf 59928820162629)) (lf 7718199347)) (node (node (lf 13892722831) (lf 8264925050528321617936) (lf 13892722831) (lf 13892722831)) (node (lf 7583686701) (lf 7305739390291907379208) (lf 7583686701) (lf 7583686701)) (node (lf 8929188018558074372242) (lf 7748479285549995622450) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 3219847)) (node (node (lf 1499287) (lf 7600842277067709333544) (lf 1499287) (lf 1499287)) (node (lf 35737953558569) (lf 765688909446594572) (lf 35737953558569) (lf 35737953558569)) (node (lf 1810525) (lf 1062952873401057340) (lf 1810525) (lf 1810525)) (lf 3277139)) (node (node (lf 8117414155484147122316) (lf 1008923970718318636) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 680003) (lf 828743702276407316) (lf 680003) (lf 680003)) (lf 7852564549) (lf 1008913529384468508))) (node (node (node (lf 13356032135) (lf 1008923975214694486) (lf 13356032135) (lf 13356032135)) (node (lf 101166412513444) (lf 9002641686692668473352) (lf 101166412513444) (lf 101166412513444)) (node (lf 100948774286038799349235726) (lf 945846088681275428) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 16712114389)) (node (node (lf 114908697043081) (lf 1134986279256686608) (lf 114908697043081) (lf 114908697043081)) (node (lf 7583834129) (lf 8117450172732132589576) (lf 7583834129) (lf 7583834129)) (node (lf 7852433429) (lf 909824988243640370) (lf 7852433429) (lf 7852433429)) (lf 3326229)) (node (node (lf 101165137297544) (lf 9298023796645367906344) (lf 101165137297544) (lf 101165137297544)) (node (lf 12953526441) (lf 8707709956493916209164) (lf 12953526441) (lf 12953526441)) (node (lf 139103053766813) (lf 8707809066472044118084) (lf 139103053766813) (lf 139103053766813)) (lf 3260771)) (node (node (lf 6509830161) (lf 9298023799943902789678) (lf 6509830161) (lf 6509830161)) (node (lf 6912925767) (lf 9002893894868871446548) (lf 6912925767) (lf 6912925767)) (lf 8121032807) (lf 107215269134380)))) (node (node (node (node (lf 1204357) (lf 1008913530592428078) (lf 1204357) (lf 1204357)) (node (lf 10773096719422698307588) (lf 1116998268757835840) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 5436383241) (lf 6789149506826970382372) (lf 5436383241) (lf 5436383241)) (lf 110016824881924623630630956)) (node (node (lf 13624270987) (lf 9297861653864642740240) (lf 13624270987) (lf 13624270987)) (node (lf 3020251149) (lf 7305649318299359805448) (lf 3020251149) (lf 3020251149)) (node (lf 6510223437) (lf 7305739408983605051434) (lf 6510223437) (lf 6510223437)) (lf 68727329235005)) (node (node (lf 14161207443) (lf 8264979100320919928860) (lf 14161207443) (lf 14161207443)) (node (lf 16443220147) (lf 1098953083654569992) (lf 16443220147) (lf 16443220147)) (node (lf 14430126278) (lf 909828286778523704) (lf 14430126278) (lf 14430126278)) (lf 3162419)) (node (node (lf 18143888187405) (lf 100060658843692) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738221912093) (lf 8117504218126684389388) (lf 35738221912093) (lf 35738221912093)) (node (lf 942181) (lf 990902975675990090) (lf 942181) (lf 942181)) (lf 3219847))) (node (node (node (lf 1409392645) (lf 927848738507571264) (lf 1409392645) (lf 1409392645)) (node (lf 127005875364007) (lf 1117010363385823308) (lf 127005875364007) (lf 127005875364007)) (node (lf 1053955576127045770) (lf 7305712384087305895972) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 7584211053)) (node (node (lf 702640716170477700) (lf 79169937834000) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 59927477723149) (lf 765686710423339016) (lf 59927477723149) (lf 59927477723149)) (node (lf 1080987069898670224) (lf 891806191687614506) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 2072825)) (node (node (lf 1286293) (lf 864783491727196200) (lf 1286293) (lf 1286293)) (node (lf 1098979476094877844) (lf 7231862344203410636812) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 51133398278219) (lf 891816087292264508) (lf 51133398278219) (lf 51133398278219)) (lf 3506497)) (node (node (lf 121508719730843) (lf 113254932774956) (lf 121508719730843) (lf 121508719730843)) (node (lf 532543) (lf 9002758786880050085908) (lf 532543) (lf 532543)) (lf 1990851) (lf 963877532305375248))) (node (node (node (lf 1105927) (lf 123158389325900) (lf 1105927) (lf 1105927)) (node (lf 2751766537) (lf 107759119622212) (lf 2751766537) (lf 2751766537)) (node (lf 59928820162573) (lf 7305793448880598712356) (lf 59928820162573) (lf 59928820162573)) (lf 2007157)) (node (node (lf 13892706439) (lf 7084387473004291375120) (lf 13892706439) (lf 13892706439)) (node (lf 4362461201) (lf 7305757404690416893960) (lf 4362461201) (lf 4362461201)) (node (lf 5704933445) (lf 7748515314347014651954) (lf 5704933445) (lf 5704933445)) (lf 3318163)) (node (node (lf 12282159239) (lf 8855220874082240544808) (lf 12282159239) (lf 12282159239)) (node (lf 1405189058262908968) (lf 801717706465624076) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 68725718605909) (lf 891820485338775620) (lf 68725718605909) (lf 68725718605909)) (lf 3391835)) (node (node (lf 86441664369572614215221262) (lf 1080987063388209196) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1728707) (lf 7453331363877431509012) (lf 1728707) (lf 1728707)) (lf 15906676933) (lf 107213658357800))) (node (node (node (lf 92918464454791) (lf 1117010368419266646) (lf 92918464454791) (lf 92918464454791)) (node (lf 1400875) (lf 6789068426640514777096) (lf 1400875) (lf 1400875)) (node (lf 114912858300559) (lf 1098968476817358884) (lf 114912858300559) (lf 114912858300559)) (lf 9298276040563618513108)) (node (node (lf 936828446616682632) (lf 9150666003643397701648) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 11289920813158002606098) (lf 7453376393276635529224) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 64327135043605) (lf 936846586007912498) (lf 64327135043605) (lf 64327135043605)) (lf 3359007)) (node (node (lf 3959660571) (lf 8855364989270316662824) (lf 3959660571) (lf 3959660571)) (node (lf 94905178124558541550600218) (lf 7748515293456293724172) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103053717661) (lf 9003002007648207601732) (lf 139103053717661) (lf 139103053717661)) (lf 3178861)) (node (node (lf 12953329821) (lf 8855392014166615818286) (lf 12953329821) (lf 12953329821)) (node (lf 963883583311200390) (lf 909808495569223700) (lf 963883583311200390) (lf 963883583311200390)) (lf 8121032745) (lf 117660831105068)))) (node (node (node (node (lf 1204359) (lf 1135002774548742190) (lf 1204359) (lf 1204359)) (node (lf 10773348923200854310916) (lf 8855392024062220468288) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 860241) (lf 8117315080136474017828) (lf 860241) (lf 860241)) (lf 110016824881924623227781164)) (node (node (lf 7453250302387237781643) (lf 756683907336044560) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59926403964965) (lf 738665112659066888) (lf 59926403964965) (lf 59926403964965)) (node (lf 53331750395921) (lf 7305757423382114566186) (lf 53331750395921) (lf 53331750395921)) (lf 14020088513050138345532)) (node (node (lf 7748434236364146507923) (lf 8265006121918684200988) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12685090981) (lf 6936642381429482881036) (lf 12685090981) (lf 12685090981)) (node (lf 118211594469526) (lf 9003002001051137835064) (lf 118211594469526) (lf 118211594469526)) (lf 3326259)) (node (node (lf 51131384569877) (lf 864793387331960876) (lf 51131384569877) (lf 51131384569877)) (node (lf 11658900736126696767532) (lf 9002956940865608237068) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 1892581) (lf 945870277937086544) (lf 1892581) (lf 1892581)) (lf 3473789))) (node (node (node (lf 4630683653) (lf 1008911880586788928) (lf 4630683653) (lf 4630683653)) (node (lf 8486322021408760414342) (lf 8855446074954330406990) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 59928820162635) (lf 801730900605157412) (lf 59928820162635) (lf 59928820162635)) (lf 13577312605488510992464)) (node (node (lf 85771370446980) (lf 981863889644126224) (lf 85771370446980) (lf 85771370446980)) (node (lf 96218677297294) (lf 7231925392399170682888) (lf 96218677297294) (lf 96218677297294)) (node (lf 50033618231379) (lf 936842187961401386) (lf 50033618231379) (lf 50033618231379)) (lf 2040049)) (node (node (lf 1745045) (lf 981877083783659560) (lf 1745045) (lf 1745045)) (node (lf 31339772796967) (lf 738667311682322444) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510733439179) (lf 8707773033276978577468) (lf 121510733439179) (lf 121510733439179)) (lf 3342661)) (node (node (lf 103914386137229) (lf 136347495530540) (lf 103914386137229) (lf 103914386137229)) (node (lf 1581121) (lf 765693307493105684) (lf 1581121) (lf 1581121)) (lf 1876069) (lf 1134996725959720976))) (node (node (node (lf 9597689991) (lf 963883583041880142) (lf 9597689991) (lf 9597689991)) (node (lf 3825541129) (lf 6936606350433440595976) (lf 3825541129) (lf 3825541129)) (node (lf 59929625468941) (lf 8707745998485074772004) (lf 59929625468941) (lf 59929625468941)) (lf 13724918087124272316500)) (node (node (lf 1140973577) (lf 7896071233846752313360) (lf 1140973577) (lf 1140973577)) (node (lf 3020234769) (lf 8117414143935113560072) (lf 3020234769) (lf 3020234769)) (node (lf 64327135158341) (lf 7453376416366379712562) (lf 64327135158341) (lf 64327135158341)) (lf 3211529)) (node (node (lf 12416376981) (lf 8855274917277769089064) (lf 12416376981) (lf 12416376981)) (node (lf 106115288719529) (lf 7453313345080875483148) (lf 106115288719529) (lf 106115288719529)) (node (lf 53332555702301) (lf 7748542345840383574084) (lf 53332555702301) (lf 53332555702301)) (lf 3375457)) (node (node (lf 1269911) (lf 1135043453861691436) (lf 1269911) (lf 1269911)) (node (lf 125908377182341) (lf 846758100785922068) (lf 125908377182341) (lf 125908377182341)) (lf 15369543845) (lf 954870334661230632))) (node (node (node (lf 11342520453) (lf 1080987068958376032) (lf 11342520453) (lf 11342520453)) (node (lf 90068884532266470469812234) (lf 7453151213295266594824) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 114363102478478) (lf 8117396146029278461990) (lf 114363102478478) (lf 114363102478478)) (lf 2039929)) (node (node (lf 1204243) (lf 8855193845887406506012) (lf 1204243) (lf 1204243)) (node (lf 16308953267) (lf 909801898499457032) (lf 16308953267) (lf 16308953267)) (node (lf 117112149942421) (lf 990889781536456754) (lf 117112149942421) (lf 117112149942421)) (lf 3227941)) (node (node (lf 10537361547) (lf 8265105207707556298792) (lf 10537361547) (lf 10537361547)) (node (lf 846779546229620890) (lf 9002893890470824935436) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1135028616763703452) (lf 8707773038774536716358) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3342701)) (node (node (lf 1843361) (lf 7822284278442500816950) (lf 1843361) (lf 1843361)) (node (lf 5436399685) (lf 936830093333495828) (lf 5436399685) (lf 5436399685)) (lf 7315742763) (lf 131952334995500))))) (node (node (node (node (node (lf 155653) (lf 837765199141748782) (lf 155653) (lf 155653)) (node (lf 352291) (lf 9298023806540972556346) (lf 352291) (lf 352291)) (node (lf 7047094343) (lf 9002956945263654748180) (lf 7047094343) (lf 7047094343)) (lf 129758144315562)) (node (node (lf 5033271307) (lf 1135039060579942512) (lf 5033271307) (lf 5033271307)) (node (lf 837765199679471754) (lf 9002677715489687502856) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 53331750412365) (lf 945847188192903206) (lf 53331750412365) (lf 53331750412365)) (lf 16712106168)) (node (node (lf 5570256915) (lf 963856087935975452) (lf 5570256915) (lf 5570256915)) (node (lf 8929061901273685835922) (lf 945830695518486536) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 990909030104334484) (lf 7305793459875714990136) (lf 990909030104334484) (lf 990909030104334484)) (lf 3162411)) (node (node (lf 12550627467) (lf 9298239969427482083368) (lf 12550627467) (lf 12550627467)) (node (lf 1548349) (lf 9002902897670079692812) (lf 1548349) (lf 1548349)) (node (lf 1843297) (lf 1062958370959196230) (lf 1843297) (lf 1843297)) (lf 3506545))) (node (node (node (lf 1597579) (lf 963877535123947578) (lf 1597579) (lf 1597579)) (node (lf 88859811120685952419553314) (lf 9150666030031676768320) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 50032947060747) (lf 6936741473815424745508) (lf 50032947060747) (lf 50032947060747)) (lf 138554371817700)) (node (node (lf 42334217707533) (lf 8855193839290336739344) (lf 42334217707533) (lf 42334217707533)) (node (lf 7315234853) (lf 9002758780282980319240) (lf 7315234853) (lf 7315234853)) (node (lf 132506252353743) (lf 7305793452179133595690) (lf 132506252353743) (lf 132506252353743)) (lf 16980353213)) (node (node (lf 10182981046450943836164) (lf 9298113862040845713436) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12684927125) (lf 666609717644263436) (lf 12684927125) (lf 12684927125)) (node (lf 8120967255) (lf 7674728343549600366652) (lf 8120967255) (lf 8120967255)) (lf 3522875)) (node (node (lf 85837127663780156267462668) (lf 105558217064492) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12685107357) (lf 1098955282677825548) (lf 12685107357) (lf 12685107357)) (node (lf 1925351) (lf 990907373722501202) (lf 1925351) (lf 1925351)) (lf 3408255))) (node (node (node (lf 13221568645) (lf 1135012670153392192) (lf 13221568645) (lf 13221568645)) (node (lf 22542605918217) (lf 9150666047623862812768) (lf 22542605918217) (lf 22542605918217)) (node (lf 59929625469003) (lf 8707691955289546227748) (lf 59929625469003) (lf 59929625469003)) (lf 7852679251)) (node (node (lf 9731956875) (lf 6862972500923845558288) (lf 9731956875) (lf 9731956875)) (node (lf 3154485289) (lf 8707664918298619166728) (lf 3154485289) (lf 3154485289)) (node (lf 118211795902611) (lf 1098971775352242218) (lf 118211795902611) (lf 118211795902611)) (lf 1843393)) (node (node (lf 5838921751) (lf 6862972514117985091624) (lf 5838921751) (lf 5838921751)) (node (lf 101167352135830) (lf 7231889365801174908940) (lf 101167352135830) (lf 101167352135830)) (node (lf 120960977617050) (lf 945859282820808764) (lf 120960977617050) (lf 120960977617050)) (lf 3457359)) (node (node (lf 8117288054694580748428) (lf 1008922871206674476) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 565315) (lf 7748434233061047418900) (lf 565315) (lf 565315)) (lf 7852630117) (lf 107212853313564))) (node (node (node (lf 13355835527) (lf 1117009268907638868) (lf 13355835527) (lf 13355835527)) (node (lf 101716168335497) (lf 8117197971152999383048) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535523139655) (lf 8707773020082839044132) (lf 44535523139655) (lf 44535523139655)) (lf 139104933028053)) (node (node (lf 114908697059469) (lf 1008885487811264528) (lf 114908697059469) (lf 114908697059469)) (node (lf 4362412049) (lf 7453367386077380771848) (lf 4362412049) (lf 4362412049)) (node (lf 6241820693) (lf 7674755359649806499890) (lf 6241820693) (lf 6241820693)) (lf 3178773)) (node (node (lf 828750302433935496) (lf 8265006128515753967656) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1515689) (lf 7674692288364302270476) (lf 1515689) (lf 1515689)) (node (lf 123709890977949) (lf 8707800059272789360708) (lf 123709890977949) (lf 123709890977949)) (lf 3539297)) (node (node (lf 4362346525) (lf 8265006131814288850990) (lf 4362346525) (lf 4362346525)) (node (lf 1026937276495052932) (lf 8117450179329202356244) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 15503777959) (lf 107214597963820)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954858789453594670) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400995) (lf 927847081589702720) (lf 1400995) (lf 1400995)) (node (lf 7047012361) (lf 1062930883168501780) (lf 7047012361) (lf 7047012361)) (lf 68727060930605)) (node (node (lf 11476770955) (lf 6420169578360718196752) (lf 11476770955) (lf 11476770955)) (node (lf 8633913991695749628042) (lf 6789140484234552836104) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7583965263) (lf 7231925411090868355114) (lf 7583965263) (lf 7583965263)) (lf 2072701)) (node (node (lf 12013707411) (lf 7084333436405832597532) (lf 12013707411) (lf 12013707411)) (node (lf 16443187379) (lf 8707854069482969071624) (lf 16443187379) (lf 16443187379)) (node (lf 1761367) (lf 8707746009480191049784) (lf 1761367) (lf 1761367)) (lf 3309867)) (node (node (lf 1286173) (lf 1080959575597105196) (lf 1286173) (lf 1286173)) (node (lf 33539064438813) (lf 909804097522712588) (lf 33539064438813) (lf 33539064438813)) (node (lf 123709890896033) (lf 8707800062571324244042) (lf 123709890896033) (lf 123709890896033)) (lf 3309941))) (node (node (node (lf 872488965) (lf 1116999922454822970) (lf 872488965) (lf 872488965)) (node (lf 127005338443943) (lf 963886874261880908) (lf 127005338443943) (lf 127005338443943)) (node (lf 120410416439435) (lf 765702103586127908) (lf 120410416439435) (lf 120410416439435)) (lf 7449927727)) (node (node (lf 81000834017453136196747268) (lf 819734300642869264) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 33538124849165) (lf 7305676339897124077576) (lf 33538124849165) (lf 33538124849165)) (node (lf 131956429430990) (lf 8707746001783609655338) (lf 131956429430990) (lf 131956429430990)) (lf 1139544861982818492)) (node (node (lf 14295408787) (lf 783718697226567720) (lf 14295408787) (lf 14295408787)) (node (lf 846777896962130068) (lf 6272631652368769122316) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 991317) (lf 9002893916859104002108) (lf 991317) (lf 991317)) (lf 3350935)) (node (node (lf 121506572230805) (lf 1080969471201902636) (lf 121506572230805) (lf 121506572230805)) (node (lf 16980123837) (lf 9002749779680795328532) (lf 16980123837) (lf 16980123837)) (node (lf 1990891) (lf 1098999263142936668) (lf 1990891) (lf 1990891)) (lf 878297594512916496))) (node (node (node (lf 11074183301) (lf 117653516156963) (lf 11074183301) (lf 11074183301)) (node (lf 7046766631) (lf 1098953083654234120) (lf 7046766631) (lf 7046766631)) (node (lf 44535388872717) (lf 7674692301558441803812) (lf 44535388872717) (lf 44535388872717)) (lf 16443662547)) (node (node (lf 11745222795) (lf 8855220860888101011472) (lf 11745222795) (lf 11745222795)) (node (lf 4362461225) (lf 828737105206640648) (lf 4362461225) (lf 4362461225)) (node (lf 8929206032956583854226) (lf 7305793456577180106802) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 3260675)) (node (node (lf 1761431) (lf 7822203205952626606120) (lf 1761431) (lf 1761431)) (node (lf 66524816023607) (lf 8707628891700623392780) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332555817045) (lf 1098981670956892220) (lf 53332555817045) (lf 53332555817045)) (lf 3293523)) (node (node (lf 8117414157133615890572) (lf 1080981565829988396) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1614019) (lf 9002839851673342902292) (lf 1614019) (lf 1614019)) (lf 7852564517) (lf 1080971123422527516))) (node (node (node (lf 1122313) (lf 1008923977362178134) (lf 1122313) (lf 1122313)) (node (lf 92919873962120) (lf 6051198663690790535176) (lf 92919873962120) (lf 92919873962120)) (node (lf 100949364644900102929465358) (lf 990882084955062308) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16980549861)) (node (node (lf 114909770817677) (lf 8265069165716397735952) (lf 114909770817677) (lf 114909770817677)) (node (lf 11216124835161132335144) (lf 882780300735184904) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 64327672045637) (lf 9002920932959310135346) (lf 64327672045637) (lf 64327672045637)) (lf 3391773)) (node (node (lf 101165808402568) (lf 1080956277062467624) (lf 101165808402568) (lf 101165808402568)) (node (lf 1531963) (lf 7305793435686459179020) (lf 1531963) (lf 1531963)) (node (lf 139103322218709) (lf 9002956971651933814852) (lf 139103322218709) (lf 139103322218709)) (lf 3309923)) (node (node (lf 6510092321) (lf 1080959575597350958) (lf 6510092321) (lf 6510092321)) (node (lf 5839052807) (lf 891794097059708948) (lf 5839052807) (lf 5839052807)) (lf 66527500754985) (lf 13086851116)))) (node (node (node (node (lf 1335429) (lf 1080959579020197934) (lf 1335429) (lf 1335429)) (node (lf 10773348923201055662114) (lf 1135012667535753280) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 860229) (lf 7231871364596804927524) (lf 860229) (lf 860229)) (lf 110016382146554406048989228)) (node (node (lf 11476885643) (lf 756683905188560912) (lf 11476885643) (lf 11476885643)) (node (lf 7315234859) (lf 7453223270889304653832) (lf 7315234859) (lf 7315234859)) (node (lf 7583965261) (lf 7674674290458467172394) (lf 7583965261) (lf 7583965261)) (lf 14020088513050675347548)) (node (node (lf 12013756563) (lf 8855274910680699322396) (lf 12013756563) (lf 12013756563)) (node (lf 12013838485) (lf 9003074032256896827400) (lf 12013838485) (lf 12013838485)) (node (lf 118211594469526) (lf 8707773031077955321912) (lf 118211594469526) (lf 118211594469526)) (lf 3227955)) (node (node (lf 33537319477269) (lf 954863182198259756) (lf 33537319477269) (lf 33537319477269)) (node (lf 68723839311917) (lf 936825695286984716) (lf 68723839311917) (lf 68723839311917)) (node (lf 942183) (lf 8707854105766852788298) (lf 942183) (lf 942183)) (lf 3375485))) (node (node (node (lf 2483134469) (lf 954870336271843392) (lf 2483134469) (lf 2483134469)) (node (lf 6715398561535624495238) (lf 1080987063388209228) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1053962173196812426) (lf 7453286336677250744356) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 7584194665)) (node (node (lf 702640716170477700) (lf 927820693310373904) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1433647) (lf 8707628889501600137224) (lf 1433647) (lf 1433647)) (node (lf 1080987069898670224) (lf 8707755008982864412714) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 2072817)) (node (node (lf 14295474325) (lf 92364077367336) (lf 14295474325) (lf 14295474325)) (node (lf 1098981675118133396) (lf 7305649320498383061004) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 104575551798932480008470554) (lf 8707755018878469062716) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 3547567)) (node (node (lf 121506840682645) (lf 119852807847980) (lf 121506840682645) (lf 121506840682645)) (node (lf 516155) (lf 6567806583544469602324) (lf 516155) (lf 516155)) (lf 1990819) (lf 1008913528579162128))) (node (node (node (lf 2617319431) (lf 131954482479180) (lf 2617319431) (lf 2617319431)) (node (lf 7046766629) (lf 5460866824533992112136) (lf 7046766629) (lf 7046766629)) (node (lf 59929625468997) (lf 7453367401470543560740) (lf 59929625468997) (lf 59929625468997)) (lf 68727597867093)) (node (node (lf 13892968591) (lf 8855274904083629555728) (lf 13892968591) (lf 13892968591)) (node (lf 7583834159) (lf 7453331357280361742344) (lf 7583834159) (lf 7583834159)) (node (lf 7852433491) (lf 8117450195821876772914) (lf 7852433491) (lf 7852433491)) (lf 3326211)) (node (node (lf 14429642887) (lf 9150368779262130241576) (lf 14429642887) (lf 14429642887)) (node (lf 12953526455) (lf 6936804511016068513804) (lf 12953526455) (lf 12953526455)) (node (lf 68725718605901) (lf 8707755023276515573828) (lf 68725718605901) (lf 68725718605901)) (lf 3473755)) (node (node (lf 1319067) (lf 1117015860944044076) (lf 1319067) (lf 1319067)) (node (lf 1613893) (lf 7674692292762348781588) (lf 1613893) (lf 1613893)) (lf 15906676901) (lf 783718705078321192))) (node (node (node (lf 11342520455) (lf 1135024766928781398) (lf 11342520455) (lf 11342520455)) (node (lf 32438747504683) (lf 6936642379230459625480) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912858267791) (lf 9003074047650059616292) (lf 114912858267791) (lf 114912858267791)) (lf 8121147495)) (node (node (lf 936836693155233932) (lf 9298239956233342550032) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 11289920815357025861650) (lf 7674737322161552801800) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 121510330785989) (lf 9002947954557074407474) (lf 121510330785989) (lf 121510330785989)) (lf 3490079)) (node (node (lf 6107144219) (lf 8265096200508301541416) (lf 6107144219) (lf 6107144219)) (node (lf 103916399648939) (lf 8117450174931155845132) (lf 103916399648939) (lf 103916399648939)) (node (lf 1135030266232520916) (lf 1062957271447568452) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 3244397)) (node (node (lf 15100813469) (lf 8855446057362144362542) (lf 15100813469) (lf 15100813469)) (node (lf 1035941177349128326) (lf 8707773011286746021908) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 108807751488355205487820840) (lf 119859854393388)))) (node (node (node (node (lf 1335431) (lf 864793393975787578) (lf 1335431) (lf 1335431)) (node (lf 11342749829) (lf 9150539929242110165056) (lf 11342749829) (lf 11342749829)) (node (lf 663561) (lf 747687705076613156) (lf 663561) (lf 663561)) (lf 1135039063399416036)) (node (node (lf 1155085) (lf 7822176171160722800656) (lf 1155085) (lf 1155085)) (node (lf 59927477723179) (lf 8707601867903835865096) (lf 59927477723179) (lf 59927477723179)) (node (lf 62127843418129) (lf 7453331375972059414570) (lf 62127843418129) (lf 62127843418129)) (lf 16980549869)) (node (node (lf 1220629) (lf 8855301932278463594524) (lf 1220629) (lf 1220629)) (node (lf 12685090965) (lf 7231790286609372577804) (lf 12685090965) (lf 12685090965)) (node (lf 6510272597) (lf 1062950674377801784) (lf 6510272597) (lf 6510272597)) (lf 3277113)) (node (node (lf 51131384569869) (lf 102259682132012) (lf 51131384569869) (lf 51131384569869)) (node (lf 11658900734477227884572) (lf 990868890815528972) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 1925349) (lf 990906274210873424) (lf 1925349) (lf 1925349)) (lf 3506557))) (node (node (node (lf 4630814725) (lf 1008913531800387648) (lf 4630814725) (lf 4630814725)) (node (lf 8486322024707295297670) (lf 8265105231896812109908) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388921869) (lf 6936804524210208047140) (lf 44535388921869) (lf 44535388921869)) (lf 16175177937)) (node (node (lf 85771571798148) (lf 1008885487811002384) (lf 85771571798148) (lf 85771571798148)) (node (lf 11745444006) (lf 7453286321284087955464) (lf 11745444006) (lf 11745444006)) (node (lf 102157552558725185994768402) (lf 8707800044979138199594) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 2040033)) (node (node (lf 10537312389) (lf 1008898681950535720) (lf 10537312389) (lf 10537312389)) (node (lf 101717107957927) (lf 8707601870102859120652) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733373595) (lf 8117504244514963456060) (lf 121510733373595) (lf 121510733373595)) (lf 3162443)) (node (node (lf 121506572181645) (lf 138546787221548) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362575929) (lf 7231925398996240449556) (lf 4362575929) (lf 4362575929)) (lf 7315726437) (lf 107212853051420))) (node (node (node (lf 10134560903) (lf 1008919579315667022) (lf 10134560903) (lf 10134560903)) (node (lf 7046897705) (lf 7231754255613330292744) (lf 7046897705) (lf 7046897705)) (node (lf 100344827939109294114947140) (lf 7674737337554715590692) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 13724936101522781798484)) (node (node (lf 1140957193) (lf 8265006115321614434320) (lf 1140957193) (lf 1140957193)) (node (lf 7583670313) (lf 846751503716155400) (lf 7583670313) (lf 7583670313)) (node (lf 46734814781461) (lf 7748524321546269409330) (lf 46734814781461) (lf 46734814781461)) (lf 3244301)) (node (node (lf 12416376969) (lf 864783492532666408) (lf 12416376969) (lf 12416376969)) (node (lf 12953526455) (lf 828739304229896204) (lf 12953526455) (lf 12953526455)) (node (lf 68725987057693) (lf 8117477227315245695044) (lf 68725987057693) (lf 68725987057693)) (lf 3408225)) (node (node (lf 1269903) (lf 8855256906177794457646) (lf 1269903) (lf 1269903)) (node (lf 125358554259650) (lf 8707709960891962720276) (lf 125358554259650) (lf 125358554259650)) (lf 1892455) (lf 1008898686447255592))) (node (node (node (lf 11342585993) (lf 1117015863829921888) (lf 11342585993) (lf 11342585993)) (node (lf 102816082649227) (lf 7748299118475156291592) (lf 102816082649227) (lf 102816082649227)) (node (lf 114363102445710) (lf 828753597881057318) (lf 114363102445710) (lf 114363102445710)) (lf 8121131113)) (node (node (lf 1543675923) (lf 9297915703657241051164) (lf 1543675923) (lf 1543675923)) (node (lf 12550824083) (lf 8707773004689676255240) (lf 12550824083) (lf 12550824083)) (node (lf 134705007206597) (lf 9003001997752602951730) (lf 134705007206597) (lf 134705007206597)) (lf 3260709)) (node (node (lf 12550643867) (lf 9150548923247225389096) (lf 12550643867) (lf 12550643867)) (node (lf 103366643826858) (lf 7453376395475658784780) (lf 103366643826858) (lf 103366643826858)) (node (lf 1135030266232471708) (lf 936857581124190278) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3285391)) (node (node (lf 12953329809) (lf 9150539923744552026166) (lf 12953329809) (lf 12953329809)) (node (lf 581701) (lf 9002947938064399990804) (lf 581701) (lf 581701)) (lf 7181262891) (lf 131954482479148))))) (node (node (node (node (node (lf 548869) (lf 864786796906020910) (lf 548869) (lf 548869)) (node (lf 417827) (lf 9298167921729048674362) (lf 417827) (lf 417827)) (node (lf 5436399625) (lf 990873288862040084) (lf 5436399625) (lf 5436399625)) (lf 1941613)) (node (node (lf 5033517067) (lf 1135043458626453624) (lf 5033517067) (lf 5033517067)) (node (lf 1053944579064422562) (lf 6125057697579801018376) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 62127843434573) (lf 990883184466690086) (lf 62127843434573) (lf 62127843434573)) (lf 8389615707)) (node (node (lf 5570453523) (lf 1008892084880769052) (lf 5570453523) (lf 5570453523)) (node (lf 12685090995) (lf 8707809033486695284744) (lf 12685090995) (lf 12685090995)) (node (lf 1098999269653364884) (lf 7453367412465659838520) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3195179)) (node (node (lf 14698111115) (lf 864786790262095916) (lf 14698111115) (lf 14698111115)) (node (lf 35738222026797) (lf 7674755338759085572108) (lf 35738222026797) (lf 35738222026797)) (node (lf 6510321745) (lf 1098987168515031110) (lf 6510321745) (lf 6510321745)) (lf 3178869))) (node (node (node (lf 1597587) (lf 1008913531397734458) (lf 1597587) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 9298276011418640646208) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99740291179273090748661770) (lf 7231889378995314442276) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 138554573168868)) (node (node (lf 42334217805837) (lf 9150341744470226436112) (lf 42334217805837) (lf 42334217805837)) (node (lf 4094009357) (lf 6567806576947399835656) (lf 4094009357) (lf 4094009357)) (node (lf 123709085573265) (lf 7453367404769078444074) (lf 123709085573265) (lf 123709085573265)) (lf 139104664527069)) (node (node (lf 1243039678521843716) (lf 9298167905236374257692) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 16443220133) (lf 8707529812508821061644) (lf 16443220133) (lf 16443220133)) (node (lf 991319) (lf 7748515319844572790844) (lf 991319) (lf 991319)) (lf 3178813)) (node (node (lf 85837127663781805736230924) (lf 954868679756480556) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 16980091067) (lf 9003074034455920082956) (lf 16980091067) (lf 16980091067)) (node (lf 1990887) (lf 9003002015344788996178) (lf 1990887) (lf 1990887)) (lf 3473791))) (node (node (node (lf 10000375941) (lf 1135014321366990912) (lf 10000375941) (lf 10000375941)) (node (lf 57727112241189) (lf 9298276037806919712880) (lf 57727112241189) (lf 57727112241189)) (node (lf 51132458688525) (lf 7231970443788607258660) (lf 51132458688525) (lf 51132458688525)) (lf 7852679219)) (node (node (lf 9731956871) (lf 7084333429808762830864) (lf 9731956871) (lf 9731956871)) (node (lf 4362461229) (lf 9002812823478508863496) (lf 4362461229) (lf 4362461229)) (node (lf 120410819158163) (lf 7231952437086679138354) (lf 120410819158163) (lf 120410819158163)) (lf 1135043461647171776)) (node (node (lf 1237139) (lf 7084333443002902364200) (lf 1237139) (lf 1237139)) (node (lf 101167352037526) (lf 7305676342096147333132) (lf 101167352037526) (lf 101167352037526)) (node (lf 120960977551514) (lf 9002956967253887303740) (lf 120960977551514) (lf 120960977551514)) (lf 3490127)) (node (node (lf 8117414157133615939732) (lf 1080980466318344236) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 581699) (lf 801722104512135188) (lf 581699) (lf 581699)) (lf 7315693637) (lf 954870333855924252))) (node (node (node (lf 11208417415) (lf 1135023667417153620) (lf 11208417415) (lf 11208417415)) (node (lf 101716168319113) (lf 630578721601978376) (lf 101716168319113) (lf 101716168319113)) (node (lf 61028197556295) (lf 936838889426518052) (lf 61028197556295) (lf 61028197556295)) (lf 16980582645)) (node (node (lf 114908697059465) (lf 1080943082922934288) (lf 114908697059465) (lf 114908697059465)) (node (lf 7583834153) (lf 7674728314962298044424) (lf 7583834153) (lf 7583834153)) (node (lf 7852433477) (lf 7748542335944778924082) (lf 7852433477) (lf 7852433477)) (lf 3277077)) (node (node (lf 87970997764232) (lf 8855301938875533361192) (lf 87970997764232) (lf 87970997764232)) (node (lf 16711622825) (lf 7748479264659274694668) (lf 16711622825) (lf 16711622825)) (node (lf 139103053766869) (lf 8117513256112264724548) (lf 139103053766869) (lf 139103053766869)) (lf 3162467)) (node (node (lf 6509830173) (lf 8855301942174068244526) (lf 6509830173) (lf 6509830173)) (node (lf 1630279) (lf 882786897804951572) (lf 1630279) (lf 1630279)) (lf 15503769766) (lf 107214866432044)))) (node (node (node (node (lf 1106053) (lf 963877534318641198) (lf 1106053) (lf 1106053)) (node (lf 1466531) (lf 1008911876090331200) (lf 1466531) (lf 1466531)) (node (lf 663621) (lf 1098959680724336660) (lf 663621) (lf 663621)) (lf 62129722466349)) (node (node (lf 13624254603) (lf 7084252365015470014480) (lf 13624254603) (lf 13624254603)) (node (lf 3020251173) (lf 6936714436824497684488) (lf 3020251173) (lf 3020251173)) (node (lf 53331750412305) (lf 6936804527508742930474) (lf 53331750412305) (lf 53331750412305)) (lf 68727329366109)) (node (node (lf 14161191059) (lf 8855220867485170778140) (lf 14161191059) (lf 14161191059)) (node (lf 12685041829) (lf 9003001974662858768392) (lf 12685041829) (lf 12685041829)) (node (lf 5839151175) (lf 7674737348549831868472) (lf 5839151175) (lf 5839151175)) (lf 3326251)) (node (node (lf 15944730714125) (lf 1116988373152940076) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723570860077) (lf 8707773006888699510796) (lf 68723570860077) (lf 68723570860077)) (node (lf 123709823778976) (lf 945866979402203210) (lf 123709823778976) (lf 123709823778976)) (lf 3252619))) (node (node (node (lf 1409359877) (lf 105564055633984) (lf 1409359877) (lf 1409359877)) (node (lf 127005875314855) (lf 981901273039798348) (lf 127005875314855) (lf 127005875314855)) (node (lf 1053962173398212802) (lf 8707628904894762926116) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 7449731119)) (node (node (lf 86321394720907) (lf 837748699420786704) (lf 86321394720907) (lf 86321394720907)) (node (lf 59927477723173) (lf 7453250292487068925960) (lf 59927477723173) (lf 59927477723173)) (node (lf 123159329751184) (lf 9002893906963499352106) (lf 123159329751184) (lf 123159329751184)) (lf 1007727)) (node (node (lf 10537312403) (lf 819747494782402600) (lf 10537312403) (lf 10537312403)) (node (lf 1098981675520901284) (lf 6789140486433576091660) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 991329) (lf 7453376421863937851452) (lf 991329) (lf 991329)) (lf 3375425)) (node (node (lf 103914386186381) (lf 1116998268757737516) (lf 103914386186381) (lf 103914386186381)) (node (lf 16980091037) (lf 7231871355800711905300) (lf 16980091037) (lf 16980091037)) (node (lf 1925315) (lf 9003074078436385194076) (lf 1925315) (lf 1925315)) (lf 864780748316999696))) (node (node (node (lf 13221666949) (lf 117660831105100) (lf 13221666949) (lf 13221666949)) (node (lf 57727112241161) (lf 1098953083654496264) (lf 57727112241161) (lf 57727112241161)) (node (lf 59929625501773) (lf 846766896878944292) (lf 59929625501773) (lf 59929625501773)) (lf 16443662515)) (node (node (lf 13892706443) (lf 9150368766067990708240) (lf 13892706443) (lf 13892706443)) (node (lf 3154452497) (lf 9002839845076273135624) (lf 3154452497) (lf 3154452497)) (node (lf 8929206034056095482002) (lf 7453367409167124955186) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 3285391)) (node (node (lf 12282159251) (lf 7895990182247599030312) (lf 12282159251) (lf 12282159251)) (node (lf 66524279136297) (lf 7231925394598193938444) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332555817037) (lf 7453376426261984362564) (lf 53332555817037) (lf 53332555817037)) (lf 3342675)) (node (node (lf 270363) (lf 1117010363385823276) (lf 270363) (lf 270363)) (node (lf 1630403) (lf 7231970434992514236436) (lf 1630403) (lf 1630403)) (lf 6778560549) (lf 1116999920441557020))) (node (node (node (lf 9740061023700435124228) (lf 1080981571400237142) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 101166412513416) (lf 6272559592575707807752) (lf 101166412513416) (lf 101166412513416)) (node (lf 100949364644900102929432590) (lf 8707854084876131860516) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16980549845)) (node (node (lf 114909770817673) (lf 8855391997673941401616) (lf 114909770817673) (lf 114909770817673)) (node (lf 1466419) (lf 8707745983091911983112) (lf 1466419) (lf 1466419)) (node (lf 51132995510293) (lf 7748569357542543196210) (lf 51132995510293) (lf 51132995510293)) (lf 3490077)) (node (node (lf 101165808386184) (lf 1134999473396219944) (lf 101165808386184) (lf 101165808386184)) (node (lf 33539064487979) (lf 7453367388276404027404) (lf 33539064487979) (lf 33539064487979)) (node (lf 123709890928797) (lf 990899677141106756) (lf 123709890928797) (lf 123709890928797)) (lf 3342691)) (node (node (lf 1319069) (lf 1135002771931103278) (lf 1319069) (lf 1319069)) (node (lf 56630687883271) (lf 9002902902068126203924) (lf 56630687883271) (lf 56630687883271)) (lf 8121098345) (lf 113262784528428)))) (node (node (node (node (lf 1597573) (lf 1080971124630487086) (lf 1597573) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 8265069192104676802624) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 565257) (lf 7453232293481722200100) (lf 565257) (lf 565257)) (lf 110016824881924623630434348)) (node (node (lf 13624369291) (lf 6420223621556246741008) (lf 13624369291) (lf 13624369291)) (node (lf 33538124898341) (lf 7674584199774221926408) (lf 33538124898341) (lf 33538124898341)) (node (lf 5436448785) (lf 828755796904312874) (lf 5436448785) (lf 5436448785)) (lf 14020088513050675347516)) (node (node (lf 14161240211) (lf 9150422815860589019164) (lf 14161240211) (lf 14161240211)) (node (lf 16443138213) (lf 6272559594774731063308) (lf 16443138213) (lf 16443138213)) (node (lf 14430126230) (lf 936849884542795832) (lf 14430126230) (lf 14430126230)) (lf 3277107)) (node (node (lf 33537050976269) (lf 1080963973643681836) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723839311901) (lf 8707800028486463782924) (lf 68723839311901) (lf 68723839311901)) (node (lf 942187) (lf 1062960569982451786) (lf 942187) (lf 942187)) (lf 3391869))) (node (node (node (lf 4630618117) (lf 963877535526600768) (lf 4630618117) (lf 4630618117)) (node (lf 8486322024707362447522) (lf 1135030259721961548) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8634058124478159274122) (lf 7674647265562168016932) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 7584194641)) (node (node (lf 79174300680324) (lf 954842291477250064) (lf 79174300680324) (lf 79174300680324)) (node (lf 3154468903) (lf 9002776794681489833992) (lf 3154468903) (lf 3154468903)) (node (lf 131956429430928) (lf 9002902914162754109482) (lf 131956429430928) (lf 131956429430928)) (lf 2072801)) (node (node (lf 1220741) (lf 954855485616783400) (lf 1220741) (lf 1220741)) (node (lf 1098981675520786580) (lf 7453223273088327909388) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 104576584825608357357961242) (lf 7748542341442337062972) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3260741)) (node (node (lf 103914654638221) (lf 123151745384492) (lf 103914654638221) (lf 103914654638221)) (node (lf 516151) (lf 7231889370199221420052) (lf 516151) (lf 516151)) (lf 1597603) (lf 1080971122617221136))) (node (node (node (lf 4764803079) (lf 136352529055820) (lf 4764803079) (lf 4764803079)) (node (lf 57728185999397) (lf 6051162634893771505672) (lf 57728185999397) (lf 57728185999397)) (node (lf 51132458639373) (lf 7674728330355460833316) (lf 51132458639373) (lf 51132458639373)) (lf 13724936103172250681444)) (node (node (lf 7600842263877932630150) (lf 864770298393133072) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7583686673) (lf 7674692286165279014920) (lf 7583686673) (lf 7583686673)) (node (lf 5704933397) (lf 882803390479368242) (lf 5704933397) (lf 5704933397)) (lf 3408135)) (node (node (lf 14429905047) (lf 9297942731852075089960) (lf 14429905047) (lf 14429905047)) (node (lf 12416639145) (lf 7231952416195958210572) (lf 12416639145) (lf 12416639145)) (node (lf 68725718605853) (lf 9002902928456405270596) (lf 68725718605853) (lf 68725718605853)) (lf 3490139)) (node (node (lf 1319063) (lf 1117024657037197356) (lf 1319063) (lf 1319063)) (node (lf 5704884293) (lf 7748479269057321205780) (lf 5704884293) (lf 5704884293)) (lf 16443547845) (lf 819747502097350696))) (node (node (node (lf 9731907717) (lf 1008926176385433690) (lf 9731907717) (lf 9731907717)) (node (lf 90068884532267570048622626) (lf 7231790284410349322248) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 114363102478534) (lf 8707628905994274553894) (lf 114363102478534) (lf 114363102478534)) (lf 8121147447)) (node (node (lf 936836693155233928) (lf 6420223628153316507676) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 12550856883) (lf 891787499989942280) (lf 12550856883) (lf 12550856883)) (node (lf 134705007206611) (lf 945853785262669874) (lf 134705007206611) (lf 134705007206611)) (lf 3178789)) (node (node (lf 6107389979) (lf 8855392010868080934952) (lf 6107389979) (lf 6107389979)) (node (lf 103916399583387) (lf 882782499758440460) (lf 103916399583387) (lf 103916399583387)) (node (lf 1008927827197329564) (lf 1098986069003403332) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3260781)) (node (node (lf 1319057) (lf 9150666020136072118318) (lf 1319057) (lf 1319057)) (node (lf 1035945575395639430) (lf 9002920916466635718676) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1925227) (lf 123156241842220)))) (node (node (node (node (lf 1597575) (lf 878307492936286266) (lf 1597575) (lf 1597575)) (node (lf 15369314469) (lf 9150548936441364922432) (lf 15369314469) (lf 15369314469)) (node (lf 7047094281) (lf 8707610890496253411364) (lf 7047094281) (lf 7047094281)) (lf 1135039063399416036)) (node (node (lf 42333143932939) (lf 7895963147455695224848) (lf 42333143932939) (lf 42333143932939)) (node (lf 59926403964941) (lf 9002749773083725561864) (lf 59926403964941) (lf 59926403964941)) (node (lf 7584096337) (lf 7674692304856976687146) (lf 7584096337) (lf 7584096337)) (lf 16980549853)) (node (node (lf 1243008891726479364) (lf 9150449837458353291292) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 16443220153) (lf 7453151215494289850380) (lf 16443220153) (lf 16443220153)) (node (lf 712789) (lf 1098979471933636664) (lf 712789) (lf 712789)) (lf 3359035)) (node (node (lf 85837127537679366701088780) (lf 1080966172666970156) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 11658900736126696652828) (lf 8707854071681992327180) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 1990885) (lf 8707854109065387671632) (lf 1990885) (lf 1990885)) (lf 3539325))) (node (node (node (lf 9463472261) (lf 1080969474624847936) (lf 9463472261) (lf 9463472261)) (node (lf 1384489) (lf 9150548947436481200212) (lf 1384489) (lf 1384489)) (node (lf 51132458688581) (lf 7674674287159932289060) (lf 51132458688581) (lf 51132458688581)) (lf 16175169744)) (node (node (lf 5301739535) (lf 1080943082922672144) (lf 5301739535) (lf 5301739535)) (node (lf 11745443982) (lf 7748434226463977652232) (lf 11745443982) (lf 11745443982)) (node (lf 102158438002440724053245970) (lf 990885383489945642) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 2040001)) (node (node (lf 14295474325) (lf 1080956277062205480) (lf 14295474325) (lf 14295474325)) (node (lf 100617327796375) (lf 9002749775282748817420) (lf 100617327796375) (lf 100617327796375)) (node (lf 120410684874907) (lf 936852083566051388) (lf 120410684874907) (lf 120410684874907)) (lf 3293515)) (node (node (lf 121508719730837) (lf 1008919572671741996) (lf 121508719730837) (lf 121508719730837)) (node (lf 11806208975238779568160) (lf 7305712375291212873748) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 7852597349) (lf 783715955829489692))) (node (node (node (lf 11208302727) (lf 1080977173353726030) (lf 11208302727) (lf 11208302727)) (node (lf 7046766601) (lf 7305541231908302716936) (lf 7046766601) (lf 7046766601)) (node (lf 100344237589254090412032012) (lf 891802893152731172) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 13724936103172250566740)) (node (node (lf 44531361882121) (lf 8855301925681393827856) (lf 44531361882121) (lf 44531361882121)) (node (lf 4362444817) (lf 8707709954294892953608) (lf 4362444817) (lf 4362444817)) (node (lf 64327135158293) (lf 8117459203021131530290) (lf 64327135158293) (lf 64327135158293)) (lf 3293453)) (node (node (lf 10805747849) (lf 7600923341861002149928) (lf 10805747849) (lf 10805747849)) (node (lf 12416639145) (lf 8707691942095406694412) (lf 12416639145) (lf 12416639145)) (node (lf 68725718556701) (lf 909834883848290372) (lf 68725718556701) (lf 68725718556701)) (lf 3473761)) (node (node (lf 1237135) (lf 7084387489496965791790) (lf 1237135) (lf 1237135)) (node (lf 116561454579844) (lf 7305793440084505690132) (lf 116561454579844) (lf 116561454579844)) (lf 7047274567) (lf 1080956280485314600))) (node (node (node (lf 756683911430455428) (lf 1117015865977405536) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 129205167055019) (lf 8117233999950018412552) (lf 129205167055019) (lf 129205167055019)) (node (lf 113813011087502) (lf 882796793409601574) (lf 113813011087502) (lf 113813011087502)) (lf 66528306077753)) (node (node (lf 1812111379) (lf 864776894657429532) (lf 1812111379) (lf 1812111379)) (node (lf 16308986035) (lf 9002920909869565952008) (lf 16308986035) (lf 16308986035)) (node (lf 121510330671253) (lf 1098976173398753330) (lf 121510330671253) (lf 121510330671253)) (lf 3309861)) (node (node (lf 14698127515) (lf 8855446054063609479208) (lf 14698127515) (lf 14698127515)) (node (lf 103366643826842) (lf 7748524300655548481548) (lf 103366643826842) (lf 103366643826842)) (node (lf 794719) (lf 945864780378947654) (lf 794719) (lf 794719)) (lf 3375473)) (node (node (lf 15100813457) (lf 8265006138411358617658) (lf 15100813457) (lf 15100813457)) (node (lf 7047012421) (lf 8117513229723985657876) (lf 7047012421) (lf 7047012421)) (lf 15906726091) (lf 138549404860460))))))
set_option maxRecDepth 524288 in
private def p22923 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d8c3ab400d8e5a0032380c72d0e011b8639686e08e371cb438d46d18eb21b4236fc7590dbd1d363ac874c8dab1e0c36a47818f061e023a2c7830e891df63cc87968ea71e643a947218f321c823b4c7a30ed11b5e3d186d68ea31e8c3a847438f461d0a38fc7a30e3d1dbe3be878a8e571df4395471d8efa1c72394c78f0e511b763c786dc8e231e4c38846f58f221bd2364c7910d911d263c887488d631e9c358476d8f4a1ac23b5c7a90d611da63d086b08b331dac2cc47678ed2166237ac7670b311bce3b785988db31db42cc41d38dea074a36bc6f303a5016636b80588dab1b6402c400d8daa0032368c6d100191b36366800c8d931b240064df1840217146f84371876a0dc21b9c3b506e514de2c0853688d7160c23544698b0611a2237c58308dd10a61e4842889830f2c26044e189d2138272ec3cd1cb9394e1318e5287c70f341f14e37841638da5ffc3cd17fd38ee1e98e3a9c4b17f47124e1583fa3852700c3d11c01381e3288e068ec30f443b04dd5878a37526eec5c91bb939a60308de482ef0ed40bb4d1587a234520e6c3cd039937261e68dc8850b08341424289841a0a22143c20d050d0f7e1e683de87cb0f341f243dd879a0f7221bc3d1086d10c61e88430885f0f44217423b841608ea11bc20b046d08f6105823c8517083414544cf87a6133a264c3d3099108d6105823487ef0f3c1fb4305841e0c12146c20d05190fd61e783f487e70f3c1f9443387a210ca21ac3d1086913361e984cc902f0f4440b43f9879e0fe271fc5d51c052e7e1068b9e8b6f16dc71f4dbb809e36ea733c2bf04691ba63ac86e9024539060a68e409ccb398432d4e6383ee03da730c7390f19397e70d878c9cbb174c1f243f980d617941fc4e5b81a203340144e5985b60b7446f4e5789aa13ac2738be289970f4c2654e5581920b02729c209008638dc2cd80bc9ca307941c481730341393e0c380c503c139360f3876503421bc639a86f09c9707dc0b243e3808a0f8a724c14b0681391e7238e490336067452a4e4994fe065c5324e4794ea296c0cc8ada9c2f176c70b4e4597d6135c6b644cb8ca2132a721c3d3079a14224d0c9a1123e245c1c3890a9c832e1c28c4e3383f605a2265c1190995268671989af0712268271fc5a9003e08ea387c72d0e1d38f60f781db038d38ee08784cc9c730c14014827d030a0e0271bc05f04750bce10382f29c6b07bc0b24e33871a0e4c5014e2f87a6132a5cfc60301320a2a0f9c1f307852e2e102808304f52dd65c58e2f16ea11045cf4e2f971638bc21f8b789c6308241308345047938be2228b8b971e2e2c22a8b6e9c5b053428b4e2b888e110c6b84e29806e388a713c1d503b6059a712c205010e09ea711c5c707b11ce63ac87389c4307540ed816c9c3f040c01c84df1ba238766e581229c371d643744e198e761bae39686ea9c2f014405e4b878bca2e1a70ac0c901e937ce2e280311be5384e2e286910c3138462e485fb040a020c6ee82791c1f370c37b4e0d81f21b92705c4eb02451c4e043827881f31e4438940f381f20764079416f85a20b9c463416b82d6075c0b74e098276142a703c119099d38161e7806501aa0fe2701c0490179380604784309bff189c6fec02902f207820cfc57f0b12067c6b2c75d0ddb1e643764d5983f208860a6816c817b082411040b98172004405e4239841608e268ac08f08652e1e1058d1496e32e1c6b28b711ab12e1e5c3844308822e5a5c3cd8d08b22e1a6fdc1750a712dc6224844116e137e606a847a8ec3023c21a468b8e661d8c3b043e1808e042401441778d1605dc1b841cd809e0f820e5c1cb03aa07326f1c5991bc618626fbc4f30202049210cc5c3043137d60fb816c8db71be43c986da9be708046f8c2af043537be07580b49bdb06342bd4deb838202ea6f4c2010431037e016845301be02aa6f3c6ab0c4537962d0859b07e9378e3b987910ecd377610080351bb937860f781688eeb1e3c3ba4ddf8d221972367c6cf0f1619726eec2b10435376e0ab83449bb318c42584dd782be05640f04dd58b9600ec27983d89ba7137c08181249ba3173410d4dcf82ae145a6e6c1251b971bf4373c77d0dcd372602583e09b8f07641604bc997920a941518a689793295c1558a9c8c370234059461787a22f222c8c61b0b22185a5e4c603013210ca085c327061e2f22084c10b021207826e2c3cd0ba60f826dfc3cd08e20f842ce8432800f001c0018dbe9b7b052c1ac81648e0b36f4382473d8f221cf23a0c7830e8136ee1e68dba9b871e443824ca7829a07823b8c5fb0bf2329a3a5c6cf0e951b2e36587708e2f1b3c38b4dc1879a176c1f04dbf8bf2109a6dec7910ee51c0e3c987029b77175c28183e48e7f0f341f046d38da61cfa6dcc7150e131e3c38446e38ebe1e0c371462782a2055401446238c4e1674311415382a6053c0144db78292051c0144d1580d608ea686c71f0f461e5203cc07300f200a25a6c2a505460a3c5a64d0798ea0aac59f481782f605fc21a47b78f6e345422c8d068f6f11242218d0c842f080410b47ad8f5a21043d882d710111eb63d6881705a61eda31bc6370c72352a476c8ed1453125424f848d145123b64768a350942239a476c493092e120c47647ad85aa0bac3d64db580c6019c0f04bff80960f92270c4d309c22ffa6d9c1ed077d) (ReplayFast.packedGroup 6 0x2f1c1838bca96232c441fb850d1f063e047be8db09f073df45d24f8182063df46398f7f9c3a37727bec1030c8a12fc7bdc74f1b0f1bac0914b1196222e0462f8d851b0e3cde15887829623040c287840b16222c4c54d8a670c8a080415884bf1e6e1cd27bcc4d709aa303a7bbc59d0b3611c41fa801908653dbe08382f51ede086a7bac03906de040413d870b1b861c5c37b82f50b26086a7b9c02101753dc617a8589072219727b7c0f90ded3db618f81689ed3041c7b44f6b8b9e00f410d4f698c9613027b3c4410bf218627b2c00b05e93d8e3b787769ec303e439349a3872e268a7afc18d01753d766e182b704f13d6e26b81229eb3008400980b69eaf006405b4f558026008405a4ddf89be19146ef42ed856e0bb27a9c2b1042d000e1b780029ea30b2416f89e69e9f1934717470f837602ea2fec5fd0e1e389204fc09f0d913d362d286249e97003c05e4f49925a0b4c4994f478b4a18727a2c6cb0be93d0e2d286209e830bac16b89e293fb0d2c4fe4d158bfe3452146c60301320a3279fc5fd084d3cf62d284329e77040479c8e5f0f2d3ce62df8f389bb3118c06c8dd89e73191c7904f378e9a1bfa79ac5e500d608f2799c5ff0ec13cc600c80b489231bdc37f86fb0e7a1b7c3ba84270156124430a4f2f88e2185a796c04f09fe0f7a795c04f07bd3ca629d87609e4f01841fb4f258bae0f72791c5d71e013c8633e84eb0cb53c6e2eb8f1a93370e444cd4f1f8072048a78ec64d0ce53c6e27e8bfe9e33046432883049e2f1a0432d40038006001413d8db905e93c5625480f69e27238416489e89e2301442ed83e49e1f16f431a86149e1b0dbc2fd8b8a8dbb1b7437d4f0b811a0a12784c0391e0f048c6e58de89e0b192c08384be9e07086c32d876f0df93c06022873e9dff04ec0b44efd80be08d23b4c4a908f90ed61da86890ed13bee106820b05793be6344869a86030c0408d864d06653bde01c82129deb175c6e44ef38c021872742c0c31d093bc60a681669ddf07e41e14eed8db637a22a2c1890a893bae06280c700513ba60bd81791dc301dc03880289b1305cc34483708aa31544112454f8a9e108c2428d889cff36d41604e6d873209d473f4e1581920afc1b18e15041a023473681fd01920b041e183a1051616942d78eeb07563b841f08ee904753bae01f805f1dca38da774c14b1d913b9e12e825118e12a36546825f04a6310a546cacd04aa2a32772c15300520be41a24ee385fa0dfa770c00f01750f86046820d07c13b7e04680ba9cdb07f41b083c31c2a02341d5807d017601241384e15819239b470a4edd85560a9459d4edb85560a945974ed996be0a8c6224d2198e20a8c5d14d1d9a4234743408db09a4319f43418d2086e705cc1c8868906e53b5e5cf820d0a9202540c1828b0b5e00a276ac1570a3535765ba878f1aba11646ca4113822e044c0f049db8c1e182c4ed4ed183fa3b42769c47f095938560fe80c9057e38545cf83a11da30d8c1e14e1586c61b1470a86c301920b040fe83c3095a11fc5c38ecf9cce052c18881689d9b003c00c80ba9d970eac1b181f29d930d8c0b24ec783ea15bc2c74ec582fa0782761c13502cd3b060468ebf8c020a221b9c71f06e508c6068823105813af6096813900513aee01f80b29d73130c28b4eb78d0e1a6a750cea103413ad60a783409d671d143af4eb18e3e05da757c1570a313ab617482e312813aae72d82c08a870f4c1e885429d5303541604ea79bf22e7c74d47a78f4e05b40b581391b6d1e9e03a807b1b6e1e9c0144ea5830607821adc35b1d3d3a8e37881a29d431bbc3914e9f84520b040ef83469d3b130c6e74e9b81aa0afa74cc1dd01ed3a5e02283de9d2b031407a4e938dde1cca748c0b11bfd39f60b98e7c9d1f05e40bd80289d1b06040f04e8b829a146273ec3911cf93a260be83808dc31b843bd4e8788463a16317846c9d0707bc0b64e818aba089273fc1731cfb1a241b94e7b8c020a1a73cc131025200a273bc4c31c5939d602583de9ce7077c0b24e71818611ba737c5490a8e130c2be4e6d80fa39ae0fb80f09ccf052c1a24e2b808e02d23cfc60b0ac205d434384230d3638ac29c46f18de21e7a5a4c2b1169139660ec81df02cd39162ac86110f531ea41124e3982fe151a718c5e507ed38ae396879c9c5307bc09a81c49c47032415f468b8d16089270fc14b02d138460b981a29c17023c05d4dfb834635941124df78ed601fa6e8c0c900fd14de34385369b67077c0b647a98d361df43ae470f8e1e1bca3d3c12d02d11dae02d805d03c11b6636886d88ecb074c3b547578d0e1d5a392c7250ec91e961078e388f4738c411c47a18416399a0cfc1e7033d1e6672b8e448f2f00bc70547938b9a377a3c8c2d91cb11e3e2248e2a8f171164714416f85d205ba3c1c2011c3d1d8e1e28e228eb30ac470847138bfa1c4a3abc5811bf51cd601c8dd08433080410c4589807637da085c32502150bc610382f0842708041094277840a09da13dc20504f509e6102827888570f2421542258afe1622101c2030449089e1018226884f0f2421342158402085210dc20104350bd610382f487670ecc6d943bf87660efa1ecc3c507b112fe1e584be897b0f2c25e45358b0214d229cc5810a7111b62c1846c8e4b1cd439241d38ec6074a377c7630ddd1d1e3b187468e5b)) (q (ReplayFast.packedGroup 6 0x4402780450206041c53881050b9a1914268802b0287050c10d4105855a0a6453a8acf14dd01660c7864514e613440228051009e00ac02c810314da173408281438dfa1dbc32d867d150104162e6814280b329cc0c781050c8a13440228051009e00ac007805914da29ec10085cd010a05dc37b814282ef16942fb83cb0e921bd436484bf0a1a0fbc53c41439bba086c54182990c0229ba02cca73031e1694322804500a201640a181770e921e1c79c8a9a8287063c151878280b30dc40c985cd00a2011402c81430bee191426883cb0e9e1bcc25f83eb001e169428683f7008a2be43008aad05321e0a1b8c02b09a2361a0c9c5a50c8a13440158f7b02ef13440228051001e064c25f41438402081454e86011511016608285ad0b4a0114028802b0026003c25c85c51efa01640a18201152a2a245458a8f08920dd41828dcf032621320a1c5c50bee19141e5814302ee1bd2111c2b10e6905de01581050b4a1914268804500a2003c1e58749097e14341fb81770d920fbc7bf8a9282ef02141f58af280b300ac2e28f7d0bee191426883cb040a0a7c0bb80590de905de14f82050dee1cd40bb4059810608146e18b8b00b209e2082c5f70c8a13440228051009e00ac00783cb0bfe180c22382ef020a29b454e8a890206171414f820501063df42148b8b04f205dc02c86f482ef0144022804f14da050e268802b01831b94091405987961d2436484c1097e050c060822307de05dc3908058820b111c177802b009e011426886030bfe17dc32283cb040217341dc84910206041437b86fd149629245418a6f1b861bd43b782b10f261d645c5865d0cb618b434486750eda1c841b84447808a013c22383b9020e040c53843b989a21734007802b008a19142ff860309221bf43b7865d040217dc1e586f70dea1d242d284c1097e1604286868707ee12f41dc850f15590ee633c820101061d6436483b90c5a050c060822307de1b5435844bd956a2be404183ef0d9112466ee821b05322ad2223c00f0056013c028804509a2180c2ff85a50bee19141e58a6d153a2a2454581030b8a0a7c1028083085209e415a8193097e1d3c3a5871b001a16641798223067208f454341938a1a143c0c944298b4a17dc1e5870d0e121d343688767097e14341f7819283a70bd46dc8f0683270fdc549418f808a00ac0278a850206014454f8a7309a2063c7bf8b14831f01142148aff00a22a7c100804f150a040c5268a4f14e6134406f802b00220f2c25c85ff086a14c42238dc30e9213047b484bd0b2e164c563861515c2151463a8ab701062e2c13c86c90182050c58986d90dfe386c0928193031e074c3918648888f29cc0228051153e013c542810301be00ac37b86e509a204940cc8b0f0c123732214c045009e2a140288a9f14e6134406f802b09222c542148b0f1bb22c4a214c085020606642238533024a1b9439e87490852165c2604dd98206182470e86d88c9319243258370892301140288a9f00560ac42e48dd91bba112437b86fb09221cf43ba82571605376615886df0dfe373636c8b12892302142fc849098eb0ac414c8b15156e18045674615855a18525fccdcd1bb92c461f98a9294f30fdc53c45458c0229fc2a2828a959f0dd41454a7f8d562952539c0df07b929960cb8dd2945f14cc5174a558c021892424c6010c41182614c86090c022ada36cc5c3043518560cb8dcd0435182615686250d562b822f6c6030869037e025804500a2013c01580110bae174c1ed821909ae037a12bc5f908920fb412b8dd90c29095e04284490155037e7bc80df09aa2a1206fc59d0b76095c06f84d517ee10cc2068bef08e2107c5fe44278aea05fc2be40df81be135460840df81be13545d640df889217e404282590562085c37b86ff0df61cf436f877507da10a406f80ab015a185430c84630a62154c06c818d0c621a34258857b17f1095e26a8b28843300ac0088b110432108412b43ed810a17e421342578b3a16ec5418a6d150a295415886451bba1bdc37f86fd0e921b7c3b7865d0cb61e4c346868f0cfe29d453f8a73060e29c47b48531086a15ec53d818d010a112405642198b3a16ec2cd802b0022003c08182570c8a2b3c10c8a9d14ae0fb43a4878718e90fb61e584bf0982143429883f7086a2a4c54a85df010a17e4224884907da1b6210cc64502060f2c1008f8114d2086425f84c10a1a14c41fb843514be29842ef85f90a661664532876f0dce19746e9868d1bd90866100874f0e961d24380878704321cd432e865b0bda18242cc4f818c8a3e043a787490e021e1c10c85f30cb53e067c08645020612fc28683f70a1e2be27c0c6451bba1bf43b78f20959f16ec3228acf0f1a3c82567c103159d3df66ef81970f1a386c6e94f078bf60a7c5c54c758c8a3c82567ce1b0f2d1bae375879684af16ec015825714d6040c59f82591e0d095e08185bb0056095c63a8b1504b23c1c63a4257820616742dd802b0022108454f82b11bba1bdc37f86fb0e92386c3ba8125031a06645878257158e3da429884350af62bfc34685f90892186212bc103153e377437f8e1b024a065c5708307159e095c54f82b104e224da213c449084d2c462dd859b0056003c5888c0d181e2eac5928f7d0a1a0fdc2878bec9efb19146ee86f70dfa1d243b784bf0cb61e4c083868117b6) (q (ReplayFast.packedGroup 6 0x2e0a7e2c2eb11653f0e1b082708dc7330c55a84191959038637180e09f830d9413843bf83ca0e5c1df4f9581e23e540794edd895a03d23a9c7530e6124fe7cc8f7b127d374e6e98ab49c0b05d47518eb695f3381457c83fd15dd381620b840b1aa9374e65a840d1985073e20b8d2a834f1afc48541a5834a073c0d34d658aba2b1c6b281a6925b3c34496893f117e0b3c4c643f98f223b7449f8dd3117d0aee1fc8e0505753efe1ba83329f7b0b8417188d89f770b8417188e080f3060403c4faf807e3ebc01f8e810575092612e824918393ee64fb82c911e53ede45382e313053ed618783449ea33d4417082e30596231a7d9c06704753e8e6388fa315393e9e1d0828a9f3f3e7c7d34fb193f20b2447a4f8f81163e3a7cdc08f016d31967d88c5a967b316c59e844318c93e467cd8d2107fe3e447d8c2ab16653e6e59a82ab18c13c367cd82e305960b7444b47919e1a1e4417082e311313ebe06680b69f5b31a41558b389e433c8420e840f15213c867908c569f333e6417082cb05ba251a7d5c40d16692f26690842117913e667cc8967058e254a7d4c06b04712a1e543824d15353e8e20c8c5a9eff3e8c7bf8295185a10346144fa7985e0a4c59e4f7d819a3df27d2c3ab01713e8e54e8fa1852a2a227cfc2ab052a2cb27cecc69052a30aa7cdcf9b114a0b144664f9b85920b6c4a94f519ea2237c16388cc9f330b6416289e69e1b3c343c888a49f2f12c42034f9583fe12b27c9c52f13a53cc60078f309f2331c463083ff18b506ee0dd80b89f1f06bc059492d925a0b4417488aa9f1b14bc45e492d912a0b5c4964a939f1a2a441fe8a929f1b102c20b8c529f17057428c4f89811606bc05d4f7f98e23dfc54e4f878a5e26aa7c2c51f13913e0e16a89889f030ff462f4f7f881a31827bec08d05753ab675688c09ef73dec16a82e712593dee49982d1130d3de62f9893e9edf077c0784f6785d623027adc2d7131d3d4e7a982d705aa22c27a9c98705d622aa7a6c1c101713ce609d83369e43105c54b4f0d85be0b6c4b34f07882e2a3a76ecedd11620b9c44a4edd85d20bac4994ecf882e316a764c0c905753b0e3af87810c753ace2218d969d0f31340758a8e98ab0b4c4c64b37966e31542248b32966f11642208b369d03023405b4e7f83aa07740784e5f87023a240c280ba9c632a7470ec0eb1c1f00fc05b4e0d80c20fd2703c64702020bd26f6cded05520a9c59e4ded96620aac6284ddd92d60e6447c4dd983e203c2179c10105e5374e17289ac9b9b37341548291197937366a08295193d37063258f6e97f300d45fc4d89806a3dfa2fec3c90bf91b3e01d86ce9b0f17147be4d219dba348263ac3591d9d317601a8f52892300dc24842238402088a5c5c5c71ecd2c4614e8f0c95eb07e47644af381a239fa061c0c31d0d29e614f8a788287052c0a14acf87223622563c1e71d011e2e1e2878a8e270814389473584021cd23b4c0cb0ed12b16105820d19760adc6414ab985420a3c6504aa783aa077407a4a9f85420a3c64f4a8d951a0b1c54ac2cd0fa12a363ec82c50fd12a2e0258e0a94ff18d449f4a7b951a094412e8a9a94f3020c2fd827894e714ec21a4a6f811a022415f446f844a3acc2374a6d8042004c07681b9016929960fa858e949f07bc7614a4d80d20fca524c1db03ae0712517c06503c1096e12d8a8c88d702fc247846a880f29345178a49081a101a517ca4d145e2b9c2028aec949b293c5248a4d080d293e5178ae2949b292420f8d50880f101c6b14a4988262922525c3ff08223172113c5e1044d292620c84011af9101e20f84071aa528be5178b0107fe2bd2517c41107f62bda426c0cb03c114f604b853d08691db6046828a8ecf07dc7278ea51dc11d6633586848aa307ac247855085e7191c179474d8e9212fa39dc64d099d1c86131807e8e37175c27e83e48e1b080439a8e0f0e251bce6e58f1e8dd306ec71546d984c6010c05e46d5807e02346f746d39c361b460818f5a8d9f137424846b1857e08f233cc2651c6d19d62d6859f0c49196e1028291056e1c4a324c08d0511136626c843f145d18b63478a388c2b00d42e182a304aa085a304c5c3042d17de300828a8b03004414545458d9e1cda299c59b1e9912f62e98dc88923110c1ec44478b5a133a214cd870e7501460288dc087df048c1f6ce5f0cb90ee609f81c686e308bc2dc435f87a6381a14cc06107e506660c483808327082c104826a831f01ac7184177874e0dfa0a1c35f068d041608086470246016670682f4809f04140c78a7300b20144022804f14da040c32284d10022003c0a18a9d02ee1d3436984c1097e14c42868435152a0fb428784631621050e0a181778f1a0144022804f14da191454d85bf1e41050e0288045009e29b4081864509a2037c0158e1b0e9a29946e984c1151e06340cc853115321aac30e86c10af104165398105028605dc268802b1efd05de0bb802b020a063c2e68a7309a2050c30a80590c8a037c02280110326173437f878d0cba1a343128491159e2b7a0c9c4d10dd105de0158105031e29cc0a1805901be011402780110f060ac414c85cd09a2185432284b90a0e1ba437f87190f1a197434681770c4a0bd4248836d051505de55c8ac514fe2a9a0a1c18f0b9a191453984d1008a013c01582a30285041602c818f14e6) (ReplayFast.packedGroup 6 0x3102515c04313e510f656e8a4a887310e421e844d1ac110e65bc8439171d28a65148d510812358a514c41507fa35f2241ca351452120c2458a2a9caf05740f04c0587fa10542078d7c8f331e6472b84e909a6301251aca29090628d24f6c2cd13d928ee1fd84111a65120e5148493090628ea80cc5d31e012a1e26f8b7293e7175405e4959859a0b9c4f94259869a2562127ca87049e09641228c8693cb279416682e713e93cfe27a8f1095632ac44b2497b9d1625ea761cec304492d264a0852f12790a7e14f829b16910a7e59c829f185524be4998941069a24ba6d3cf6f1be9306e0fb8f6f02cd290e0f681e711f117ce2f985f114852a8e0438f3e9543135c2728da69533311c2218c4a950f2a8454c82471615093e636824f1835092e1258aa3150d25364a6896105aa25da80bc6db04253eb61a8834f13213de60fb8166867b0cdc19e83349ee7171c2e08c709613170c2e485cf1ae929f65848a7714fa136c5424b099ee613cc26e8b089ee72bc426f8ae89a1f004c7b94ca98c8a19724a5c2c712952b766848a0d09260b1c6874a218a4e14b443049e594420b444f24ab192fe0b544a8497d9fe2285c07b884d200125ee4be85270a5e25ea3eec7dd093e1f7a489c91315562acc2088ab0922732a420f89128827104c56e8ad108222b5a209c413083e106469244139a52104c69f4a238ca2288a5cbc0eb0c7d27067d682a5172e0a8c7d649b393663de44e04dfb841208740144d5d983a10442028d04922b044c264437186e224241c389149417005401180ba940f0c6c137492b843e1882493ca6716ee10045c04913882632aa1b8c3930712267a17dc3571fda055c7e482fb06e11bc6378838b072e244a378ca070712249a08cc1190a111a6e378869a8e4b2b1c3928e7c922f24ac1c58397122d24ae49583891415026e0ed81df013636da5bac1eb1bf51e3e5ba8d5d0f1e116c22b8d609bf7028c2ad8dfaa02b182c77c4d0d9a1a39f271cc5651c71404e6e4900a9e833d0450d82d313e5232646c88ef05aa2322808c27104d601d411e40e181c20892511c119099901e60c2807893ff07fc06584a701e9246e48d89ff0722288a807cd410c6a34fa806c44317d111e60658478a017402c20a842115a1402e694841715b93dbe0eb8f6ea01320cc24188309fe3075c7f847f98c9e1fe2803d005200e21fa802c52f2009401e2918872a00b149c4364d6583ce3592801c08b01120782800c06507e93e7e2f989669f0b022c7c24f7f9f3e2a726e9cf7f051e0a946e94fff81e2032449f497d9302148c4be4f8b9c1a3e2a50fc09503c1286650c85270a3e287250cca1f0a5a28627facdb71fea00a27fec30f07053fee1528ca291b7149446d4ff9835202ea7f7ce6303be37d274cc5b50999285e0ea8e988ff31fe42844a0d942e124c2458a0c942f285c2418a0e9cdb20f4418848510652a7e54f8c4d052230aa708c1d71fdd1c8e2ae8e6d1ff21c8c15586ef1c213fe61cc8e6d1a1b343477c48cf9ff2233c16f89e89ff30b2416388e0876b0ed43ad4ff7852a2d2a7c8cf9105463f1a7ebc0490c353b6e14a8c249db33b6c76c4fb7860e0c3c13849638a4a258a4eacfb71fad22d6360893c8943128445a401d803a0fd24e2c9c513aa14a44e449c58a5a27127fac12b02c93d86105820904d1271629789c4873b3d841ce4ff39c0602f402180f29fe3077c07b4fef83be03d27f0cfe1135d3fb6105820f06853a86567839102e63a8217fc2ff06fd3fae484839713b1300e60184d317d137f66db8dfc9fd304ec0b541558a2e144c0aa83f49fcf0f4c1e785128ff3083c1e986510b711fde3fb87f90b713f9629789d69fc70d647334f85836202ea17dc2fb0689273e4a085271271272e4e589d50a46273a4e5c52f0a4e272a4e1c9c30a4e3e124e1c9c30a5a273a7bcc48313713ab62f78f7894f73ab44eb425b84b629ea7f0c8c105a6263a7cec52711713d267a488bc997b32f47ce4fdd9fba0b244f248b5891622d27e8c0910511292e7e88a4b051e32ea65ec2a519793f7e34381750d321bc637881a0997b32f41478c689a133f7c1628d089fbf279416c89509a1f278416c89489a130b1c4b24c8399060b6416289e8990725541638968954709541208aa2983b345c68783ff1a11306660c8c670482320a60cc255049a3062125c25f0496094c60e4f9f851e2ad25a6cb4d1f3d3f7646e88cb858e232a2b5c56b1c713d264d582d3131526fe45a88b3090a22f24c3c375050d231e4df8489136d22ae4c38f4911560b6416288c6915722c416688aa9e93261c44a8897058e22624c3cf4905b60b9416789869e933d2416f82c9128d3f6e17b8dda995332ec20c8ca89727156c0518b929c9b39341124fd9845209aa7dbcead05ba3eda7ebc98305b623ca7eac2cb05c6233a525ca4b18cd3f4e35b86229367123424a89b29fa3292c1478cb199620ffc6544c5784520d5c1354a4b9496315a7bdc52f136d2a5e62c825315d91a2e345825f04aa2a5a708c1e7071a3842345cc6704a62c021d9c68b07653156655828f18b126367a88f53117e31544d6493f927e3e647bd89ad059a2632776ceed00dd2d7e2068cb496b710246aa47b78f6e2d7c5ab844116b53f3e2738fcd88821d8a7e5c40b1aa53f260ab8346968f29645a3840d16953f1e5d18b7907fe)))) (q (q (ReplayFast.packedGroup 6 0x3610c84530892116c04f85a5009e003427a8ce919e2088c1ed400d813e16942248057001a339c1e58cdd0447088c6df43cb8816013a006c04f013e16742d282190892116c006873f001e102c04183f508e233a427e8cec8107337c27e8ce2801b013c081809f0432134401984490c8a36241e58051186a30cc3018c21040a020c00643cb8b3a1694028873f186a088e007847107e9015e10c84d108a633bc0818d8900a230da006c3cb00ae143c006874f097d013e10c845b013e167411184f509fa3c0455f804f0e7d088e7808ac0813f086422d809f04463c042198ac109ea2afa219c22304322af427a845b0892114c6728ce7086611c42058cdc957b116c224845304463394674843308e20f6a111c09f08a6112422d822319d233c42198f0108e22b041edc40b19bd088e10c810309a2114c02882231b1230da111c21909fa014404f873f009e102c22482231e6e33b48238ce2844730d48238c32813f114c22485d7013e33b467a8cff1eee416204fc21908a6112422d809f19ca088c27a8cfb08120542111cce719ee3ddc67e415199d23ddc66f409f879a08641ed85a302a200a402985db09a2114c224809f186a30dc7bb8f24813f040c1e580330402088c5fc809f0ded054610c85d70bb6166c26880330892116c55e815119ce30d467584c199da060e32282b10cfa17320a8c01b01f6047421a8531030605441fb8f25098233fc82cc40919c53c9661d84091865130611186f70e92130467b8cfd8812337255ec4f5098e10d467442198432004c1ef421999fa2af482c806d1e220474303809d07ba3c941ef8219084233da55ed05d20b641642248abd084233aa82ed05908b6108467d4cfda0b6112422d84eb09ae417467e8abd1e4a33b267ecf2519f941767928cf8a0b7167c1ee4ce599e233945398ceea0b3112422d80de957b14ec26640df87ba3a5c1ef859d15822af400880df14e62afa82bc229058141561b58eee8e0b0a7430c87051c49414e0b98391034538162ab8e0494f30adc53c50518baa09c2827c50b14e6142281bc0111b894086020902096eb126c5ba5029874236861b083c296df076c0e14a65850a287e0488a1e946320c4417802893db27b422684591b4127b66ba84531ac527862ff843492db34a469284051a451b762d885a30c4916de2db895d13c20b4450845b796de27b44b64519a06e0cba27cca650a3206f40fa902900ee13e42db4519a05229942b781f500ee16dc7f386c50d821af435b904f0a3238440e08a31041e40dc19a45198c463a5c7f385170a32018436e81e1109a031407180c90862070c56e90511f0726947c189b8a0a3188c5a683a50509413e2db8fe700ee082482781db1d1e018428c504f83ea29942db8fe7041228c40e1831b1d3303d46d8c1df02d128c607180af03621dac74846dd822e3a6474744f9835a384428b810f0b6a13e2087cfe70a2e07840878eea8b83171c2e085cb1b6102a601a821b0dba02a22dbc07703ea299436286c11462038c05781b103c201f40a3814b209e16dc160893ea09f405c49f504d8b62168c30e4e958b5e168430e4a338b360fda518c1f5205228c44ff8e95086128c63608a650d6e188c2b78e970d7a2b74516851f0a5a28ca516ca2d0a4e28c2825ceaf18f63f221a0c2f90681412674781c28157037405540ad8066065c056504788e210ca601cc0309d2135c6b550458bf61862387c0470e1d410e24c82249753040c26f84c18c8a130201ec03d00762ea20c1c1830235410663d80d517413db61948f6ca06b13f47924187830e40d2812c03f20493a8e7518698a07f07f41e1503d83fe163a81dc5d10c4940e60c4837ea06f168c2da8672a0570f442e8902aa06b060c014503386d205aa818c1890a9140be065847ca05b025c21a502b8bfe16e2814c56514c938ee0de8e2a89f313e471d5027847e0852812c08f0051408e044808f08f540860878028a03f01c46fa43b38d22171430941ed83da0eca390c04300be1c822f6c0990bd9407625480c905822e860358ba09e0707ec2c74ca59b6a08f2604cca5195610345554ba18bca0fd22e6c5cd1e0510fe6048be9087e2fd25c8c019019a136611d82c0827b2e445d08b7b09b22e6a097c12f027a396a753c4b71d4d3d062e585890c8e0fb244bc89712a62294169896691933d044644897a03a0bac16a8896a03b251c16b8898a037063c160417b826204a472d81e102f639e280bcefb0052396c02f82c098fb09041288c7c8e77142c39d85049f7b01941f94fa9829605927b9c0391bd223be6e5811e860316cc2da83010051236646c8f7305d60b7c4e348d991de2362479c8f305be275a477c8ef05c222da7b9c9a71f7a286a7a3c9af1f76289200ec5ab003939c628f88649abb0cb432783049563166c7a3497780fe016c030847c8f0b018403f472d92f217bc4bb412781ba0a8c80b806e8243049c00281208c5317e41528f0e88db108c314860b0aaa1a1c31d87850e5a1d1c29c81d108d9246e081810119a51bc6378891a93cb27945584c1d9b6e1d9a1fdcc1d1aba342c1fd8d109bbf255416a89689b0f17146ef4d7d8066361a6a8c5cf1ee518be3178e7098bb172462e4c7b8bca3ea2620ce111dfd2dc635586a7066d2dbe17382d512912b765b884398872112c229843b16dd28d663d8d19048e) (q (ReplayFast.packedGroup 6 0x27dc16289d6821f31e400e82dd05a2263a00ec42f18f2088c217801d021e129c297897f12a20b2c49e410f803a032c0fb8061079e03d408783f708f61b2c2d585a501961d2c21a422392aa260c1658940821f00742178c3500c20f3c087822312ce12542db422383ee032c0a680f520061b1403b87dd0f51043e0a681f7003a032c07a842f00ee31e403083cf200638b408980290fbe1f843ea85ef158900762178c3500ee31e463d8061079e007414c83f50b36088c0738eeb07ce043c60e852d1c5a13144b0410f8532088c00e81dd029a01dc0fb810f06c605a21f3c077017a306471684c507c631d2111c06107ea10bc61a8c7918f6088c3b3843707ce14bc51282d113d10f9e2cd807707cd1d9e3628c38886f166c03b89e507cf02f41b182488447018414c801d085e30d463c83e7079e088c362807703ee053471681130052400c76e422392ce251c60e895f044618ac246862f0e861dfc31d852f13ca1adc4b5860b0b6d10be61a8c790fb212ac3618c7d00c21f6425483f50b4a0a640a6801d1cd23c0425580eb01ce30d403b81f718f231ec1e784370d6a329c3b38e8f085e15e43c78a0f105f14bc50944378b4a12ac51584371a1226aa21bc4a901d6090446e82490a5e284c221843711b51f6661a81f718f60f3c31f86c30d82323406582ed01ea023c7998e3f0e9620ec41787d909263062646c6c10d8630d463c8c7b18fa283431f8a2b183131f64b2852f12d130d661a86c118f60eec61c4c35877631f461a83bb1a120b344c54c7d877631e463e82d9059a14bc4c74c8987163be263ecc790a5e320c4a04c1d9bbe260a5a0c0cb095203d2595c14d1dfd1ea601481131c591d2e03b8c1c8beb262449a82d1137113f62ae81e70f5110de07380ef02ba1d9c6538097086d092627e82490be9090659582410e952cae5a08255165531e635d86bf127d31d620788dc98771f7c3ea82d50fb130e660b893e986f0b7c4b2494f8a4a253a365c03f0042008c3654c359a1224f2610c64d0669305e72a83f894f70ae474685f693ab275453d48938726224a60ac5b91827180415f4bf985b60b7c4b448e191c2229c16c88c09787180471146179d52185c15e46cb80c20f3c01490250d952c2632684cc95832c246a88c5b0b7a316255fc1d9057d2af65378eba94f307bc0bd816891e73d1c4798fbb1ecd286e31b900e89c72fac2718be493db0c9c34249e78a623da24f1c9ed174627b44f18b9492b3112c4ac49e393da112c5bb424d93c6093412a8c1e93c731c41208c8892b310ec6af48df92b2278c1688a1a88db180423648dd91ba30541268c5891bb09541208c7e91b7236c12a82411901236e631824d182d1d2e1268b3a859f236c46e416f82de1d2c16782cd11bd1d2e46682e513cd1c4617c8dda8e0f29bc05b4703875607ca365c08908f517d627e8c13049a310a2f0c63f0bbf1ad43124599926a269417288b289fb095463e41918c9a40aa07fc19101fe049207ec0fd1e3d13061b78f6504f511b62fb828701220b02219c5ff12550f6e1aa81f918ea3bba176c0cb095211ea14fc48708d9089e300876c844717bc7cf420382963eca0a8c385054237b206fc1f91f51003600684590892333c22d8cd508a6334406f81510032088c1138ccd013232342068abb02c6331c14f820318f1089e2c681d708e20fcc1fa84af095a16940f8842f1d721ad42be4223801a11642248ccf02a2026464680df05da2aec1118c7900aa089a111c00d08b2037c1768abb0892333c2298cd10432088a176c44908b2003466780df08a63344176829f18f10bb606f800d08b211246678151012e024c0f0815d198e02641018c8c8447103466641838bb202f20a8c00d08b20f6c63c80df08a633442248ccf02a22aec02a840d044e33347978c8c82a3003422c83db18f2112466780df08a6334411186151862060c1338cc704063234301861708e60542101c24d0c6a0aac2f085bd14f20adc38387030d961c4410185f5069a0bb2111c0df08b2114c0068cd10892333c37b8dc314f2323479782228307037c006845907b631e412686350892333c1e8845319a208240218433005201fc0a381828867003422c8c790892333c029805b044e32343018150844f093453c82b70e0e1c0c113418387a2039c3b385ed0862060c64684710ed20adc4a943db81be112422c800d199e114c14f8cd0879707840b18344853f0864111c409199908662388ba0830717b474d843082a30b0414440df88b2003466b409f812611cc21840838a1e333202bc4d519b1003622d8449001a020c04f840b00ad027e06f8bc709fe33ea041c40900af0034229844908b6015c041804f19e23cb45e14083977e3cb466f405799d23cb45e0404f9eee11c439f800f00223cf41fa400d88a611240068011009e015c39f8ce119e63ddc675405788b611242298219001a0044027805709a200cc04e80510e7e175c0a8809901063ddc67a8c37053e027a041c4d10106060c61941518066130461a409f8cfa19142e640578e7e015c27a8cdd19de3ddc673405782a233c2027c04f00a2027a027c0570432013c27a82b108121e0c67b409f80ae171410c804f09ea0f1c00684d1089230e461a81030c8a143c04c84bf18421d2c10285fb0b32177c61d40578432013c27e840919fd013e22d840919f5) (ReplayFast.packedGroup 6 0x11741e780bf002e030c09e87691081030e41e81e71062158400f880907a20f4c4198e6d044a1d6c3ae87430dda1df40618e85107240c440f9053089220ea00bc0bf107a079c4188561031a1a3401283cd002e0f441e987b1016a126c3c782250af21d7481886ed0e82207a09ec0bf107a079c4188561031a1a3400f8809079a0f3c1e883d30c56182c24c90431d861d743be883b103e40c42bc8d8307fe35c205fc01f10120f3c1e883d3017e0e4440f9031053e20cc0b9884105ae04f43d8429f907220c42b0801f1012118c21187570eaa1d1480480c2817f20c405f86c1108105ce1e783d1094a11da05fc01f10120f3c1e882d70f6202fc419813d894e11e205fc01f1012182c315856107a20f4c3cf8487107240c440f90150f3a1e6c3a387810c5e102431d401f817e04f414f8e150f86211c0b9884107ae007c40f88310ac2182c68682731c45007e1eb829f017e04f470a884702e621043c288330f86009c00f8025002e0f441e99031076e20e21ebc0bf027a0a7c70a88470f860e643f543b78f3e28c214fc0bf1c2a1adc46d41eb906220cc1e683cf07a20f4c1eb4173817e38540b9413d817e385409e81738d82236a09ec13d017e38543f58785106616842d7884102e620c4310860f07a215ac41c87eb1062108c2438d8d1a760f341e88d61079e35ec1538b8f01d6100457e4173817e3854420813d0b4216bc423861f017e38543c288330fd618341e683cf07a20f4c0b9838f103e40c441c883108460a7c6bd83ff1ac105ce05f80250b5e0f4469d81730516388a0b9c785017e38544198027003e009400b83d107a640c44178838827b00942d7813d074a0a2a09ece23017f07ac05f813c828b02cc5a6413d8d860fa476587cd05c61ef205fc1eb027a118405f414186ba399a05fc3e903c61e142d985a10b5e16a41e783d308ce1fbc4008583017e11ac1ad87e5076e1b143fb848f158e1d6c0b986d70282051428d87f282e70f441e9817502e61fd481887e688d70fa423387d305d21b0c3fe44678d860fa42a5878505c602841e883d310be2214233839908d621e481886c5105621ec34484fd052a1c92235c1e302ea068c376875d0aa21b1443d446789122152230c6b903d504f60f5813d07d31afc3dc86c50f6a14947f387b2827b07ac1f4813d08bf0f341e9813f0a0904f62a186b90d7e16cc2d08673004a16bc1e6801707a20f4c05b86250cd21e3c428885910ae1fb42a986551b5e0aac09e43e983d6009400b80b507d111762d085af0c490fa61e683d107d211742d085af0d72189222ec78f0d8621521f4c3e90c6216842d78621079a0f443c786b910b10fa631885a10b5e0f341e8868d0c3e1e3c17187ec83d707ac41e86c111c90f5e1eb8d4f07d2145441b41eb8f621e144198831091216cc2d083cd079e0f441e981eb0a9e152c23088392062207c22e845f108e1a24112875d0dda1df4235846708de210c3a087c30ad220d433986550d2a11046ab47418146414a237c6bb11c911ae2a7854b0f621e144198831091207ac05f846f1fce0fa441b445f8d6a239222ec7b10f0a20cc41884890a9e152c05f81eb0e82117422f822501c21d6c3a1840108d511763c288330f6220c424481eb0a9e152c3a08461107216141e683d1013a028c3e18569106a1174303894688bb0f5c22e44618a9e152c3d881eb0f0a20cc4188489084623a4303874108c202943f547418e821d7c11248e98f0a20c42c283cd07a223a44a3c4af15b923a60128017016d153e2c28785106612bc3d888310912009400b83d10a9e20e42a187c3016a2e4a472c8410f620b8c3f548dd8aca150a46dc83d0a463f9c41b483b87223be2417c42314611e161e783d10b6d14560a685148e970f4c294851f1c5a21b22a1c17f0a8519a61e683d10f1e212a2dbc0d508fd10de221884a803b19a435d83cf003a16dc06487670e96395421b8b868b6f16dc33487850fbb1b2c45a47858b6e19a436187850d821f723f0cfbf066d1f7629787d9986e228a3c2cbf9114d1b2e29789408b6f007436587d90cd22e842db87850d761b04361821104aa1f723efc1ef1d891f763ee810f1a423e3447047dd85b60b947c389ae8f0b007433487d9174216dc3658061021e18fc361807f0e42086425286bb008a1e1459b8b3c8fb31b2c00e86690fab3aa472a87a98c7e1b04257474b857a410415f46cb8cd20cf619e83cb8d6a14ca19ec01d0ece383475480d51d362e1c30081570e960a2c19e837506ee0f2a2dbcea9170e3a6c06a8767079e00fc365433d803a383474d8ea9170e1d9c06a8efb0e96055c51583cf0f52058428b85b706791ea63008fdb05151e163c287a90a5e23a23d4c2e5105d1e1647282e5141d1dfe3bf89810a5a25d23bfc52f0a5225e23b3c18f1d520a623a5c3cf00221b2e21b87848cd300741e786691d52035474d818f170e10dc1fc83cf003a19a475480d5031e2e1c74d843706b23f6c3628ea68cd3007403083f51742169416082bd019a03241fc83631f4e3bba21bc157086e373a2dbc64d0ba2305221bc1f700ee07840898095202d10be3348684803b00741f3c92d0d8622aa087c4a90c7d007663d842f003a0f9c0878c390d8a262c16e89f487cf10bc63d8c39003a0b14168842f0d8a274c087c52f021d088e1ae8e48821f00742178c79021e))) (q (ReplayFast.packedGroup 6 0x15cc2b685670a121f244368869109e04740f381750872393200fc025002e007c177802782760d8c1964025909e00943e4808310e604fc43a839703ca134400f854b07a20f4c01388692062158c412886d0d12118442d84851c8a1fca013c39703ca0bbc01383bf06921a047ef811d0659009e0ba839703ca0f341e887330e621bbc3be802703463adc0808d89153104fe041856d200d020e01287c9003e152c1e783d10cf600f400b813f10ea15b42b3886d10d2213c041885b033e1ecc065847e827f0bbc1cb83cd07a619ac284832f023a0d240138e93077d00f61dd867b07d100962b7813f200d007e0128fe7007a0e2c3e4801f0ade401c09f801f88de21d400f84270d7e005c1ca87f2884f2884439401f90c211bc43a85b30b420f341e9801f10e619cc32a8d4709a634b200fc6bd03de11bc213801e88df15cc43081330d6e21b42958873079a0f4c3338798871700f4012845d071611bc23c87c50ae6216223cc03d004a11741c5846f08f21f2c18985250f9d11e6012803d08ba0e2c23784790d1a134409a848f1c8619ac42b447988de1f142a581ef0ad204d44288e4303861a1c329817d0d322084758879488df214c28e884a8717009401e845d07a20f4c0d0848708de134428e85210aea21fc44090310d7e0e2c413446f890e009401e845d034211e4247848910ce11bc4324489804a00f422e81a108f2121c2478491110e04d40f781c303b605f40b4848910591246012803d08ba11e409fc13f0cd6390a247c52510c6220409a81ef0386076c0be8169104e12261b1838b8716005a243c025007a117423c85730e960f5a23cc7cb0a3a14943e383130f9d117635b845d08f2147c43344798a4e11e442b87c503f60da40998b6f1c6511e622e85b30b420f341e984790f9e219433981330f3111e622e81a10a3e11be35f8017072a1fc2234c3cf07a20f4c234445d8ade1172234cd910a1e35ea22ec3130a4e1f3a189c3cd07a619ac14f403d807a149c23441a18626117422181a088d300f47f384692009067e2b3886902ea152c051849b033e04743378e4288d311a443a856d144111a61e683cf07a21a3442786c110de3a5430585ef1aea3acc7e343b781460f341e78b6307fa2d8201ecfe7007a0edc211c6bd10e50ede01e8423076e1b1400b83930a3e1fc221bcf6f02d90ede211803d004a15b41db8056884700f4012831308ba0684221842310ae19ac2b1856d079a0f4c284811d00ae21440ba88590d0e152c0f2869b05561fb2211c1a1084610dc189442387a6108a01ecfe7004a0f4c01e846b08d20c4c22e81a10886212c211c42309a6139c6658bd70632351a234c18d07a20f4c23788650d7e005c1c48469104511be0c683d107a6147443f86bf002e0e24234882688d71d2c4304469a06215da211c3cd07a6135c2748d26807b3f9c2a583d107a600f4211886d10d2079c8188567104a21d43448acf07223a8438f811d0f2a390c3298698884700f401285230845119e6ad850f1a9d06861e683cf07a60682211c3cd079e0f441e988772062159c413885311020e44189845d08860686693850f1a4500f67f38025007a108c43f886d10ba1e1440986bf002e068422e846705aa21ea233c3cf0ed21ed4051885283430f341e9839703422202211c03d1fce108c291885b08c31e1440783d108c21ecc17682d510dd11863c282d3101d11761e783d316c6143c5b344238a460fa600b86bf10e50ede1cb88870cd604ec1b48336807b14c40c68fe7004a152c2bc808310fe21b4429803d0d7e005a01ec423062616cc2d085af0b5200f2189c3cf07a20f4c697850f1a6d020e1e683d30106068442b4083890a108c0f38175044a1d6c3a883130e86020a189c3cd07a621cc0d0c665053d020e29c85350d5e143c23440578d8a005a01ec3930fed009e1e883d31ca2009c412903110d1009e0f28175034100163c380050e9900960128057007a04ec1888fe710c2009c1e783d107a6149c1fe8cdb186633745a88ce30b9e19147328490804f0f341e783d30106334a012c03d1c86009419980570fe20d8c1b2801705b21f6a012ce4300ae00942d78027074e0a2c1db4027860e16cc01383d107a60c4c1e783d31daa052c430816903f60f5e2918862876f0c1c5b88b4d0fe10c4e1829031074a15ea01ec05706520c7c18983cd07a60edc01e850f07ae30c45a78bbd198e00d448d86d10dca1d2425f859304a23c221ebc3b707fa00f61e683cf07a2336c6668c33177e2d4401e85cf0d9e386436843b7879a0f3c1e98cd307fa337202bc3d300ae134c27483b706520c4c5e243b780ae139c26983cd07a61e641888cf880af0f341e983b70f320c441e683d300ae334a1dbc3cd07a60ca41898bbd09ae334a083c10705eb0dbc17a8db91c490a7e09d850883d705f41bd4173838237ba09ec3d3079a030e09d8504817f14243548504802f236c00b86b7108d005e00b88da803f04cc0e14017802e1f0c46e88391062007c2b78835017e05cc419842303d502fe00b87c3003e15bc418868d10823a543058835002e1f0c1e683d30266300a00fc8310d1a02fc36088411d2a182c00b87c311ba20e42aa801f07a23654211883302e6129c3d640bf802e1f0c46e88391062155434683cf07a21b044208e9508ee182c6c188331b3e11946ca40178d1a) (q (ReplayFast.packedGroup 6 0x600080090245146e02385148a3307846da814b087229bc11e451581163fe200bc01714f1138600b8c1489a7005c75544bb802e4082252c0172049061e00b81868947005c8244499802e405a248c0171d21123e00b8e8e825f005c097417b802e05ea04dc01701350bee00b82fa8913005c6fd4079802e01e2243c0171fe9121600b8ee088f3005c774446f802e3baa235c0171dc911a600b8e7888cf005c75e43e1802e0f82230c0170f4d117e00b87a488bb005c6ff4153802e054a21cc0171b6d109e00b86268053005c0144423802e16e21f4cfd51f710f3e1e78d0687af005c5378dfd1d750f4e347859087a30a8c1528b78879f0a8c1528ba6879b0eb43ff43a9875214bc2918870875321f4293886a86bb077c099816884eb167c13a4173807e05ca166c2cd1875037e1ae80de8683052480f414f829e0d0215dc017056a062472d42758b4e1fe2102c2971ee9079610285fc83273a6c15d40238752008c0c987fa804707941068189004609d41048c250b4616c43108ffa8047083c106837d0045064e1e7819283cb064c1e681e5079f062435c82d50fd10f360f282cb03110796107820d03260df41d486b903c90eee065847a87531ad40c942cd83120b34168883e853f2a340c441eb83120b1c16487ae832706240c9829f04ea07ac10686dd0752328a14fc29f0047064c0118189058e20721d4c20d0412064c0f5818904ea0a94612429f853e083c106837b02fa282a14fc1eb0752064a0f5c3bb0326008c107820d072a0e6414f81eb0f810eee0c9818900460b1c422419383260d941dd419383260eee01187e9152a06221dcc44515d50c4e0f783b88007192c0018dc0844707f46d04145841e082c11140238d7e008a013ce490fad008e107820906c61ae40138518802b0824011820d002a051214fc7e9108a0e3c40e41e58ff620fc1c3882883133bec0c488070fc60794170881483cb202c0f287e30412083414f8a0b03821b0440886b510361b74308855919820a3c637429f853e1f8c104820d169907960f287e3041a0c4c1dd828f1ff50eee104820d076f3b6c62843a984120834197838b96620a4c612432f851e0a8c5a143138b4616c414f862083cb1f8c0c48807070e0e5440281e510350a7e35a86dc8313083c10581890446200a0c4c36307161efc0c488050d72206c34486c3102a0c4c14f82090b4616c410587e30c3e183434b87950e3e2b3c1978c1f06763112197c31306c61b0c40a829f0312201435c881b0d121f8c30686970f2a1c7c197838b841e082409983ab06590cbe3f18189100a1efc1478e7c8627062440287e3071e0c4a14fc29f06271ae440d429f8d7e0a7a177c13b06650a7e329820f0412206432a880d02760d8c1994189841e08341d0837c8187062406141e5841e08341d3837c83c7229c44f8525114506861b08702833f032c78a416f83b207742b883a9038d04fe2518499116504f6022807e81c302d4715803f1de1030e107820d070502760f3855b0936028c070405782de225a01ec01703be033c069816d204205a2012cacb07fe2b3200fc4191965005e7f3801f0626009400f86bd10c6147c00b401f802e00f400f813c804b148c00bc01f079a0f4c00b80c310c1005e01287c9003e16cc2d083d107a61344294886d0d8a005c35e86b703ca21cc2a088750ce621a41cb855f0caa2a847ef4025803e0f341e98543004a015c35e809d10d22184436854d026613845f284d71acd0276099801f0d7a150c1e683d3013a1474270887709762f8c2728d66813b009435e83d680af009401e8426804b117c00fcfe7003e148c0128fe7071500963608fe7003e0f3c01286bd007a15b474a85271106221c30582ef03c60ff46c2403d8a4e39c2012c0251fce007c28f83131095009642b8fe70a4e007e012801f002e00f4803402580ae007e00f809d0a96009409f813b0ada158c721856f10ea21a432987c902ea1a1c0f283971d4504fe21386bd0049041e3258106804b4014439831308d5007e7f3801f0b0a0094803408383b605a2012c313003e16147f3852308d5007e09f801f10a6009409f801f1fce21b42d085af0775009609f801f1fce21b41e683d310a60094353829e803f15bc2b68563033e007c7f386c50f9221d44278869002e0e5c04183b70f65007e0d0801e833f007c0cf81a1879a0f4c193829e833f15b40cf81a10626149c42b419f88ba067c42c839700ad067e2d085af004a1b0430e413f833e0cbc09f85a10b5e1adc42583bb8c4a0092197c51f027f3f9c09f419f8e96218a00fc32f003e067c286838ba00e1d2c1898862865f148c00f41a38836354a0cfc01f0346149c35e8856804b0f341e7832f004a0e2c224819f0a1e2db21c5c3cd079e0f441e98466804b11642208024865f0f3c23482ef08860ff45c142ef879a0f3c1e98d6b0a1e35520f1c3cd079e10545ad41a38d821adc1e683d11d2a162c56e419f879a0f3c1e98b7f07fa2dca012c3cf07a20f4c5be850f1711007e7f3802510da007c09fc8610a5a108a012c01f0a52218200fc01f004a0c4c439900710ea0e142a583cd07a20f4c2b785630f92213c434868702ea020c3d981e30146381475186070ca61a04284831d0f6d020e4278875079a0f44360886f1d2a1e7c56e84a710b500961c2854b079a0f441e986a90d56) (ReplayFast.packedGroup 6 0x7cc34d80910aa60a441538b2d14ae3afc20c80111b8a2cca2a9c1f316622a3c1498419184a311c81b8ebe812307cc0a8855305220a9c0488b2c8aa707cc0a88b3105263094048cebf0122154a31cc1f30c723b0425e8a9f0d661044627829118591ace6238291184d18e60f986390d351aae626841f151d1a6e62782a7167518e60f98639054e106c59c463983e618de20d8c4c83e718dc0f982a5051e0a8431c8ca31a961924046859d1b921a5e69584191c3a2b7a31cc28f05423b04359463785420a8c1528b6b0de60cba232cb61049b10545b441f3854a0a3c15084650c6e1b0c35c824d1d8235046a581f3083e2b7a0f9c4650c6e05441b081f28c6f119415282a10c6e18e41448ec10c9235046a583bb0b4a107c2028adf1c1a34d231cc465054a0a3c15086d7194518de232828f0542263431f8ec10dad119615082a316d2106c5b2424d8c46328a0f9c2a50542007435586c301c611f40f982891d821bb469d8d411a6a0934232863712e507ce152828f0542328c54f8ca11936345431c8255193a11944b9415183e61c14324859d0d9e054434b86999b92311a34bc6cf02a23c1c0f9828902a21b3c6258697207e1a64382864901d60eec2d28c4d1c1a1a6c624470583e61b3c6f68ebf002205446278dc5082a311a367c1f30e0a19242ce8151054a1b3c7608adf1a9610646e48d2a8d9f0a9434b903f03e60a240a886990e0a3b0432480eb1a760eec2d28d411c1a34d434dc4650d9e1a6a382c2a502a20a8c5b5815103e61bce75f801116d23714357c41516c11a5e34b82710d5d1b4620b8c468d2f3bbc4c681510da21a5c35d88cf0d06313a368c1f30da21bc601f8e808ddb00fc02f83028da305441518eef131a1a5c35d88cf0d062da234dc94b12bd0c0e324808d0b4a0c0c14241f38da20544612829316620a5462884bd188e3c1c0a886d1184a0a4c59881f301d6313414a8c51097a103c62341f38da205440f98c4f20aa1a6c4c646d7953e12f42078c988da3054414786b399420a3c19782a5194612f420a8c988d371a5c35d8683119d07ce0a881f3184a05441498b31052a31443578c4f097a311c20884191d0d07ce1528151051e328c19786af194212f464c84110832327c0758aa882a30a8414882a9054e05446178b2d03e612f4613869b01d61ac620b8a888d3712f4613840f185507ce0f986bb0d2e0ef40f986c31e260a4415081510d0630b2134d003016d07ce1538291054205445968f5103e602e20a8c6b10d760a2434d86b105da40fc0a8860105420a9c760869704d209ac59d8ba1166a101431e8b3884d30a9c1508c8304d2177a358c1510d621acc31146b18d3640fc0a88ec10c020a9c34b83bd05421ac413486208d6327a41658a248d371a6c35d86b50d361b0c0a886011d820a9c34b83bd05423c4c59d867f20762cfa34dc1510c023b0415382a10d2e3d4435c86bf0c3e0fa4134c5d1167619fc59f415185521a5c77381510d361aba0a8c151011a0a1432485a505420aa435886cf04d22a74368804b1d9d1b460a88303018e019c0fb8ec501750c0e0118029047a0604181837e8d9f02341428023007e01cc03c86cf06fd1ac60a8808d1c1e1ac2367c2fd00511ac60a8808d050a19242d2802304d21ac436780b3087205f471a8db508d11b3e00780471f5208f2358c151011a0a1432485a503aa0dfc0f7861b001e0bdc11e46af91561aae3618f0c8d371a5c1de903f0d363e6435a8ddc8d2f1a5c150829105520a9c6118c451d822cba354c48f03c11a9e2978c828d3707c401181330a6a05a234cc69704a209746274697987a0a3c15282a3191e340c7608b548d2b10e46f046878de63bda250c4a1137d19ee74589ca894312844634669812e024c6eb448b891627c2332c5fb0e09046e07a8aa7023611ba32ac185030200a22dcc6f10a5e26820d4c04702b2057c80185b9016a06a43b5464b843e189231dc1ef00e211e40f080c501c611a40e2459183e203242c880f08c5f0764739462b829607820bdc14d03de05ec653816500f6123a313c12b026e0aea30ec1f701920782246c61d093e1234451902f12e118764bf88a5091640bc4b9460f86b23a0a2fec27d057d173e1298255162516e600a9003008e11a405a45b383f616c60a681688307010c0c145af86ce1a122d4c0ed07c116860f78a4902d1164605880af087207bc06481e1091e08ac16045838a820fd2156c37505ee1ac20f6c39703d902a60cb82ad0151148e2918a3e8af7178c37a457585fe108a001c36f000515b601a85cc8853375401d84288ad70d444fe45638a4e28f22b0c03f1eae01fa2adc01900fd155e2e9862087bb0f7c1ee800f1bc9155662b8229043a053c2694553812a15360b18e568a8b191c2e286910bf619743c38dc301f213021e6c0cf01a6119a0f5c5cb09da115434785450ec500560118015079a1eec1d681ea879b00540c482c905a6008c1e687e8802b062400a82d705920b4c2a687fa802b008c00a83ab03d5005634687ab0dba00522a8c3f7080d009e107820b004d153e0f78e29026a020a0bac55702e9153636187e883d707ac3d5454b87fa2e022a1c43902cd15060348a2e8a73123c0e242898132180c144453786b2387a29ac1ef03b6070c05780b108710c4e2b4817f062505d60ba85370ea60efa290c0610279))))) (q (q (q (ReplayFast.packedGroup 6 0x330c74d8ab517422d7a113c09114de087405b809104c6089a1b8c3710046024410f82c1057a0774236821d09a60bf4300859086e30244202821d04c608b41b882bf1d3640043988dc520151cc614882a7168d0dc6048821f0a2a008c048821d0e620dc21e1c3c30aea2afa398c09104c61c947118e9b174201447cb47258122087c424471f88f61c165d08406880b087453784051caa02da202ca6f045a08ac20284891c463d62378c6b306120b0415e81dd06fe11b236bc29519411b464ad895311f625fc39189848d63234c1c788e28d5f0b7c16489df071e27aa355c4891dc60a1234ecca1052a352a34dc89111aa23c447a872311990ede1db869b059227e41cc890e8d3722441cc88f48d2f2b7c14a8aa88c6f326414a8d2a8c432b7c1558a5a8c3f18dc16f82e3142116a6046837f050902ce04580b28b2305dc31243718582134c0ee82bd0aea11b417e817685c32aa41498a5a82df0dec0b782e106e104be01181dd03b204bc0e145758baa3bca2b8c9f3001e0d5411d86b91561155e16f82db014223e228ac6010bbd117622e82df059227ac1cc890c880b1014244445d8d2e187a202c5f7030205421dbc2e3059622341cc88d086f3055c801846a82df05bc165837882df05bc48e437993be0e34486424d83c2054c652406780920324701859b0b3a29bc71180bb051610140338ec483eb1754358416f871a0e04500415184fe008c10f8574812309340a8816f076e02340fa83790552024470e8a8e812309340a8816f076e02441bc82a903e61b421bcc15103ea05bc1db808d049a38c4126815102de0edc04881f31d9d024604880c906f20b02202c23b091e054c0f0437982a207d404880c902de0edc046824d080a03ac54780ed0046313c783840d188e31240258378880b05440fa8091019205bc1db808d049a008c15480eb153a03b46388fa3081a012c63083798176063c0358490844f02340118591017507d60a8816f076e02340fa803f044e02da167c01b0931089e0488e5502a207d401f816f076e023404880230572017c11385571d75089e0a881f501d207d402f816f076e024415c8151007e089c046824d00460de41548c4f0822101462382cf18910de602f803f18e210442028c5b18c20b3e3b38ba108ba2a2c6fc422782de093462682a918d107d60b7824d03ea0aa43558c4e83eb2a74634841f18e105be0a8824d012212f40fa8ea91efa39547d782cf095e02dc05c82bd0582003c023822702de2a4c29983f483eb054404885a903ea29bc70e41f582a202440fa85a9097a09341bc80b91526063c5d08e9b01aa089c0be86f086f312f480e8a9283eb05442d4809114de0de431184b7096202dc05c81f50ae23a6c06a80471c7a3b14113437982a202442d484bd049a03245e18e2301da145431082270ba22a4c0c7833506f2329a2d4c2cf02a202445378e0f14de00fc24c80e90b52388a167c151097a093479041e383c60b7c16d896512c625a20f1c8e103c60b641674699837206c40f0432f865e0b6416d861e876f093434d83b68d2f0e54449451581da145231bc8e705c2235a30fc88f0732238a2d4c22714f60604088837e871729bc707432f9bba0e4c1ca88fc82a30544153824d16760cbc2108a56865f09340a882a7167637b480c838a8543174434e861e82a30934627832f02a237b430082a11e0e311c2e9863d0c410a861268ded082a0a82197c24d0c6d0a8680c8c46849b02441978e55054209341528d4b051e328c1518b6b011a16a40f986968b53352c20d8d40865f0a8412682a51a960a3c65182a316d6023404882b9065e16a4075842115bd16a62d48d2b0096008c6a08405083e34d456f806b0bca3c9c5d080e908ba2a2c23d45a9882210646a080eb15bd145602385a90a2a36d22abc1ef07ad0cbe15282a1051e093465180910572352c1518b6b011a008c0f98d2b07fe106469a8adf00d6063c01f8ebb091e1bc2126c557097a0cbc1508557011a093470e900a849b0cbc2ab808d01220a841268e550d321b5a126c24d01221ad41978557044e180415082b90c7218942e986af08251bc60f78ca68d5f0234011803f00be3a0401480e9030214622abc24d0d6a0a841518b6905420a8c19786010d5e174c312424d8122155c06482c1049a12f42ab82a10de21bce075900a8de3093419780910aae0a8425e808d0046104c01f80e9093210e453d46ed88322d822abc32f0542024412684bd0aae3aa425886d78de2104a2abc24d065e089c046809105720a8425e80230aae104c367c6230d6e12da2abc03f1d7610e43ef424d865e180415182a10aae0a84151824c8d67371c1e145578aae2d82197c28f0542024474d832f057a2e8464d8ab9097a0ffc64c46b19786188234cc04b016d07ce0258e80812307cc0488ded0d621a6414882a9185e19242ce8dc91f451a660f980911bda314414a8c250c9216743588f070d311ac60f980911bda1ac414882a9185e19242d2828918e21bc407583bb18d238342028c608d6307cc0488ded18a20a5461286490b4a0a2462786b101d60eec6268e0d080a3122358c1f3012237b462882950de2309234dc291055230ba31cc59b0b4a17821c5c415166505461c58291054e2cb2048c1f302a218e40488ec1097a1acc34d8f0705221ac234dce1d0aa7058c0ae90028123) (ReplayFast.packedGroup 6 0xc940b543cf86ee06bc1d843c396ae0a4c648438b992e0a4c5ae436789d213ac2728d7285c317544244091856a0624039809105c20d9c1e1826b04e21b141168413079e0e2a0bdc17b0ece11fa22ec2b5031209f41bb8433887207821c5c6c5071601cc1d08ea6879f00fc7c781f90a310f0e1b08366871712d447689c086cf02447e083cf071634841b38685082a0f0c2eb866b07c5107e2d6830486cf0d9c1e7441381aa0ae425a88ed19790f3e170809111e60e2c69083cf07db1a0c76c43cf85c202441c58d2111e601cc33e831f079d0e2e7e082e107150f461e184151a410f0e1e88c64876f3a6c5d08dd2865f2a4c1528af8854316743b64091812209ac1158229045a3f0403982a1057e0c0e0ec81df0c4e05a2150c6a30c02059415c8ef30542375c2cf82ad86660ab418280210bed0b8603e8fc081233f04132807301220a42163ce9b17422a4c147801e85532a4c15182a7924e10842048a5e852311b415e42338c02108a113c2ad066508666168293167505961bb80950bed03c61bb81e081230e9c3114073812203c403981650c7e1b0c45581f58956073e68486bb0d4d05960488073125a3b447cc412f8c92167470140918046024403981cf02de04bc0b241cf812201cc0e780430e42394c05e80c90466080c30e859d057e025414581810931073e097809100e6059670b900a825f02440398023025e05940b7c04309a60b0400d8dd082cb04bc75482a901e202440398e17058e2be4701859b20020b02097c0730122008c09780430e42394c02f8e230466080c1ac861d012a11aa097c0f1012201cc70b82c7025e0124383412f855203c404880731c2e0b1c57c8e0302ca2e1c0c7859d0eda0d647ed40f1812201cc4f98011145638fc70b80f11d7e089c14882a7043103c607886c3012201cc5158e17201603c404880731c7e1ad409785d517861892097c32f02de04bc609416f8122175431240f1812201cc4f98011145638fc70b816f1d7e24b47cc8f6f1cfe07f435c80f1109a2ac4800900b0522007a0b7c09100e6073c0b781f507f1073e048807313e600445158e3f0612073c3c885710de10b1e15482a70b21087675484ae839f388c73f837f0bed05be35c83c282cb059434e8637039e10440758dcc82cb0a441548cc3195a104420c8dcd01d62ad2059c4390c3901e60ec81df0c4e0592039c079012201cc059805108ca0aac6a584151a5502ce03c82a900e60a9c5d1809100a210545bc407980e601e416380b3012208746e2841502dd0b1e039829100f20a9c5a58091043a371420a8b44844f0b84059841902dd086652c8b4508322d2a03cc09100f21c920b7cb6105263262059cb690526328203cc21f0a2901ce1138091043a087c011807902de01cc1638dc9060607540ed81dd0166022c2478ec500c20a1410c430382de089c04882c7043e372403c83b70ed60c0c04686aa876f024410f816f00e608746e4807903de186c181c69d082a18da10cc69d0c6e08641ff82951a6901ce0b78079044e024416380eb00e6373434e841100a218da0e7c6970c6e073c20c86d6858f01e4048821f202505be03c822702de0b1c7a8863d06050dc61b88d290812348a1b8c3fd082a34ca181c4bd060634a420d8d24860710542078d3e858f068405c416f897a01e437984bd00f2024410f816f058e0c0c31c85e11c1a17fc176430380f205bc048821f086612f416383bb1e863832163c96d147634fc1ff8d308433328464c83ff193505be25e841300f3089c048821d00f20edc7a886b508ba05bc7408e8882df1abc35882c7070e231203cc21905520a441138091043a087c0b7807901d6372413783090dc6023414285a902fa02ea03cc16f05520a441138091060601cc6618dcd08220144656407380e6008c046828500f21aaa181c16f04320aa41488227012209bc50b83090b522ad4661841f1b9905be10c816f01d60d9413742fb87da0492111c427149905be1138ec1097a088c1488091043e05bc360891304ce0bec1de86390bc217fc1768a0d1c1a0c0a0b7c2271d8212f4148809102de24ac31185a50bfe0eec70686b709060c0e6588cba85f7324464b8411192905be1138ec1097a088c10c8291012209bc00f8a17061205bc0f8892b01ee1694065900084330aa41138091043a087c13183710c3e0edc7a8863f1b922be479a8219031e01ac17d83030c09187e1b8809104c609841548227043a087c01186b31b9203b430f8af88d670244131822705f21886028840685f3098479a818f174201ac6ed902305f212221b8c09104c609841488227043a008c25e8ec106e23e6c1db8f51003e3cd40c7806b06f2076431e871e876f068435c86c3076d0dc61138ec1097a02441318291043e18841b884a91742007e60486b3003e2ab2359c3ff08022aca1b8c6390bc217fc1b846218122098425e8263044e0874011892b0b4a17fc1b880e501da3f4c256847f0c3f3cd40c7806b06f10dc638f840707764002113c371044e3aa472a87a90122014404882270c4239543598ea906e212c430f861715b91ace1b086b28c43008c72a821d1eb2134a113c09100a20dc4113809104c61cc431081cf05561bb45b44731812201440488371044e0aa415382630b2329a4202cba308322de2113c091043e098c809809104c60dc414882a9044e)) (q (ReplayFast.packedGroup 6 0x253c4a841d180e6007c1d583a1075a3f0c0f340ed80e603b40bdcfa5003d054e2a083f681db01cc0768049003e07f4104806707560c6c7668d0f01761b14237808f01ee12b423f8f3504de380c2cd8d5907ed03b600f806701da3f0c78640ed803e01cc1d680670c46074407680af050a05ea076c1d101da007c0fe815309021b140f3417b843205ea0f3c06700e60e14766823504961b44165894511ee25444ab89490d12079c72241d183a2007a10cc421082e31520a9c24100ce3c844be828f0b4a192448940ed9f86007e00f80671ea203b47b78f9900e63edc1ab834481bf0a84311401f803e01440338f5101da39fc7cc826d1e6a05c406f828908fe3e5200fc06701da3e6410c815300ce01cc1d3831b04de3cd4153821d052639ec00f421980ce3e6407681531ea201cc10c821d1e6a281a10ecaf905560a9a10cce7f1bce15d4192815707623edc1c1415783e207120a9c06704da3cd415440ed84320144039821900923e2407682190092082410e80671ea23e6403982a302ca055c0a9808d0d460a540c78a06854703b410c80671f32101c1ab82f904dd03b610c805100e6087410c80671f323d44503806700e63cd420380ed0d460a540468649050a16941bb8ca48433019c7cc826d04e20d5c10c42a18d4601ca10cc0671e6a090425e82191ba509060338a93065e0a3c760801e843b019c7a88f9900e6087410480491f6e0c6c13786230482376c0c7805100e60a54203808d079e054c0b2424180ce3e64039821d1ea20c6c13786230092082402880671e6a01cc14a8407011a19241e780df01da1694126421d80ce3e64138835700ce3e6413686231e6a374c19782198c92012c2ce873e82f73dfc1528fa081bf076406f416581da03940f040df9fa216946524079940e09b2033c07902ca00740338e2301be0af403f813d0e4200fc2a5416580ce3a6c15e8ba100f205940bd8e171c7e062e00f8293054d05ee03382bd02ca3a6c5d082c7097a05c616782a3052608640bd840d151105960338e9b00f22e841db8e170529029e0ec86271b790246031823a80cf019c06f80a700f200740b2807f027a00fc021809081bf00640c5406780ce01cc0b881410622037a0b8c067043a029c03c807317920c940b883a115ea0b040a4823b0b3616942c080bc843b01cc04681650dd2019c0fc8079043a0e8c0d7876d0b4a0f04579862f09b108760b280b883e715041f941e381720eac03941659c2a019e03c82b5031201cc12086bb0d821ad40b2821d0572019c0f981ef0c5611e40f1421d8d821aec03c8e5503c502467c882ab054a0242033c07902ca38dc729859b00cd078e00e81e280cf01e40b2801d00ce0ab20b2c2410d6a01cc0b2814b0c1e07ce1d883751fc5059603c80a704821aec0b286c10c7e078c5c3821c83c73a2c0f141718c4e0c6c317416580ce032473540678482029c35a863f00e602341e78e1d00ce052c30e860f0171019e0398241014e1ad41e7808d00ce1ba40b28e5905810596039808d014e090435a83cf00ce01e40b240678c7e01e415a81891caa407407680b300ce05c20b2c2a103e60592150cfd71c060e94150424180f20ad40c483f9019207dc1208e6b05b20b6c3158095090a04ac29b42db803a38dc729859b055b3c042a5424180f20fe40fb82b5031201cc04682ad1a1e02ec242804705b236f412042d980f2305a156c2b5031206bc05880b2848301e45c383f9056a06240fb8067011a029c05d817180960cba0b2cb87065d029e03986a30c461b0c299807302ca01e405383a503de17dc066862b1721029e311863d00e60ec413e837507a202e430086250ba217542dd86230a32059430380790d761b047f1817105b20b6c44788d7014e09045c3854a82e301cc1c282ad0fb2290c0b882df1112226c47080a71c0a2284295889d03c604ec8278e6e82e302e4039838512ba226447c896909362dd42ab8171167235942958f0887af297420a8a6687a314cc039816500f23954101861c855b25ac16f88a881231644599407981221b0c03c417b966a0a4c614407981221ad403c817b057e0af4114822d0cf20ab403181df056a0624039801707610c0680c854a859f2d1c14782191f56295a03cc17b00f20afa156c17b057e0334156807b0932077417e838280f30d9403c42ad82f60afc0ee80731ffa01cc0bd82bf03ba09c413fc307070505ee04886b501221b0c0bd41d1874201ca0c5c00f059d02760e8809c82f7104c0bd826301223954754821f14aa1ea20bdc5710826024415a818900e60ab431f86c100ea01ec1b2826b045a0ae40c583d1095e09fc5cf817b076109fe1ba827f0ce20bba13fc2b5031209fc13e83770602108a1e8c073082615c403a807b06ca09ac15c83d7055a3a5c1e8418b856a06246eb815f021204cc1bb8095030e062a1ebc2b503122af40db83d68a9716a4151854b16da10245bb42ad80e6059462b841300ea0d94135822d0572375c52a859f0ba20ab2180c4390601152e20a854a8b5316a4629840918b116a620a8f808b232cd41ff8b3a8ae301f4209c07308263f0228cc5d314a90a5600f829515f114560248e8089bb13742798b9a89b72c7459484db164113968068bf488cb2c745938441163d0246039809106360c942328263058211b60ec8db088cb01cc04884138636) (q (ReplayFast.packedGroup 6 0x1cea05dc5290a5e148a033c1f7025e007c35d80bb00fa08dc09780bb00fa3d840fb8066817702ec00f88b5003e02ec35d86ca846f12ac14740ef81de039c0f0412f86d202ec00f83650fb9043e10181f71b6a187411c40bb821e07dc097824b04b602ec0a58fa9062a0d1205dc23f021e07dc0fa8e23019239ac7018a6f009202ea0fac23703ea08d2125c359025e1aec11f801f170e0906360867a81770a2c05d412f8d7607dc087823f003e092c15184ab025e0a3a0a0c1f71b7904be11f810f04960c8415184ab1c2e082472a86bb0d861ad418d8141025e09040fb8167201614d42dc41419836043e35a81410d8207dc0388077021e1aec00f867a821f2e842f2810e84db271459589ca82831aec03b823f003e1b040a082a1049212a405e8e690cf505063608141047e00742f3414183ee01c403b86bb003e272c7c5826d021f2d040a0810e812f025c21842a38c7e38fc07942a1847e0a8431f428b8b3616745c88fb31d8a0a2a150c2490baa3fca14fc38913450a6e1b48758852b24141cb89d0826f04dc095802885270604242428f8442272a143c52512710a167d689af0696266210cc48f043105ee01f817b0051072601181c903960104247427f89961e6208dce11023509b61f88768849b0bdc7f141a39452301420181a28483012472f423d80623bb2084c10902261422111c43b1719087665d829b18cd086632a83b083fb166c2d3867283cf10e4014810902d1078e0f181e712220e3c49041f58b363d2a0f8c287050a167400880bc83cf0e1c1ca891883c70e4c1cc838d140907462ed8dc88283038c074876905da3c9c0a08e0a839f3ff41d8419f8b5a1db20c5c4f30851059613f83b081e3025414540ed9fe2059a033ce63018e0314033862e81bf11bc7314073811e11fa033c137090d007e0398067003e037c076803f01e222ac7c781f91bed03c607680df003e019c0788b971f321b140b2417b88723a320b2c0df00ce007c07680f1172e3e640b280eb003a038c23e807307423c2c2418cbc82e3038c074803f08f202bc219416581be019c00f80ed01e22e5c7cc86bf01d6036400e80730636385c35c83fb061e0e841d58e6702ca1234514416585ba0b140cf834f13b903c606f806701e23e64362801f01da03ac06f801d01c6019c078847d1d8212f45158a4b01b20592078c01f01da03ac06f801d0ed21b0436180f082cb123416e82c5091627d2078c0df003e28ac07684bd00ce3b0400e843c81db037c03383e7003e019c03980ed03ee05945a68d2108362704073817102ba03c4532417182ca03b406f806703163e6435f8d21003e007476c86c504ba25ea0b2c01f00ee03b406f801d00ce01cc18d81831c2e02f42ce818b1f321afc1d086b90d8a0eac143817b02e205940cf825d03a1062e06f80ed00ce18fc36181f481db037c00f8a2b003a0c0206fc0df0d86062c2b880df00ce03b20c5c6bb01bd05c60b2867f02e1050605786dd0921037e00f806701be01f435f898c81bf007c03380df031601f44c683e906d61b1435c814100ce08644c6807307560e841938d1d0c1a1a6c164852f13e905061b58140833f29144948a09148e1c8c4fb418b80ce007c03e81e3131905c60b8818b07fe2e941498cc4831732bc1498b7a82e32e141498cb682cb0f0c1c583ff16b20a4c649414187da348203cd0030175007e00f86bb003e01e403386c301db1b04076852f119d03b67ee82df119501e603c81f100ce01cc1d280ed02823dbc5328b4d064a0c6c71a4141803e03b431f807900e60e9436181f1033e019c05780b1035e0594142814104120144111829482833f0414f82231ba503b603c8073074a0ebc00f81f1033e019c0768f6f1bb229942999001028201440c540ed80e601e41d781f100ce02bc05881af0a661b74076830f063627cc137824d03be031c3d140ed80e601e41d78533035e007c0f8819f097a160c1204079803e03b4361801f0c7e12ac03c8067039d03b600f80ed0c7a03ca0a0c1710a320aa2076c01f0d86007c35a8ecd00ce3b0403c8073076214cc0768383060e0c440a0863d003d05067f88e4a81db38fc00f81d5033e12f41fa824080f301cc00f80790d6a03b203cc07300f2007c0a080f31cfe12a45d081e71f82014410e41e780e60e9c03c8fb700ce14cc0f3823d06ae09c432586010705079e03980791742019c00780191b8a3afc0c5414180e601e47db8067003e3b346878141021e2e840f3835704e201242448f89011a0e0a0f3c07300ce3b340a08079047a166c2d28dc90c920a520a0c3a700f23edc7608533047a0d5c13880491f120e0a076c6c30761007e0f380ed003e019c03983ad0c4607f47868fb7028107f61aa8073074207f47b78a651f6a2d3210ccfb105c60b2c46841e7803e019c0f38f0d06c23f0c13786c51e6a12dc31041e7803e03b40fe80f31ede39fc42686c509590746165895482f705ec7fb8ba282f70a4c1558cc281db007c0398fa5003e03b435f81fd00e60eac1aa86c51fda3b34687817b00920c3c235837908de0d0c04780f7031e3b4a0bdc01f01da0d540338fc32096079a076c07302f603b40288073003e0eac07684bd03fa012c6e48f891416343c05d859b08de023407b8dd30902160c25381d083cf007c362807307560e841d680671f86096c36882cb12aa) (ReplayFast.packedGroup 6 0x51c6eb86b902f60d3c21685490916026c27b81f1060e0bba031c11b021a018c0a580ef03e5018e03181f3812e07dc6204063823601f403b810d00ce12b40b78efb0c3a388c75484390132018a0b7c06700fa24fa08dc0971b4d045e096846e821b076c04b81f71dfd030e1018ead079d025e247815d0186025c191820900ee05840bd81f70a120784077846f098a07cc0d140c3891e025c104816102f60c8c2848117090a0254033807d06b20d8c10482e302dd025e1b18359091e030c10c810d061a008c03386b70c4601dc038815d02c20d240bd89ff003e046c25c84f7091a120c81e878f012e03ba08dc07d023609d210cc067091e1adc03e807700e205741668219092d030e1ac848f00fa057403380c3092f187449f40c38186008c247807d02ba0cd6149827581e206da107c52f12150436011807702ba05840bd81f7066a142413a810d060a083c2378293194d030e247815d02c205ec18f850b0a12125c2bc80c30761125e0b0817b063e1a942854491880611246af448f8276306a161c18f0585115e22b8b77174611545ce4457891e35d422b8daa891f116c22c8d6e885b12b4216834e852f19bc19a82970a15059635281648917151c09744878bb63c021bac439086d05ee1ba805102f6121c09d833706663c042cf806700fa07dc29b8169028e0c143f083a106c224fa21bc46702d1107e2458a3486eb0dd40e8817b04b605ec138437583ee05ec21b430786ea107c4c341c78fbe0c1c0e3817906b20c120bdc13b02f50d7e0338ffe84073ab44a0417b86c60d940fb817b02ce0d7c6e4859b040606da1afcc1b02f701f403883591e02166c11d836300fa06da08dc07700e207dc0bd811b052603ba078c07d1dfa38dc171861d0b4a03c2061c0c30919083e107835f091b07dc2638e4f090905ee071900302f5122e6368243190d0a4e0c28292890f140c2eb8dc91e02306a241c9bd120226940ba89b484bf097c54b446b962a115458743b995de0ee4572446588aa11045f8445f95de2b942248a5c888f007c7f04269817206e41344443a0ae26321a1c8c1003e3d6c4eb4091857e024415e42978a12159c13a810d099d04661a18118813b02745ba4003852e000a1f9cf3107e50b6e77d82da887b0a742a24233841a08ca219c01500ce1fea0a8c151070110a64d28fc513710bde2b384ce827f04fc17b424b917a274c17589aa8127092c04989e0827f10a409f849b117d10a645e849d13a5107668d867d1a31104e02f813c881f34fc33e8d4280c72e1c2db806281c3329c801848f01c10cbe0098041065d0fce00a8f55094907ce42681f287830f04363406f806201ba0ecc1d91e69034680d80d101aa0fca206c1090549097e12f825515210c2e74d85ed0b6d0aee33e865683b33a6c5d082bc838707740ec81c2846b0aec15f41b5836a08d420a842115cd08d60da8d63082e2c02031cc7b046a018c23f4275861609d21bec3f10bcd06d620e840f08362bb20d6c1b5035a07820ccc19914460df21c9c39306f5092e2ff902c817702ec1254407944630842664403888611646cb42a789b613745438b7a84b30a9c12c43ff8c2219721fdc99513920d344d343f58926125c45e43ed8df2170c7a243d787ae105c2108b7680e7022403943e984de096a049c09303c10f0e47f80a311610a2e80180b4804b00941458ac886f3245c1bc43a5809a27ca12dc3c304b607ec0b681490746388431586c507f206dc1d287a0850b0a1449743cf8be2275a1e1c6c104b507c61d081f0868f2e841a3425b84b61afc1e183cf074a0d2a1e7c25b0d7e0f3a1e8c42115c50f3e1fc83c38d76096a1dbc93d1272147449b43ad80ce12ba1d2c20d074605ac7358df5008e023421c425b82d6096c09d877e850f0a1c49e43a383b236ca12dc16b04b605ac09d8397803e27121a3cfc9149a0d1a1cac0d50585096e12d868487270774161438f82220c1212dc32b04b50e2e32f85930cb10e1e0c78dcf170e144a012c41700490e1629f850686f30de45018391144d025e0c380968707044422f4379922e247a0cec19d032e2f9208ac01f022906de0338e55127d06be0db81af03c10dde0888eb4822b06243e882d10ff50446088811486d70b04455415782fe15a40ab436788ca1394224845917c10d861718ec886ab1424285904f0a76111a1a7c5790e750d2e711893e868709741288c66851f007c2fa4119851e30fa086c10d02310cbe264879885db007c1764327864e342c1fe8d10864f102420a8d04851b185c1464315a07217b2188ce2f0f310c3e74d8b9f0b6d0c0600e81a285f3237c4a6416f82de24fa17bc9b9027e26da146c5ed20720a32176c8b3126a0ba44dc42cd9df60b32171c05f1dfa03243d042df9472284c1cb8922832717940c9427f89a209fa16ec01f0b310b6e1ab8554807b076401e42d99df61382167c0230945049e12981268597008c29a42c99df6134a163c4f31e8109d62d68274858b007c7a942b9803e3c3a156c0cd0bf9049e01881268557269c49b82e5116d0a5614a89a8850f0a1c4a042a986ce138a153c56b13f60d3c50e42a58a12142c2b484ce854700442ad42a19ec6184a147c2551a2d0a2e2058d0484b325e412c8960822b04540f0424b8ac6290211cc02308dd08de11b8a61088229a211bc45908862bf2097c5050226)))) (q (q (ReplayFast.packedGroup 6 0x105c2108d76821f1ae435a83f8821b1a241c884fc8213370c39340f7931226e416b88b281eb10fc2328be5088a2f82079cbc108822ef2078c03f01d637da077c04102d102ee01280ba81931aec4c640b1816228ac12d40b180fa02c413080c91456385c74d870480fb0a4403e804301de0c6c1f440ef80fa010c1f4830901920e4a03ec2bd0c0227cc164818100fa05dc32540ed8b1e039e36084b081cb0eb425640df81ca240c294890701be1b0448440df81be23fc01282eb11150396012888b01be23fc07282eb1211039636089070536083a06fc1a70d8a037a071c64702020bea06fc52f120d035e2fd827a81a317a432b407f804a01fa064c60105c217542ef401b8026006c03f40c780b6035a061c3ed042502ce20a8417016502ee31e86ce816318f41b180b081670ff457b40b186ca0fe2057c7e905aa10ca054c1ff0196129c07b409b94661cfa04ac095092612544e94095936e127c4dc407d80420bf42fb40799fd626b203bc50b0d32109c2064071933626c2031c01f1f05009e2348168804b018c012807d004e03ac74b8300804f009403b8071004e018c0fb809b00f205640948095039218ec0d585ab0b4621342c183e3034501e60fb809b00f23a6204dc02702660094073807900fa01dc038802703ee019c16780a907560ebc0578479194e026c012807d0306039c0fb8ca700f2018c00f801d036e043c0fe86bd076e0c9c12885a8813707dc073802700ce01f40388077059e0ebc05784790c560eac03180b1013602ec17c8b87058102c601383ab00fa394c0db40af841a082406180ae8153018c74b4079804a009c0ae80b1018e00940b0807700e2009c0fb82cf06d20c6c01384f900fa01dc03181f701ea032418080a9138900960138025026601e204ac1bf047206b2013c09500c63a5c04a807d004e0c0204dc27f0665025604a80271fdd025604d8023004e03cc04a80470256037a04dc1f7004e0c740764095804e01e60fb80ec804f009403e801d1d16009403b806307be0094073807d018e07dc071809b004e18ac04a83db00f1026e063802501ce01f40fb809b02b2375c0598f6d1dde0342059c02501ce026c6eb8159018e038c03e80770682018c0fb8067022a1a140f38293012a03c41b0824901ca1b143bf409b818e009407380e300fa01dc1a0806303ee05a40ed81470176026c35f842f0cce19840868023065a079c1c183051dfa0e042f382830845026e03180c7004a01f407181f702d2051c05d81db00ee03bc072809b1df602cc1568d5c81df1b1470a8efd04921dfa04dc063018e009403e80e701c602ec03b80e501361a841d840e580ce24fa05dc685066609fc07286c50175039612c832681c701f40c1868500c6038a012c0c704b607dc0b6814b044205ac1d1834100c603941f0826f04e20c941959055004a064c79a40258d0a096c1388f11201600941de8a1881cb369c063c36306ca031c0ae80ef06b2034603381150669031e06880e503ee031c03181f71de240cc071c01f138503461b1836503ee0d7a063c15b0a360782062c23708bd02be10580ae818741345a640bf8be61cb2057c20904921f42054ce5d07ca2d342ce8fd080f3019c1a5406380c604d4054807900fa01dc03380bf015e045434a40bf8152018c09a81f71d32018c054870300f207dc0318135015216c40ab854f0ade019c256816f017b034418540a980f2057403180a90163038c0d7802302e102a603c815d00fa018c09a817b03ee019c0ab80a9154e03d4714861d109a03142b9862308622b7414740a986c6018c03c815d01ce1f7c03e835904e901e60fb8063026a123c05880af0a86293c0a3817b1de20b2c0b585b5063e0a92031c17b03ee018c03c814b200602a4038807701c602f4104802902220d141918108817b018c05480e300f2052c0fb900306b2009e03b807103ee079c105807d067207dc1bb8249004e1212054c13b028201e60bd806300f203ac03e8300812f170404b8d770b8a35d204bc5bd0b7e35e203ccfe9012e008c03181f706ca01e402480bd0642150c1b1859b003208ec0db407980c607dc054814d1de204e403c40a982760d9404b817b00ce0da41b182970c4606dc5c3900b15f2007c14a852705be276c4eb40978276025a037c2150db601ba04bc063012e01f4075817b0601025e0b5813b00c6025c07181df1ef1025e03181f7012e057403b8078812f018c04b808d011605ec1b1831f02ca382204bc0630e1e018c0bd81f700ce3bc40b38e27028e0da41b1831f1c1205941aa809701ee162c1e04097874e067c05f82f70915018e0fb809700c6008c05481df018a031c21b40a9812e018c77780a9028a39ac03e807713e6018c04b80670536046c79c40a9812e07dc054814b1dfd02a6735807d00ee025c1a0806303ee019c0548183017a04ec198859f07063bbc49f40a9812e018c7778e6b00fa01dc0318023012e05ec0fb806701b2007c09d829b02d2030c14284391582310c5ae8bcb1a020204054414580ce3f4a08dc66f0d8d018e08d806301ce07ca08bc13b0b65018e031811b0d8a1adc086c07d00ee019c1d8893f013707dc22e8e2280c7046c03b810d012e018c04d81f702960514315811702d1026e04b81f71882018c70a810d00c6046c077807700ce01f435f809703ee039c65383a90872) (q (ReplayFast.packedGroup 6 0x1746d282170c8a1bf43b787930376352202ec23f070e093a004c06f088211146b78449173a012c60380091d2e0f942eb8dad09d6022a004c06f088a11245ce84411ade002477a8dac80131344329850700de1114603800900ae194c01c84411ade11245ce804b087636742e48211021233ec328808b01d601746f486ff0dfa386c3b7812107160634340841d02ba058c145405d81d608fc0ff841300ba016c798841f03de071a045c06f088a015c2248b9d1616094c2e4820b007237a4044c6ff1c36088c090400980ae00e40378449088a2e742208d6f087636742e486110e6a1bfc70d8123001204840c68089161602e406c82530479022639a86fd0e3a08440758f010daa3aec798859b027a32fc0458089047e1c342a682b51a324044340816480af01bc220844500ae35bc0288c6c8213040432383ee80af01bc2248441024e31645bb805717ce041e012818280af01bc220844916ee075c69480250a2a32ac14e82151a16015c2ec81090d1a182c18b8cd7020e0dbc6b484f703323c7435f86bb077a2802084cd0b0a2a32ac1de810906de0c5c66b41099c4a04241cd405780de11042248b7703ae009410a811d02d634a428a8cab053a35dc6858087023a17e411b80d704f2196c1b682b518fe098c77e8eef0a6e015c34281ef0d6a1a041bc4237877a1a4428a8cab053a1c2c395839f0447063405c4215864634a428a8cab053a35dc109830919ad084e080864705e9075e0128f4c824f01bc21d812700a2319a093c06f0892049c0eb8051042613d427f84d11e362eac54d8c7318d603ac78081030c8a166c0e68f2718be143c25f87490f0e361c7a68c4e84273c4474b8a9a83af3cb403781d700a22eaa0ebc449024e075c2ed840b18be3c6c6398e7509ea31ac322810309d6084c28682368427012c04d806900ca1a6476641d788923724093c051167501be303806f171a124410a812700de2e3422d8d930c0e12441589035171a344c6cc868103ae134427a856d0c8a363a0ebce971e5a05aa0dfc4d51951049e0378b8d08b6364c3038491024e05840228e97090e2fcc38d84f518c6366479b8d8e824f01bc5c6845b1b26181c2488f2d00de2e34303849108b6364c57d8bf300a2318c81a8d9909d63624004812680df06fc6c582231abe11546c9806f03ae084c20b8afa84270124012826702ba058c14581b101e1075e01285151972084c2fd804904722fcc274801502d6075c0b484390296020405c8e53031a32040908f5d0dc9075e012804903ae09a2037cd5f04722fcc0128c6300de02e2094c58b0d3e15f2037c18d038234e41578128800300040374239837a066a111ce75044604ec5f94223842a39d4111818d003e08e477a8d988473134408d87348447088c10a4237897e1bac3a74223837e362c1118afb01d602e2111c5c91cea134405c820b81b2007c129806f00121a1a0dfc959090206fc1058e748433171432284df17521d3c3a487010f0e0ffc39a421580a2318a109c29d1e9a34e2107c4f51ce9083637f80390da5082e21d8959089e364c78d8d9909ea363c27f8bf300a2318c101c01f0f0506fe0df8453044506fe0df8b94836f06dc1b541ff804a04f20fbc4d1065d07ce2df82ba83e33aa407241e1803e0aaa0edcbcf08222f6a0e4c4d1062106d601f816f86ca01fa09bc137066d050e02881b482270ccc3f08f1882173ca429d85ad013e1334536811281c3001c0ed403588c612ca003c007181e050c54280351652042c07584b7096207840758015008a018404d8475029a07ec0704035806a042e5fe841b181d00d60a18a8502162eb401a8c0f0b86406460882b102de317437b86ff0df61cf436f877503922fbc2048c0e82df00940a18a8502162eb4607823f048e104c5d941158c5e0b62003c00702862a12003c007003e1aec1204007981e042c5d685c3003e001c0b78b2917d600d430a86f70dfe1bec39e86df0eea045480c81c91821045680c863e800f007c0f8810b175a303c08a816f17d612f4608863f0d82013c0728bf708c618a43b9877b0e7a1c04003860883e3303c08582551759045608a81db82de2faa08acc0f203230440ed8b29022a11245fe8bf7009e07820edcf010b3a166c80c804507be303c0ed8f2703c310245f741db982207346058507088a130c3b08bf6839b13d4716416f882a303a0a1c421181d0456229844d182240645f5410b8086303c0b7810b13e60454608410b82de007c607826704c62f345d980250d0a07343628eef0286076c754810b0bde0d0a0edc4a1096a2ff20e6c01f11e626342f789ad069a0b6c4cb410b932e0cec085416f82de1b0c1338bcd00ce303c0e686830b5e111a0e6c0670e4201f43ea416f80ce1c84021801b059205ba08ac025022a0fe41b18bcc8393013c12b8bf6837f11246c541af8786028c1c488ae8357063c1ca8fbd0585069e2fd82b706de09da0cfc5db0399066e01280b8832700944c64183826602e20c0c11d01f605ac77881811c5e0c4c267418192360c346b6417b833613bc0bbc03b024a38641ec41718b9619720b7c02507cd05b601284b682cf007c223852f1e91059619c835282b70d6433c415786060b0208ac25d0229051629d85ec8283057434c412b84ce28aa094c4e91ed6046e6e58120822b007c53f411182222c4c20a8af08223) (ReplayFast.packedGroup 6 0xae190805117ce0c84191831b0c0e00240708691000201440158309177a003400581f30f0e370c3a48b11176e180c04c8a730bda2f8c3cc89e68057072c35682a9033a142c492400d80020c8c19080e100121a4400f85c50612165c3238b19001a18643bb876f00560e2c33e8bc680570c8c19080e10612191c268802d1e222ef2005c00106460c8407080090d22007c2e28607061201441b3800b0b2e191c30c8b1917822ef43bc80370e723f3a005c3210c0e00040288367064603840048691003e1714005865d0f1a1e2439c87750c3217e458f878b17c1002e19080510646038400584e717c1002e1908607000201441b3832301c20024348801f0b8a0c241e485f90c321dcc3bc86df005a2c745de8085040e00ac6f18a770bba099c00e815b17be002c5d7402d86460c84018402b805a02aa000c323064203840048691003e0c2401a804b0002176c79f8bff000e1344029805717822f142fc86450055000601a832306420384004801f0612019400080f3000e191c34885c500d22f845db877106de01740f287730f0e03441d9406988822ee42fd805d0ee618d41d94065809600d4191832101c20024348801f0b8a0c24003806500de41140348773177a370c39e841914e22f043898aa3004a154c15a84631d76031c0a0406f976a2ee45db83c50c8e081c34885c50bf22e2c6f187770ede17ac32b40698d2217142fd90450ee601766e180f900b901965e38bf317760dbc332405d8c8e1302025c31b064600d41908009003e074402540578d22191c21e802b0bf22ee2029c635177610f45e3404b8c0e1ab4070869101ea26f2023c2d105ce0ba44f78a151c2a23aa01ac08f0092009405b403189ce0382015c5c505421972009c603062a1db2004c32106360024133804300262f3c03f806107fa2f42009c4870011002e1e3857a80130c6c1908a7500a22f3c190831b08322f6a003c0250a290016568829d1555000e01287208003181c02b8211000234840378441089200045bb800900ae17e40018f2d1649000e00190351749000e39a820d0dee1bfc5cc873d1c3613d474b8a670f2e002c0808b53144614c4215846308160f745c04001804a000c015805700de1104002804717ce007c0038d77007e004c69485c904361bec3ba85f907661bf43b786ff1c3613ac09080fd01fe1e4c0ca86430c822bb45298a510b92084412f86330002036c3b240139e9a0022003c0050012015c0378441004a00c4037844100ae00240028003008e10ec6b1801300562f9c2e4821b0bf200d45f3821b0dfe386c003811f031a04a201ac6f70e7a002c0818d6909ee2c24298842b08c6162c0724031855e3d34694400789a23c7a001c06f0882015c002843b1ac6007c0038d770012000c2e4801f006203ac05c8cab010e17242fc81bd03822f9c6948039040a09a47ac821b19ae1bdc3278dc301ae196c1b68c7f067e0c12018c0eb002a023436a8e3b031a06c40dc8be70ed600e4014821b01f623ba001c05700de11040028aed0062001c6bb843b1ac600242e485f904361bdc37d873d0eea012c0298be70a020ca418c80251a52335c71d808d006a32ac0018d6880a7012c02b85c900de11040028aed0062086c37d87750dee001c6bb843b1ac6002402985c915da00c410d86fb0eea1bfc70d86f70e7a084478f81031ad213dc01a80d904be0002029c73d00de11040028aed000e35dc21d8d630012015c2e484d109ae35a40128035816a3d540408f4f006a163414585111f95012e02b85c900de11040028aed0062086c0038009037a06e40e08be71aee2bb437f8e1b0096063412984d71ee635a4326818080970634090400780de1104002843b0012015c0038be700962bb4275819b031a0704694811b1be500d62fc857d0aee1a342988613085618c401a404b97ce13ac6b180eb01722f9c01c818d038234a408d8df0800f08e4004400580de10ec0048f1b000a368c0258057042239d427f84f517f6366c01c820d0e6a37c410e8d3f011a37aa002c00900ae17240028f1b1e5a39d400384f51b52135c08180531e123c6c2e740539e36012c74b80eb0116134427a80071b52040c0298d1f02c6057414581b101e208fc78440539e1208fc1218413191500160048057000a014c74b84f500ba03ac0444053800a0024029805d00ca083c5824065881639d427a8d7e80bb080c02b4053800a13ac02b8039009600242e4820100de0f246e48e750b3613d402e818f07ee014c00c806500d2048c10c8103041a109436687350ede18446544123960a321434c8245016a036411e405d801239d427a800500ae143402e8025011313ac04480391be23d346a2405d89d617240818645041a12fc39a87490c221e1c0df400580ae002479680051cea134427a8c0100ba2a0401281271be6048a093c6450dfa1dbc3c981239e9a2f6a02ecdc90b3639d40e68f26800b015c2e480091e5a080403785f907922fb402e8a811d2e03ac26884f51802191428780050dee1bf437a876f0bc62ec420982651e2e2f2a002c6450b92048c5ed8df1000a1e4a091c0eb02e60a8c00f902680bb0024796840b17d900260378445087636742248b9d0012022c02e8b0a811703ac0d4405d80de11142208d6f0012015c2248b9d003e0094018806d1b7636b42e48211081639d46c084d109f6))) (q (ReplayFast.packedGroup 6 0xb60fd846080570094015801f085100ae012802d0056007c1ad86bf0d8a415435c81a1074226ec4dc813f136e264c4de899d01be19dc2bf810d158e18cc1da402d805e00b2018c55d03d900be03386c305b900b6176802d00ce00ac00f89b905ce38544d2402d803e24d2015c02b0d86009400f80f68057007c4d2802b05a6007c459806700c500ae00f8988802701147808e97054637dc2ce85d7086a14f41c2400d8c7e23b2005cbdb0016108453a400b805a00ac0058013179e013c5e98f010b363c9c74b800d17ba11140e68bd88017004c5e78f010bae038474b800b0b363c9c33e85210b5e00345ee81cd17b21ab4316402b88362f52005c00b003e00ac033800d17ba00bc5ea84530876113c0ed809516362f4c5ec8e970ade2a2a017cbdb001a2f740758b1b08b211245e78bd3009e00b62048bd08057019c00f89b9001a2f7431a8bda8017002c53a4013882a2f6a006cbdb001629d480c8415179d002e2108bda800f01d403d8028800b0d9413540018002001402980651e76001420b802b0016014c009800d00ca00040038e070e2a1dd439487090d22171400f8057031a01bc1cd8cab0bf6184c16a8276800f00ac006800b00ca0dbc0038caa8057002c02980130d2217140328001000a00bc78884d10211004e00680530016000400280650056001c009836f1e76330a009c0131e221344032805300020014017810480270034024805300ca0004009802d010200c470387191c363d7c2c44031801a0194005800500560dbc0038419198500b60298001001600140178065020200ac200802d00aa00c407c82f31c0e0ce41b78007196a012c63b403189e600bc060402d878a040410386c90d9a1b943c387170059004e015806500a600140198000801b00ac0098001001a0194002800b00a601441918097006200ce79d8d74806310140cb810109e605dc0188af90832278c2018f2f1985004e015832300a2025c03280530016003400083d70d2213ac019400b80a2003418d900a800b00040328101001a00ac18d83090646014403f800515c200d456884f3001600dc52d801300de2b540c6844102ed00de08084590315002e006805106360014568832315c200040328101031601fc18d8005001a2aa42fd805115a20c8c57080010076019432381eb15b600ac01a844b08b2110456b8a5b15aa01240058ad91c162b8456884f3078a191c103818d037206c42c486e50e921bd478285dd0a1a0fac0a98ad280170124006800506360144568807f06462b84000803b00ca191c0f58adb0642082402e8e0a800b01fc028800100ca0404006802b06360c241918321001600145788087156e00ec14e836f0bf600dc0238059024a1b946e180f9034e09dc1788aa5056a0ce413081f480b32bc422c8a6b09a201a453e4047801a0c8c190831b0002019403f800b000a0144578802b02020c2401b85c7010900de0028ab706de0a740288af10202021c0c6819714d6012403b400580a2191c2e28691000a00ec27982c7087a00cc0b8818d14b21e3402487391f9a382c55740058d22191c0808aab000a10f41b7821309a213c453e81d300ae2b94575853b14ba063402c8576801701fc028800100ca0404006802b06360c2419183210016021c2e2869101120b1c0238aeb039600da044c18d00de391a043caf1161e11ac2e3817a8017002c029408589d205da029c00d06460144088400b80fe019400086470b8a1a44005878709d61972005c07f00a20194006802b000203e43a48e07000e002c52e8d7d00a62ba2005c6910c8e13cc0b8800b058e1e241c68775171629842f681450a622ea4531407f80a20194006802b00020c6c1918b1515be2bbc0428ab500fe0b1c2c486930dca1b9c58687490e6e375400380c50bda05142988ba9160d0216191802b001a2c54000805115de13cc032864706362b7c1b780311c0e29a438c80f90092386c3c3858902e206341cc82131c162bf203fc18d032e01bc5344053828a03140298ae4808f1a442e28065001a00ac000831b06122bac278843d1556004c1dc804680ef3e14705837b15fe11044ce406f80923b7a034c44b08822c0c0858afe806700cc0cb80e280cb0144184800d00ca2b0c20b8cd680cb0c240068421082a2aea02ec1b9011e14ec794810b013e16b403b40598092380404780a90169015e1ce8e0680a70acc2fc80851c261b84056404b84c22e1a016c4f3005900de27880370d1e038c6648b4f0566037a023c2c701c6191c017865d15de2b9457687890bf21dd415c4037806600bc01d8a5c806b17142e58d2a8063065c01981010c8e0dbc02c8124805b172c08086471ee100361b1826706b2394c021807f00b606da000c369005a0744190800d000200ac5418be908323032016c32306420384000802b181a00345418b27003e0374012867d118100ae1b2802501620f9a006c05100020c840958c0d082a2fa2004c587146d0006191832101c20024348800d00560004273800b8b8a1974730878a80030c841848001163200ac19180e10012002c58b84e70879002e190830900022c6401583d5001a002c19180e100121a4400f831b0bda0a34130802d054e13b429d8b22805b14c407085c50c0e19743c387890e921dd47b48b210a762c8c356845507a6011c4b7402b80560c8400080511639) (q (ReplayFast.packedGroup 6 0x9bc03083cb07ed0016002800d067a096a002c023000a063c0278e2c800b0014011c03b001a175436c86b5005e14cc011403b8c7a00340a18270805f38b431e86a30a660034288802f04b628ac024402f80ce00540068005064a0fa4361807500860154236807d1c1a00bc01d81ce809f019c00a800d0bca01ac5d086a30c7a1b0c01e847b00a60644138804f00390136006825a809309ac00b404585fa122201fc685072d00ee30082891fa211ea01cc22f06f900b67938e2102a500860fc826c802300ec4e980110d8a005c1ab80250886263406680a7045201ec0a78498802300344cb803b13a61b144d68011069a1af44eb40118076274c01f86c5004a22fc4c680df0022271c01086b7023a037c01d89d30d8a26b44ec80790abe0efc39986ef00720692010c03f01be00ec4e986c5004a263400889c70b66147c4e640118076274c36289ad002e10cc01686b7002200844ec8235077e09cc13e872f06e6267a01fc03b001e274a01dcfe5053614a44e3403980b602844dc4031865a193c1c74029831a06ba011cf27031e0fa2005c01f001622b200dc01f0495004e77d813908ce04b401d400d86ca005a005c99105d6265a004cf23001205840094009804a004c000800920323a5c268800d0c7e002c00f89b2801b003400480e6801b004c000800920323a5c268800d01ca002e0058a1b189a350c69f840f0072007c01885950b99004e74b813b008a014439f85d7066d002674b813b004a3c042eb8051066e00241b282a280133c042eb8051066e167400480450046006c0b18025008a11cc00984350a9a01d40c3401b809205ba004c00920463a5c02280231e02167400d8061007e00a4213804d01960eec0748ea50ec1013602280b6803711dc817876106260fca004c0511e02175c74b8045001213fc19b802506ca25da004cf010bae4064356801b009a3c0c004404d88363522004c009089e11445b54009809a002420d8d4a809b106c6a640098d1e002200dcd411a7a006c5b2404980c20122021c043009a05aa02ec3cd08d9016e05180a501bd00fe780859b1e4d00ee50f8234806309540614027807a11ea00ec2270761005e00b86bf003a007c5a480270c6200944ea801d003e0ba47c64027804e1b0c00b4027804a005c35f801f13aa3e4c00ec6c5002f009408780170d760fe200bc01f003a005c4a0401d80ba005e2968063003a005c1a8805c802f007c03181e100ca052c00e8349027638cc01f83bd115608c40138031002e037a018c01f112a04ec0b5806d013a00aa00ec06500c6078402d848107f2007c01d89411286007401880de803b007c4a1801d00d224e200ec14b003e3a746e78eaf003a24ea01dc0650296018c0f0801f00ba00ec172852711723a746e78eaf1176007625c801d02ea293c06f4065803e018c032806f00ba0b947ce406f80ca007c4e74069801e149401f406580ca018a018c03100d101961fc801f00ca01a6360803e80cb161402d88ab1c8207c2031c01f07f2018c36089aa80c7007c29789ae8077007c01d89b080bb007c47082e5135d016e02d83f9003e1b041fa802a80b70fe431f83f90d6a0fe402e86c100b5017633a8533005622ac02e8001074a175408a405d87f222ac36086bb0c0e007c3458933112a24f44a1894103d21564112875d0efa3224498824d01220a1411980310a56174c06f893703de04d40be8ef115e6154202dc3f90d7600745158533003e3a2c1438c1902b6046202cc037030a0bfc21182830701015e138805100b901560ea80828093016c23f404782aa145c0ef847a8067057c019400d8902003201fc8bd05ca24f2013c189003e02ba00dc45b0055006627d8f2a801f00940f78059004e003c1b2801906d20d641b181610aca15bc02a86b7003606cc18f8df703c2007474581f68037006c0008407038600fc3cc81e0807f07f433c81b6803300fc0d88df6801f07bc1ae80270b16003c02c8057053201540d1400f8d8207bc02c8027001e01942b2856f00ae245402a86b7004a006436286bd08f617b423e81ab1e4e07f43cc88c88033162c013400f804a00540078019029206b434a4027804a00540318027001e0064023402780b207bc01280ed00c6009c36086c5002a01940b485a1028e00fc014808d00910196012801502620564017402783de009400a81df00b6033c013406383de01640b0806303ba016c0da81c480c701640ae81611e0607bc01280ed0d7a1b0402a86b70a9a05e40bf806308e2205c0498e8b0b3a16b40978673039228b403280bf0ac2115a032c025002a01ec03a802e80c701640ae8f0303de0094076847f00ca01ec00e405580b207bc0128e97008a018c2b78ec700aa03b40ae806500d201d4069801308fd01a60f780591d2e15bc0318045004a015400a81b50a710196012801508ea01840174063826a3caa02cc1330d821b1402c816a80bb02cc02e840b08122bb202ec3d11aa501661b2802507f1015e09985b280ab009400a81ef0ade04d42d8854f02d605a401f8149028e0dd42528e390e7603b404d807280a705340f7802f01de0882027c6690975012e01284b080930afc4c6404782661a5201bc1e3006d00ee17282e71186019c4ec403781be0a7c03840358cc619b42114033943e079a017c1ef0d5100ae01586bb0056007c4dd86c11ef5) (ReplayFast.packedGroup 5 0xb8365002e0044009830302ae0afc116822b0046000400c800700aa000c36186c503f240a40048ca7005a0c3a001c015002e00440ab822b06060afc0118019000208b40098003066e0074019800f0d8d000e00a80130022005c011815704560c0c15f801905b6007c001800b000a0082005c01700220b6c18182bf0046055c1158019002a000c00f800b000b0014006400b802e004416d8303057e008c0ab822b00320054005800380020c0c00781fb000609f41d88030802b008c00b801102ae08b418182bf00261ad435c8021004a00d43378281002a000c00d40258026005c00886b500460004003815704560c0c15f801900f60b6c08987e11dae05b402585b30179008e00b801102ae08b400f827102d638840998325020e067c06f8eef02a20f5c80580290055006e295801a80271aec35f86bd00361d642948014802300440fd81f9005e00da008c0110d861aec36080368023007c0c986c50d7e09b2005c52f0035001e00b801f000e09c40118fd900be01ec008800b012a26cc0fd80d51d3637e404c80268023007c36281f9139627140a680130b61002e00f80110042002c2f78d17069a14b4293852f13520fec08b89aa804709ac000826e8033009400c40038006008a01ac0030069006e012801a801700940054029804a00a201bc02502cd00be01280c8804f000c0f34021804a23ca00ac02511b1002601284b28007009400a400180420004777802700aa000c0128015002e01d410f8157131a00cc35a80050bce002401b8059008a0dfa004c00906e10086010836913d90086000802f003e000c012801102ae0b143628020805f009c2368003004a1b0436182c102cd009e192832b02c23bbc012800302ae2634360803a803300540ac802e800b1b0400f86bb0d6a272c3608027000a0064238863e803300cc36080190afa39dc2bc40198d82009c1f8803900f600f478085d7004e019c00a83df00ba01440a690110a2e0afc00c8112807b00ac019800500ce02e43c740398d821aec36180671d3e059a019c01f0d761b040f7826c805f0104019402781ca001a011c07b03f601d40f3400d8d7619ea003c63f000b18f400380052032068a003c005001a015c0264005802e001c31e8004800f063c0114005801a00bc1a3800500ce005401c8dcf1bb6194400384230bfe009a003c00d0e22373c03380150baa1744828803d000e0cdc334847a805f0014033802f0bca01ac5d08f3503b2035435a80bb08f602643008015001a19d4312902b0baa04da017c023001a09bc0338015005e16942ff8e0d0c7a009c023403b827600fa017c00d04d61ad43254023801a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22923 : (runProg 6 (evenMask 217) (s22923,get4 s22923 0) p22923).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H4 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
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
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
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
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h44 h76 h86 h88 h90 h100 h102 h108 h116 h128
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u95 := (R u128 (R u127 Z3252 127) 128)
  have u64 := (R u128 Z3264 128)
  have good : Claims4 f s22923 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4312 u86 86),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z5660,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u36 Z1822 36),(R Z7160 u116 116),(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u113 Z2733 113)⟩,⟨⟨Z194,Z4720,Z194,Z194⟩,⟨Z1065,(R Z6745 u116 116),Z1065,Z1065⟩,⟨Z2030,(R Z7374 u116 116),Z2030,Z2030⟩,(R u44 Z3087 44)⟩,⟨⟨(R u1 Z414 1),(R (R Z5079 u86 86) u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1271 90),(R Z6866 u116 116),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2181,(R Z7640 u116 116),Z2181,Z2181⟩,Z3496⟩,⟨⟨(R u79 Z656 79),Z5308,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1497 u95 95) u125 125),(R Z7006 u116 116),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7791 u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4480 u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z913 u86 86),Z5747,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u44 (R u36 Z1838 36) 44),Z7189,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,(R (R Z2802 u86 86) u102 102)⟩,⟨⟨Z261,Z4779,Z261,Z261⟩,⟨(R u24 Z1087 24),Z6775,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R u36 Z2048 36),(R Z7441 u116 116),(R u36 Z2048 36),(R u36 Z2048 36)⟩,(R u128 Z3216 128)⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z5147,(R (R Z482 u12 12) u26 26),(R (R Z482 u12 12) u26 26)⟩,⟨(R u90 Z1328 90),Z6895,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u44 Z2245 44),Z7687,(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3591⟩,⟨⟨Z694,(R Z5361 u86 86),Z694,Z694⟩,⟨(R u90 Z1527 90),Z7033,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2528 113),(R Z7830 u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4544,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z971 24),Z5848,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z1930,Z7234,Z1930,Z1930⟩,(R u49 Z2914 49)⟩,⟨⟨(R u15 Z317 15),(R Z4797 u86 86),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),Z6814,(R (R (R Z1180 u88 88) u95 95) u119 119),(R (R (R Z1180 u88 88) u95 95) u119 119)⟩,⟨Z2108,Z7484,Z2108,Z2108⟩,(R u128 (R u127 Z3298 127) 128)⟩,⟨⟨Z512,(R Z5206 u86 86),Z512,Z512⟩,⟨(R Z1388 u95 95),(R Z6929 u116 116),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R (R Z2342 u111 111) u125 125),Z7716,(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,Z3675⟩,⟨⟨Z717,(R Z5394 u86 86),Z717,Z717⟩,⟨(R u128 Z1645 128),Z7099,(R u128 Z1645 128),(R u128 Z1645 128)⟩,(R u49 Z2544 49),Z4146⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4652,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z998,Z6723,Z998,Z998⟩,⟨Z1948,Z7263,Z1948,Z1948⟩,(R u90 Z2995 90)⟩,⟨⟨Z375,Z4857,Z375,Z375⟩,⟨(R u24 Z1197 24),Z6838,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨(R u44 Z2147 44),(R Z7602 u116 116),(R u44 Z2147 44),(R u44 Z2147 44)⟩,Z3380⟩,⟨⟨(R u76 Z605 76),Z5261,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u90 Z1431 90),Z6982,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2368,Z7746,Z2368,Z2368⟩,Z3762⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),(R Z5455 u102 102),(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨(R (R Z1761 u100 100) u102 102),Z7129,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,(R u49 Z2598 49),Z4246⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4328,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z5705,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u44 (R u36 Z1826 36) 44),Z7168,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,Z2762⟩,⟨⟨(R u65 Z221 65),Z4751,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1072 u86 86),Z6749,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2034,(R Z7395 u116 116),Z2034,Z2034⟩,(R u63 Z3128 63)⟩,⟨⟨(R u65 Z434 65),(R Z5085 u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1316 90),Z6873,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R Z2186 u108 108),Z7645,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3521⟩,⟨⟨(R u79 Z660 79),(R (R Z5318 u86 86) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1503,Z7010,Z1503,Z1503⟩,⟨(R Z2478 u64 64),Z7799,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3845⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4502,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z948,(R Z5792 u102 102),Z948,Z948⟩,⟨Z1896,Z7193,Z1896,Z1896⟩,(R u63 Z2814 63)⟩,⟨⟨Z268,Z4783,Z268,Z268⟩,⟨(R u24 Z1091 24),Z6782,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2066,Z7446,Z2066,Z2066⟩,Z3222⟩,⟨⟨(R u76 Z486 76),Z5190,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u90 Z1333 90),Z6900,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u44 (R u36 Z2253 36) 44),(R Z7694 u116 116),(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,Z3601⟩,⟨⟨Z702,(R Z5367 u86 86),Z702,Z702⟩,⟨Z1536,Z7040,Z1536,Z1536⟩,⟨(R u113 Z2532 113),(R Z7841 u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4593 u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z975 24),Z5957,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z1934,Z7239,Z1934,Z1934⟩,(R u49 Z2929 49)⟩,⟨⟨(R u79 Z334 79),Z4806,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u24 Z1185 24),Z6819,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2131,Z7578,Z2131,Z2131⟩,Z3317⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z5213 u102 102),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1394,Z6939,Z1394,Z1394⟩,⟨(R (R Z2347 u111 111) u125 125),(R Z7727 u116 116),(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,Z3697⟩,⟨⟨Z721,(R Z5401 u86 86),Z721,Z721⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7106,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2548 49),Z4168⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4676,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1017 u88 88),Z6729,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z1998,Z7276,Z1998,Z1998⟩,(R u90 Z3006 90)⟩,⟨⟨Z390,(R Z4874 u102 102),Z390,Z390⟩,⟨(R u24 Z1201 24),Z6842,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R u44 Z2151 44),Z7608,(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3418⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z5266,(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z6989 u116 116),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2381,(R Z7756 u116 116),Z2381,Z2381⟩,Z3769⟩,⟨⟨(R u15 Z766 15),Z5462,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u36 Z1770 36),Z7135,(R u36 Z1770 36),(R u36 Z1770 36)⟩,Z2652,(R Z4270 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4354,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z864,(R Z5722 u102 102),Z864,Z864⟩,⟨(R u36 Z1830 36),Z7172,(R u36 Z1830 36),(R u36 Z1830 36)⟩,Z2773⟩,⟨⟨(R u65 Z232 65),Z4765,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1078 24),Z6754,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2040,Z7424,Z2040,Z2040⟩,Z3195⟩,⟨⟨(R u65 Z446 65),Z5127,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1320 90),(R Z6881 u116 116),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2230,(R Z7657 u116 116),Z2230,Z2230⟩,Z3546⟩,⟨⟨Z677,(R Z5341 u86 86),Z677,Z677⟩,⟨Z1510,Z7015,Z1510,Z1510⟩,⟨(R u49 Z2510 49),Z7806,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4520 u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z960,(R Z5800 u102 102),Z960,Z960⟩,⟨(R Z1919 u102 102),Z7217,(R Z1919 u102 102),(R Z1919 u102 102)⟩,Z2859⟩,⟨⟨Z284,(R Z4788 u86 86),Z284,Z284⟩,⟨Z1095,Z6786,Z1095,Z1095⟩,⟨(R (R Z2079 u100 100) u102 102),Z7454,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,(R (R u63 Z3247 63) u64 64)⟩,⟨⟨(R u76 Z496 76),(R Z5196 u86 86),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u90 Z1337 90),Z6906,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2295,Z7698,Z2295,Z2295⟩,Z3615⟩,⟨⟨Z706,(R Z5372 u86 86),Z706,Z706⟩,⟨(R Z1550 u86 86),(R Z7065 u116 116),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2536 113),(R Z7852 u116 116),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z4008⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4604 u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z981 24),(R Z6557 u116 116),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z1939,Z7246,Z1939,Z1939⟩,(R u113 Z2958 113)⟩,⟨⟨(R u79 Z343 79),Z4812,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u24 Z1189 24),Z6829,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2136,Z7590,Z2136,Z2136⟩,Z3325⟩,⟨⟨(R u79 Z551 79),Z5218,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1412,Z6962,Z1412,Z1412⟩,⟨Z2351,Z7734,Z2351,Z2351⟩,Z3733⟩,⟨⟨(R u15 Z732 15),(R Z5407 u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7119,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2572 113),(R Z4190 u86 86)⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4686,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R (R Z1022 u88 88) u116 116),Z6735,(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨Z2004,(R Z7290 u116 116),Z2004,Z2004⟩,(R u90 Z3011 90)⟩,⟨⟨(R Z400 u88 88),Z4898,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1256 u26 26),Z6847,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2155,Z7614,Z2155,Z2155⟩,Z3458⟩,⟨⟨(R u15 Z619 15),Z5288,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1470,Z6994,Z1470,Z1470⟩,⟨Z2390,Z7764,Z2390,Z2390⟩,Z3794⟩,⟨⟨(R u79 Z786 79),Z5485,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1808,Z7148,Z1808,Z1808⟩,(R u36 Z2666 36),(R Z4288 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4362,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z888 u26 26),Z5732,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u36 Z1834 36),Z7181,(R u36 Z1834 36),(R u36 Z1834 36)⟩,Z2778⟩,⟨⟨(R u65 Z239 65),Z4773,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1082,Z6760,Z1082,Z1082⟩,⟨Z2044,Z7434,Z2044,Z2044⟩,(R Z3200 u64 64)⟩,⟨⟨(R u65 Z452 65),Z5137,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 Z1324 90),Z6888,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R (R (R Z2240 u108 108) u111 111) u123 123),(R Z7682 u116 116),(R (R (R Z2240 u108 108) u111 111) u123 123),(R (R (R Z2240 u108 108) u111 111) u123 123)⟩,Z3560⟩,⟨⟨Z689,(R Z5350 u86 86),Z689,Z689⟩,⟨Z1520,(R Z7024 u116 116),Z1520,Z1520⟩,⟨(R u49 Z2524 49),(R Z7816 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4536,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z966,(R Z5816 u102 102),Z966,Z966⟩,⟨Z1925,Z7221,Z1925,Z1925⟩,(R u24 Z2878 24)⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4793 u86 86),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1167,Z6807,Z1167,Z1167⟩,⟨Z2083,(R Z7465 u116 116),Z2083,Z2083⟩,(R u128 (R u127 Z3294 127) 128)⟩,⟨⟨(R u76 Z500 76),(R Z5202 u86 86),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1341,Z6910,Z1341,Z1341⟩,⟨Z2319,(R Z7709 u116 116),Z2319,Z2319⟩,Z3639⟩,⟨⟨Z712,(R (R Z5387 u86 86) u102 102),Z712,Z712⟩,⟨(R u63 (R u15 Z1573 15) 63),Z7074,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u113 Z2540 113),Z4044⟩⟩,⟨⟨⟨Z113,(R Z4620 u102 102),Z113,Z113⟩,⟨Z986,Z6716,Z986,Z986⟩,⟨Z1943,(R Z7254 u116 116),Z1943,Z1943⟩,(R Z2988 u26 26)⟩,⟨⟨Z353,Z4852,Z353,Z353⟩,⟨(R u24 Z1193 24),Z6833,(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2141,Z7596,Z2141,Z2141⟩,Z3345⟩,⟨⟨(R u76 Z593 76),Z5240,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z6973,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2362,Z7741,Z2362,Z2362⟩,Z3756⟩,⟨⟨(R u79 Z744 79),(R Z5416 u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1737,Z7124,Z1737,Z1737⟩,(R u113 Z2576 113),Z4210⟩⟩,⟨⟨⟨Z179,Z4700,Z179,Z179⟩,⟨Z1046,Z6739,Z1046,Z1046⟩,⟨(R Z2025 u111 111),Z7322,(R Z2025 u111 111),(R Z2025 u111 111)⟩,(R u63 Z3035 63)⟩,⟨⟨(R Z405 u88 88),Z5062,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u90 Z1264 90),Z6854,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2169,Z7622,Z2169,Z2169⟩,Z3489⟩,⟨⟨(R u79 Z645 79),Z5296,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1490,Z6999,Z1490,Z1490⟩,⟨(R Z2398 u102 102),Z7768,(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3816⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z5507,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1817,Z7154,Z1817,Z1817⟩,(R u49 Z2706 49),(R Z4300 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4318,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5661,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u44 (R u36 Z1823 36) 44),Z7161,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,(R u113 Z2745 113)⟩,⟨⟨(R u1 Z200 1),Z4724,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1069,Z6746,Z1069,Z1069⟩,⟨(R u36 Z2031 36),(R Z7380 u116 116),(R u36 Z2031 36),(R u36 Z2031 36)⟩,(R u44 Z3091 44)⟩,⟨⟨(R u1 Z415 1),(R Z5081 u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1273,Z6868,Z1273,Z1273⟩,⟨Z2182,Z7641,Z2182,Z2182⟩,Z3500⟩,⟨⟨(R u79 Z657 79),Z5310,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1499 u95 95) u125 125),Z7007,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7792,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4488,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z936,Z5749,Z936,Z936⟩,⟨Z1873,Z7190,Z1873,Z1873⟩,(R (R Z2803 u86 86) u102 102)⟩,⟨⟨Z262,Z4780,Z262,Z262⟩,⟨(R u24 Z1088 24),(R Z6776 u116 116),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2050,Z7442,Z2050,Z2050⟩,(R u128 Z3218 128)⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R Z5163 u102 102),(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨(R u90 Z1329 90),Z6897,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R u44 (R u36 Z2247 36) 44),Z7688,(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,Z3595⟩,⟨⟨Z695,(R Z5362 u86 86),Z695,Z695⟩,⟨Z1529,(R Z7034 u116 116),Z1529,Z1529⟩,⟨(R u113 Z2529 113),(R Z7831 u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4548,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z972,Z5850,Z972,Z972⟩,⟨Z1931,(R Z7235 u116 116),Z1931,Z1931⟩,(R u49 Z2917 49)⟩,⟨⟨(R u15 Z320 15),(R Z4798 u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z6815 u116 116),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨Z2110,(R Z7486 u116 116),Z2110,Z2110⟩,(R u128 (R u127 Z3299 127) 128)⟩,⟨⟨(R u15 Z530 15),(R Z5207 u86 86),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R (R Z1389 u95 95) u123 123),Z6935,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R Z2343 u111 111),Z7717,(R Z2343 u111 111),(R Z2343 u111 111)⟩,Z3680⟩,⟨⟨Z718,(R Z5397 u86 86),Z718,Z718⟩,⟨(R (R Z1653 u88 88) u95 95),Z7100,(R (R Z1653 u88 88) u95 95),(R (R Z1653 u88 88) u95 95)⟩,(R u49 Z2545 49),Z4148⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4660,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z999,Z6725,Z999,Z999⟩,⟨Z1977,(R Z7269 u116 116),Z1977,Z1977⟩,(R u90 Z2998 90)⟩,⟨⟨Z380,Z4858,Z380,Z380⟩,⟨(R u24 Z1198 24),Z6839,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R u44 Z2148 44),Z7604,(R u44 Z2148 44),(R u44 Z2148 44)⟩,Z3395⟩,⟨⟨(R u76 Z608 76),Z5262,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z6983,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2375,(R Z7751 u116 116),Z2375,Z2375⟩,Z3763⟩,⟨⟨(R u15 Z760 15),Z5457,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1762 u100 100),Z7131,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u49 Z2610 49),(R Z4254 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4334 u102 102),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5707,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u44 (R u36 Z1827 36) 44),Z7169,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,Z2767⟩,⟨⟨(R u65 Z225 65),(R Z4752 u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1074 u86 86),Z6751,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u36 Z2035 36),(R Z7396 u116 116),(R u36 Z2035 36),(R u36 Z2035 36)⟩,(R u63 Z3140 63)⟩,⟨⟨(R u65 Z437 65),(R Z5086 u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1317 90),(R Z6878 u116 116),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2188 u108 108),(R Z7649 u116 116),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3522⟩,⟨⟨Z669,(R Z5323 u86 86),Z669,Z669⟩,⟨Z1504,Z7012,Z1504,Z1504⟩,⟨(R u128 Z2494 128),(R Z7800 u116 116),(R u128 Z2494 128),(R u128 Z2494 128)⟩,Z3847⟩⟩,⟨⟨⟨Z35,Z4504,Z35,Z35⟩,⟨Z949,(R Z5793 u102 102),Z949,Z949⟩,⟨Z1897,Z7195,Z1897,Z1897⟩,(R u63 Z2815 63)⟩,⟨⟨Z270,(R Z4784 u86 86),Z270,Z270⟩,⟨(R u24 Z1092 24),Z6783,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2076,(R Z7450 u116 116),Z2076,Z2076⟩,Z3223⟩,⟨⟨(R u90 (R u76 Z488 76) 90),Z5192,(R u90 (R u76 Z488 76) 90),(R u90 (R u76 Z488 76) 90)⟩,⟨(R u90 Z1334 90),Z6901,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u44 Z2254 44),Z7695,(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3602⟩,⟨⟨Z703,(R Z5369 u86 86),Z703,Z703⟩,⟨(R u90 Z1538 90),(R Z7050 u116 116),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2533 113),(R Z7849 u116 116),(R u113 Z2533 113),(R u113 Z2533 113)⟩,(R Z3986 u86 86)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4596 u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z976 24),Z5959,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z1936,Z7240,Z1936,Z1936⟩,(R u49 Z2932 49)⟩,⟨⟨(R u79 Z335 79),Z4809,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u24 Z1186 24),Z6820,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2133,Z7582,Z2133,Z2133⟩,Z3320⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z5214,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1399,(R Z6943 u116 116),Z1399,Z1399⟩,⟨Z2348,(R Z7730 u116 116),Z2348,Z2348⟩,Z3703⟩,⟨⟨Z722,(R Z5404 u86 86),Z722,Z722⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7115 u116 116),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2549 49),Z4176⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4678,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1018 u88 88) u116 116),Z6730,(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z1999,(R Z7280 u116 116),Z1999,Z1999⟩,(R u90 Z3007 90)⟩,⟨⟨Z392,(R Z4875 u102 102),Z392,Z392⟩,⟨(R u24 Z1202 24),Z6844,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u44 Z2152 44),(R Z7609 u116 116),(R u44 Z2152 44),(R u44 Z2152 44)⟩,Z3420⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z5267,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u76 Z1437 76),Z6990,(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2384,Z7757,Z2384,Z2384⟩,Z3771⟩,⟨⟨(R u15 Z767 15),Z5463,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u36 Z1773 36),Z7136,(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R u36 Z2655 36),(R Z4272 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4356,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z885 u26 26),(R Z5723 u102 102),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u36 Z1831 36),Z7176,(R u36 Z1831 36),(R u36 Z1831 36)⟩,Z2775⟩,⟨⟨(R u65 Z233 65),Z4767,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1079 24),Z6755,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u36 Z2041 36),Z7425,(R u36 Z2041 36),(R u36 Z2041 36)⟩,Z3196⟩,⟨⟨(R u65 Z447 65),Z5134,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 Z1321 90),(R Z6882 u116 116),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R (R (R Z2236 u108 108) u111 111) u123 123),(R Z7664 u116 116),(R (R (R Z2236 u108 108) u111 111) u123 123),(R (R (R Z2236 u108 108) u111 111) u123 123)⟩,Z3553⟩,⟨⟨Z682,(R (R Z5343 u86 86) u102 102),Z682,Z682⟩,⟨Z1514,Z7018,Z1514,Z1514⟩,⟨(R u49 Z2511 49),(R Z7812 u116 116),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4524,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z961,(R Z5805 u102 102),Z961,Z961⟩,⟨(R Z1920 u102 102),Z7218,(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u24 Z2863 24)⟩,⟨⟨(R Z294 u86 86),(R (R Z4790 u86 86) u102 102),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1096,(R Z6790 u116 116),Z1096,Z1096⟩,⟨(R Z2080 u102 102),(R Z7458 u116 116),(R Z2080 u102 102),(R Z2080 u102 102)⟩,(R u128 (R u127 Z3291 127) 128)⟩,⟨⟨(R u90 (R u76 Z497 76) 90),(R Z5197 u86 86),(R u90 (R u76 Z497 76) 90),(R u90 (R u76 Z497 76) 90)⟩,⟨(R u90 Z1338 90),Z6907,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2300,(R Z7702 u116 116),Z2300,Z2300⟩,Z3618⟩,⟨⟨Z707,(R (R Z5382 u86 86) u102 102),Z707,Z707⟩,⟨(R u63 (R u15 Z1563 15) 63),Z7067,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u113 Z2537 113),Z4028⟩⟩,⟨⟨⟨Z88,(R Z4608 u102 102),Z88,Z88⟩,⟨(R u24 Z982 24),(R Z6559 u116 116),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z1940,Z7248,Z1940,Z1940⟩,Z2965⟩,⟨⟨(R u79 Z344 79),Z4838,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u24 Z1190 24),Z6830,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R u44 Z2138 44),Z7591,(R u44 Z2138 44),(R u44 Z2138 44)⟩,Z3326⟩,⟨⟨(R u79 Z555 79),Z5219,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1418 u12 12) u26 26),(R Z6968 u116 116),(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨Z2354,(R Z7738 u116 116),Z2354,Z2354⟩,Z3735⟩,⟨⟨(R u15 Z741 15),(R Z5412 u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7120,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2573 113),(R Z4192 u86 86)⟩⟩,⟨⟨⟨Z173,Z4688,Z173,Z173⟩,⟨Z1023,Z6736,Z1023,Z1023⟩,⟨Z2007,(R Z7291 u116 116),Z2007,Z2007⟩,Z3012⟩,⟨⟨(R Z402 u88 88),Z4901,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1259 u26 26),Z6848,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2156,(R Z7615 u116 116),Z2156,Z2156⟩,Z3460⟩,⟨⟨(R u15 Z621 15),Z5289,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1471,Z6995,Z1471,Z1471⟩,⟨Z2393,Z7765,Z2393,Z2393⟩,Z3810⟩,⟨⟨(R u79 Z787 79),Z5491,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1813 u100 100),(R Z7149 u116 116),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u36 Z2667 36),(R Z4292 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4366,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z889 u26 26),Z5735,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u44 (R u36 Z1835 36) 44),Z7184,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,Z2779⟩,⟨⟨Z244,(R Z4775 u102 102),Z244,Z244⟩,⟨Z1083,(R Z6761 u116 116),Z1083,Z1083⟩,⟨Z2045,Z7435,Z2045,Z2045⟩,(R Z3201 u64 64)⟩,⟨⟨Z455,Z5144,Z455,Z455⟩,⟨(R u90 Z1325 90),Z6890,(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R (R Z2241 u111 111) u123 123),Z7684,(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,Z3561⟩,⟨⟨Z690,(R Z5352 u86 86),Z690,Z690⟩,⟨(R Z1522 u26 26),Z7026,(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R u113 Z2525 113),(R Z7820 u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4538,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z967,Z5832,Z967,Z967⟩,⟨Z1927,(R Z7224 u116 116),Z1927,Z1927⟩,(R Z2880 u64 64)⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4794 u86 86),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R (R Z1176 u88 88) u95 95),Z6808,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2084,(R Z7471 u116 116),Z2084,Z2084⟩,(R u128 (R u127 Z3295 127) 128)⟩,⟨⟨(R u90 (R u76 Z501 76) 90),(R Z5203 u86 86),(R u90 (R u76 Z501 76) 90),(R u90 (R u76 Z501 76) 90)⟩,⟨Z1343,(R Z6914 u116 116),Z1343,Z1343⟩,⟨Z2326,Z7710,Z2326,Z2326⟩,Z3641⟩,⟨⟨Z714,(R (R Z5388 u86 86) u102 102),Z714,Z714⟩,⟨Z1606,(R Z7079 u116 116),Z1606,Z1606⟩,Z2541,Z4046⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4628,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z987 24),Z6720,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z1944,Z7255,Z1944,Z1944⟩,(R Z2989 u26 26)⟩,⟨⟨(R u24 Z359 24),Z4853,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u24 Z1194 24),Z6835,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2144,Z7597,Z2144,Z2144⟩,Z3352⟩,⟨⟨(R u76 Z594 76),Z5255,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1425,Z6974,Z1425,Z1425⟩,⟨Z2363,Z7742,Z2363,Z2363⟩,Z3758⟩,⟨⟨(R u79 Z747 79),(R Z5417 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1758,(R Z7125 u116 116),Z1758,Z1758⟩,(R u113 Z2577 113),Z4228⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4712,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1048,Z6740,Z1048,Z1048⟩,⟨(R (R Z2027 u111 111) u119 119),Z7339,(R (R Z2027 u111 111) u119 119),(R (R Z2027 u111 111) u119 119)⟩,Z3071⟩,⟨⟨Z406,Z5070,Z406,Z406⟩,⟨(R u90 Z1265 90),(R Z6860 u116 116),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2171,(R Z7627 u116 116),Z2171,Z2171⟩,Z3491⟩,⟨⟨(R u79 Z646 79),Z5299,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1494 u95 95),Z7000,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R Z2399 u102 102),Z7774,(R Z2399 u102 102),(R Z2399 u102 102)⟩,Z3817⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z5601,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u36 Z1819 36),(R Z7155 u116 116),(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R u49 Z2707 49),(R Z4302 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4322,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5662,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u36 Z1824 36),Z7162,(R u36 Z1824 36),(R u36 Z1824 36)⟩,(R (R Z2750 u119 119) u125 125)⟩,⟨⟨(R u1 Z201 1),Z4728,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1070 u86 86),Z6747,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2032,(R Z7385 u116 116),Z2032,Z2032⟩,(R (R (R Z3121 u108 108) u116 116) u123 123)⟩,⟨⟨(R u1 Z424 1),(R Z5082 u86 86),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1287,(R Z6871 u116 116),Z1287,Z1287⟩,⟨(R Z2184 u108 108),Z7643,(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3517⟩,⟨⟨(R u79 Z658 79),Z5311,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1500,Z7008,Z1500,Z1500⟩,⟨Z2454,(R Z7794 u116 116),Z2454,Z2454⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4492,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z939,Z5750,Z939,Z939⟩,⟨Z1880,Z7191,Z1880,Z1880⟩,(R (R Z2804 u86 86) u102 102)⟩,⟨⟨Z263,Z4781,Z263,Z263⟩,⟨(R u24 Z1089 24),Z6778,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2064,Z7444,Z2064,Z2064⟩,(R u128 Z3219 128)⟩,⟨⟨(R Z484 u26 26),Z5177,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u90 Z1331 90),(R Z6898 u116 116),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u44 Z2248 44),Z7690,(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3596⟩,⟨⟨Z696,(R (R Z5364 u86 86) u102 102),Z696,Z696⟩,⟨(R u90 Z1532 90),(R Z7035 u116 116),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2530 113),(R Z7837 u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4550,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z973,Z5869,Z973,Z973⟩,⟨Z1932,Z7236,Z1932,Z1932⟩,(R u49 Z2920 49)⟩,⟨⟨(R u79 Z328 79),Z4801,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u24 Z1183 24),Z6816,(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2113,(R Z7487 u116 116),Z2113,Z2113⟩,(R u128 (R u127 Z3300 127) 128)⟩,⟨⟨(R u15 Z531 15),Z5210,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1390 u95 95) u123 123),Z6936,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R (R Z2344 u111 111) u125 125),(R Z7720 u116 116),(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,Z3684⟩,⟨⟨Z719,(R Z5399 u86 86),Z719,Z719⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7101,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2546 49),(R Z4156 u102 102)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4668,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1004,Z6727,Z1004,Z1004⟩,⟨Z1978,Z7270,Z1978,Z1978⟩,Z3003⟩,⟨⟨Z383,(R Z4872 u102 102),Z383,Z383⟩,⟨(R u24 Z1199 24),Z6840,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R u44 Z2149 44),Z7605,(R u44 Z2149 44),(R u44 Z2149 44)⟩,Z3412⟩,⟨⟨(R u76 Z612 76),Z5264,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R u90 (R u76 Z1434 76) 90),Z6985,(R u90 (R u76 Z1434 76) 90),(R u90 (R u76 Z1434 76) 90)⟩,⟨Z2378,Z7752,Z2378,Z2378⟩,Z3764⟩,⟨⟨(R u15 Z761 15),Z5460,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1763 u102 102),Z7133,(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u113 Z2636 113),(R Z4264 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4342,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5717 u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u36 Z1828 36),(R Z7170 u116 116),(R u36 Z1828 36),(R u36 Z1828 36)⟩,Z2768⟩,⟨⟨(R u65 Z226 65),Z4753,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1075,Z6752,Z1075,Z1075⟩,⟨(R u36 Z2036 36),Z7413,(R u36 Z2036 36),(R u36 Z2036 36)⟩,Z3177⟩,⟨⟨(R u65 Z440 65),Z5091,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1318 90),Z6879,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2189,Z7650,Z2189,Z2189⟩,Z3524⟩,⟨⟨Z671,(R Z5324 u86 86),Z671,Z671⟩,⟨Z1508,(R Z7013 u116 116),Z1508,Z1508⟩,⟨Z2495,Z7801,Z2495,Z2495⟩,Z3848⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4508,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z950,(R Z5796 u102 102),Z950,Z950⟩,⟨Z1912,(R Z7199 u116 116),Z1912,Z1912⟩,(R u63 Z2824 63)⟩,⟨⟨Z272,(R Z4786 u86 86),Z272,Z272⟩,⟨Z1093,Z6784,Z1093,Z1093⟩,⟨(R (R Z2077 u100 100) u102 102),Z7451,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,(R Z3228 u125 125)⟩,⟨⟨(R u76 Z489 76),(R Z5193 u86 86),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u90 Z1335 90),Z6902,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u44 (R u36 Z2256 36) 44),Z7696,(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,Z3613⟩,⟨⟨Z704,(R Z5370 u86 86),Z704,Z704⟩,⟨(R u90 Z1539 90),Z7052,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2534 113),(R Z7850 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3992⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4597 u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z977 24),Z6025,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z1937,Z7241,Z1937,Z1937⟩,(R u113 Z2946 113)⟩,⟨⟨(R u79 Z340 79),Z4810,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u24 Z1187 24),(R Z6826 u116 116),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2134,Z7588,Z2134,Z2134⟩,Z3323⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z5215,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1401,Z6944,Z1401,Z1401⟩,⟨Z2349,(R Z7731 u116 116),Z2349,Z2349⟩,Z3704⟩,⟨⟨Z723,(R Z5405 u86 86),Z723,Z723⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7117,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2550 49),Z4180⟩⟩,⟨⟨⟨Z141,Z4680,Z141,Z141⟩,⟨(R (R Z1019 u88 88) u116 116),Z6731,(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z2001,(R Z7287 u116 116),Z2001,Z2001⟩,(R u90 Z3009 90)⟩,⟨⟨Z394,Z4879,Z394,Z394⟩,⟨(R u24 Z1204 24),(R Z6845 u116 116),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2153,Z7611,Z2153,Z2153⟩,Z3452⟩,⟨⟨(R (R u76 Z616 76) u108 108),(R Z5282 u102 102),(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨Z1447,Z6992,Z1447,Z1447⟩,⟨Z2386,Z7758,Z2386,Z2386⟩,Z3773⟩,⟨⟨(R u15 Z768 15),(R Z5478 u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u36 Z1774 36),(R Z7142 u116 116),(R u36 Z1774 36),(R u36 Z1774 36)⟩,Z2656,(R (R Z4280 u86 86) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4358,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z886 u26 26),(R Z5724 u102 102),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R u44 (R u36 Z1832 36) 44),Z7178,(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,Z2776⟩,⟨⟨(R u65 Z237 65),(R Z4768 u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 Z1080 24),Z6756,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R u36 Z2042 36),Z7427,(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R Z3198 u64 64)⟩,⟨⟨(R u65 Z449 65),Z5135,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1322 90),Z6883,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R (R Z2237 u108 108) u111 111),Z7665,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,Z3557⟩,⟨⟨Z683,(R Z5345 u86 86),Z683,Z683⟩,⟨Z1515,(R Z7019 u116 116),Z1515,Z1515⟩,⟨(R u49 Z2515 49),Z7813,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4528,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z964,(R Z5811 u102 102),Z964,Z964⟩,⟨(R Z1922 u102 102),Z7219,(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u24 Z2872 24)⟩,⟨⟨(R Z295 u102 102),(R Z4791 u86 86),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1129,Z6791,Z1129,Z1129⟩,⟨(R Z2081 u100 100),Z7459,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u128 (R u127 Z3292 127) 128)⟩,⟨⟨(R u76 Z498 76),(R (R Z5199 u86 86) u102 102),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u90 Z1339 90),Z6908,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2317,Z7703,Z2317,Z2317⟩,Z3620⟩,⟨⟨Z710,(R (R Z5385 u86 86) u102 102),Z710,Z710⟩,⟨(R u63 (R u15 Z1569 15) 63),Z7069,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u113 Z2538 113),Z4036⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4612 u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z983 24),Z6713,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z1941,Z7249,Z1941,Z1941⟩,Z2977⟩,⟨⟨(R u79 Z346 79),Z4846,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u24 Z1191 24),Z6831,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R u44 Z2139 44),Z7593,(R u44 Z2139 44),(R u44 Z2139 44)⟩,Z3327⟩,⟨⟨(R u79 Z556 79),Z5220,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u90 Z1421 90),Z6971,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2356,Z7739,Z2356,Z2356⟩,Z3738⟩,⟨⟨(R u79 Z742 79),(R Z5413 u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1712,Z7121,Z1712,Z1712⟩,(R u113 Z2574 113),Z4194⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4692,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1025,Z6737,Z1025,Z1025⟩,⟨Z2010,Z7292,Z2010,Z2010⟩,(R u63 Z3023 63)⟩,⟨⟨(R Z403 u88 88),Z4902,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R Z1260 u26 26),Z6849,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2167,Z7617,Z2167,Z2167⟩,Z3465⟩,⟨⟨(R u15 Z622 15),Z5294,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1478,Z6997,Z1478,Z1478⟩,⟨(R Z2395 u102 102),(R Z7766 u116 116),(R Z2395 u102 102),(R Z2395 u102 102)⟩,Z3813⟩,⟨⟨(R u79 Z788 79),Z5503,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1814 u100 100),Z7150,(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2669,(R Z4296 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4470,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u90 Z904 90),Z5736,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R u44 (R u36 Z1836 36) 44),(R Z7185 u116 116),(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,(R Z2800 u102 102)⟩,⟨⟨Z247,Z4777,Z247,Z247⟩,⟨Z1085,Z6762,Z1085,Z1085⟩,⟨Z2046,Z7436,Z2046,Z2046⟩,(R u128 Z3214 128)⟩,⟨⟨Z459,Z5145,Z459,Z459⟩,⟨(R u90 Z1326 90),Z6891,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u44 Z2243 44),(R Z7685 u116 116),(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3585⟩,⟨⟨Z691,(R (R Z5354 u86 86) u102 102),Z691,Z691⟩,⟨(R Z1525 u26 26),(R Z7031 u116 116),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u113 Z2526 113),(R Z7827 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4540,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z969,Z5839,Z969,Z969⟩,⟨Z1928,Z7227,Z1928,Z1928⟩,(R u128 Z2899 128)⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z4795 u86 86),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),Z6810,(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R (R Z1177 u88 88) u95 95) u119 119)⟩,⟨Z2105,Z7472,Z2105,Z2105⟩,(R u128 (R u127 Z3296 127) 128)⟩,⟨⟨(R u90 Z502 90),(R Z5204 u86 86),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1369,Z6915,Z1369,Z1369⟩,⟨Z2330,Z7714,Z2330,Z2330⟩,Z3661⟩,⟨⟨Z715,(R (R Z5389 u86 86) u102 102),Z715,Z715⟩,⟨(R u24 Z1617 24),Z7097,(R u24 Z1617 24),(R u24 Z1617 24)⟩,(R u49 Z2542 49),(R Z4128 u86 86)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4636,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z988 24),Z6721,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z1945,Z7258,Z1945,Z1945⟩,(R Z2990 u26 26)⟩,⟨⟨(R u24 Z365 24),Z4855,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u24 Z1195 24),(R Z6836 u116 116),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2145,Z7599,Z2145,Z2145⟩,Z3375⟩,⟨⟨(R u76 Z599 76),(R Z5259 u102 102),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u76 Z1426 76),(R Z6979 u116 116),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2364,Z7744,Z2364,Z2364⟩,Z3759⟩,⟨⟨(R u79 Z748 79),Z5440,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1759 u100 100) u102 102),Z7126,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,Z2594,Z4238⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4714,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1063,Z6742,Z1063,Z1063⟩,⟨(R (R Z2028 u111 111) u119 119),(R Z7340 u116 116),(R (R Z2028 u111 111) u119 119),(R (R Z2028 u111 111) u119 119)⟩,(R u44 Z3085 44)⟩,⟨⟨(R u1 Z408 1),Z5072,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u90 Z1267 90),Z6861,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2179,Z7629,Z2179,Z2179⟩,Z3493⟩,⟨⟨(R u79 Z647 79),Z5301,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1495 u95 95) u125 125),Z7001,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨(R Z2400 u102 102),(R Z7779 u116 116),(R Z2400 u102 102),(R Z2400 u102 102)⟩,Z3823⟩,⟨⟨(R u79 Z792 79),Z5636,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u44 (R u36 Z1820 36) 44),Z7157,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,(R u49 Z2719 49),(R Z4304 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4326,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5704,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z1825 36),(R Z7167 u116 116),(R u36 Z1825 36),(R u36 Z1825 36)⟩,Z2753⟩,⟨⟨(R u1 Z213 1),Z4732,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1071 u86 86),Z6748,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2033,(R Z7392 u116 116),Z2033,Z2033⟩,(R u63 Z3127 63)⟩,⟨⟨(R u1 Z426 1),(R Z5084 u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1315 90),Z6872,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R Z2185 u108 108),Z7644,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3519⟩,⟨⟨(R u79 Z659 79),(R Z5316 u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1502,Z7009,Z1502,Z1502⟩,⟨(R u44 Z2465 44),(R Z7795 u116 116),(R u44 Z2465 44),(R u44 Z2465 44)⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4500,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z940,Z5752,Z940,Z940⟩,⟨Z1894,Z7192,Z1894,Z1894⟩,(R (R Z2805 u86 86) u102 102)⟩,⟨⟨Z267,Z4782,Z267,Z267⟩,⟨(R u24 Z1090 24),Z6780,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2065,Z7445,Z2065,Z2065⟩,Z3220⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z5189,(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨(R u90 Z1332 90),Z6899,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R u44 (R u36 Z2250 36) 44),Z7691,(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,Z3598⟩,⟨⟨Z697,(R Z5366 u86 86),Z697,Z697⟩,⟨(R u90 Z1533 90),Z7036,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2531 113),Z7839,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4552,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z974,Z5872,Z974,Z974⟩,⟨Z1933,Z7238,Z1933,Z1933⟩,(R u49 Z2921 49)⟩,⟨⟨(R u79 Z331 79),Z4802,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u24 Z1184 24),Z6817,(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2116,Z7568,Z2116,Z2116⟩,(R u128 Z3316 128)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z5211,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R (R Z1392 u95 95) u123 123),Z6937,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R (R Z2345 u111 111) u125 125),Z7722,(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,Z3686⟩,⟨⟨Z720,(R Z5400 u86 86),Z720,Z720⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7104 u116 116),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2547 49),Z4164⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4672,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1010,(R Z6728 u116 116),Z1010,Z1010⟩,⟨Z1989,(R Z7275 u116 116),Z1989,Z1989⟩,(R u90 Z3004 90)⟩,⟨⟨Z386,(R Z4873 u102 102),Z386,Z386⟩,⟨(R u24 Z1200 24),Z6841,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R u44 Z2150 44),Z7606,(R u44 Z2150 44),(R u44 Z2150 44)⟩,Z3417⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z5265,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨(R u90 Z1435 90),Z6986,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2380,Z7755,Z2380,Z2380⟩,Z3765⟩,⟨⟨(R u15 Z762 15),Z5461,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1765,(R Z7134 u116 116),Z1765,Z1765⟩,(R (R (R Z2645 u116 116) u119 119) u123 123),(R Z4268 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4348,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5721 u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u44 (R u36 Z1829 36) 44),(R Z7171 u116 116),(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,Z2769⟩,⟨⟨(R u65 Z227 65),Z4757,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1077 24),Z6753,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2039,Z7423,Z2039,Z2039⟩,Z3194⟩,⟨⟨(R u65 Z441 65),Z5099,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 Z1319 90),Z6880,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u44 Z2191 44),Z7653,(R u44 Z2191 44),(R u44 Z2191 44)⟩,Z3525⟩,⟨⟨Z676,(R Z5325 u86 86),Z676,Z676⟩,⟨Z1509,Z7014,Z1509,Z1509⟩,⟨(R (R Z2502 u108 108) u111 111),(R Z7805 u116 116),(R (R Z2502 u108 108) u111 111),(R (R Z2502 u108 108) u111 111)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4518 u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z952,(R Z5797 u102 102),Z952,Z952⟩,⟨(R Z1918 u102 102),Z7200,(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R u63 Z2826 63)⟩,⟨⟨Z275,(R Z4787 u86 86),Z275,Z275⟩,⟨Z1094,Z6785,Z1094,Z1094⟩,⟨(R (R Z2078 u100 100) u102 102),Z7452,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,(R u63 Z3238 63)⟩,⟨⟨(R u90 Z491 90),(R Z5195 u86 86),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u90 Z1336 90),Z6905,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u44 (R u36 Z2259 36) 44),Z7697,(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,Z3614⟩,⟨⟨Z705,(R Z5371 u86 86),Z705,Z705⟩,⟨(R u90 Z1545 90),Z7058,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2535 113),Z7851,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z4006⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4600 u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z980,Z6027,Z980,Z980⟩,⟨Z1938,(R Z7245 u116 116),Z1938,Z1938⟩,(R u113 Z2947 113)⟩,⟨⟨(R u79 Z341 79),Z4811,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u24 Z1188 24),Z6828,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2135,Z7589,Z2135,Z2135⟩,Z3324⟩,⟨⟨(R u79 Z550 79),Z5216,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1403,Z6961,Z1403,Z1403⟩,⟨Z2350,Z7733,Z2350,Z2350⟩,Z3706⟩,⟨⟨(R u15 Z726 15),(R Z5406 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7118,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2551 49),Z4184⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4684,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R Z1021 u88 88) u116 116),Z6733,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2002,Z7288,Z2002,Z2002⟩,(R u90 Z3010 90)⟩,⟨⟨Z397,Z4886,Z397,Z397⟩,⟨Z1235,Z6846,Z1235,Z1235⟩,⟨Z2154,Z7612,Z2154,Z2154⟩,Z3456⟩,⟨⟨(R (R u76 Z617 76) u108 108),(R Z5284 u102 102),(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨Z1452,Z6993,Z1452,Z1452⟩,⟨Z2387,(R Z7763 u116 116),Z2387,Z2387⟩,Z3774⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z5480 u102 102),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1785,Z7144,Z1785,Z1785⟩,(R u36 Z2664 36),(R Z4284 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4360,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z887,Z5728,Z887,Z887⟩,⟨(R u44 (R u36 Z1833 36) 44),Z7180,(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,Z2777⟩,⟨⟨(R u65 Z238 65),Z4769,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1081,Z6757,Z1081,Z1081⟩,⟨(R u36 Z2043 36),(R Z7431 u116 116),(R u36 Z2043 36),(R u36 Z2043 36)⟩,(R Z3199 u64 64)⟩,⟨⟨(R u65 Z450 65),Z5136,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 Z1323 90),Z6886,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R (R (R Z2238 u108 108) u111 111) u123 123),(R Z7670 u116 116),(R (R (R Z2238 u108 108) u111 111) u123 123),(R (R (R Z2238 u108 108) u111 111) u123 123)⟩,Z3559⟩,⟨⟨Z688,(R Z5349 u86 86),Z688,Z688⟩,⟨Z1516,Z7020,Z1516,Z1516⟩,⟨(R u49 Z2518 49),(R Z7815 u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4532,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z965,(R Z5813 u102 102),Z965,Z965⟩,⟨Z1923,Z7220,Z1923,Z1923⟩,(R u24 Z2875 24)⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z4792 u86 86),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u24 Z1130 24),Z6792,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R (R Z2082 u100 100) u102 102),Z7460,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,(R u128 (R u127 Z3293 127) 128)⟩,⟨⟨(R u90 (R u76 Z499 76) 90),(R Z5201 u86 86),(R u90 (R u76 Z499 76) 90),(R u90 (R u76 Z499 76) 90)⟩,⟨(R u90 Z1340 90),Z6909,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2318,Z7706,Z2318,Z2318⟩,Z3637⟩,⟨⟨Z711,(R (R Z5386 u86 86) u102 102),Z711,Z711⟩,⟨(R u63 (R u15 Z1572 15) 63),Z7072,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u113 Z2539 113),Z4040⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4616 u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z985,Z6714,Z985,Z985⟩,⟨Z1942,Z7250,Z1942,Z1942⟩,(R Z2987 u26 26)⟩,⟨⟨Z349,(R Z4850 u102 102),Z349,Z349⟩,⟨(R u24 Z1192 24),Z6832,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u44 Z2140 44),(R Z7594 u116 116),(R u44 Z2140 44),(R u44 Z2140 44)⟩,Z3342⟩,⟨⟨(R u79 Z557 79),Z5221,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u90 Z1422 90),Z6972,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2358,Z7740,Z2358,Z2358⟩,Z3739⟩,⟨⟨(R u79 Z743 79),(R Z5415 u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u36 Z1723 36),Z7122,(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R u113 Z2575 113),Z4202⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4696,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1045,Z6738,Z1045,Z1045⟩,⟨(R (R Z2024 u111 111) u119 119),Z7305,(R (R Z2024 u111 111) u119 119),(R (R Z2024 u111 111) u119 119)⟩,(R u63 Z3025 63)⟩,⟨⟨(R Z404 u88 88),Z5058,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u90 Z1262 90),(R Z6853 u116 116),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2168,(R Z7620 u116 116),Z2168,Z2168⟩,Z3488⟩,⟨⟨(R u15 Z634 15),Z5295,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1481,(R Z6998 u116 116),Z1481,Z1481⟩,⟨(R Z2396 u102 102),(R Z7767 u116 116),(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3814⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z5506,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R Z1815 u100 100),Z7151,(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2700,(R Z4298 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4472,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u90 Z905 90),Z5741,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u36 Z1837 36),Z7186,(R u36 Z1837 36),(R u36 Z1837 36)⟩,(R Z2801 u86 86)⟩,⟨⟨Z256,Z4778,Z256,Z256⟩,⟨Z1086,Z6763,Z1086,Z1086⟩,⟨(R u36 Z2047 36),Z7437,(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R u128 Z3215 128)⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z5146,(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨(R u90 Z1327 90),Z6893,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u44 (R u36 Z2244 36) 44),(R Z7686 u116 116),(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,Z3589⟩,⟨⟨Z693,(R Z5360 u86 86),Z693,Z693⟩,⟨(R Z1526 u26 26),Z7032,(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨(R u113 Z2527 113),Z7828,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4542,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z970,Z5841,Z970,Z970⟩,⟨Z1929,Z7231,Z1929,Z1929⟩,(R (R (R Z2908 u88 88) u116 116) u119 119)⟩,⟨⟨(R u15 Z309 15),(R Z4796 u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),Z6812,(R (R (R Z1179 u88 88) u95 95) u119 119),(R (R (R Z1179 u88 88) u95 95) u119 119)⟩,⟨Z2107,(R Z7483 u116 116),Z2107,Z2107⟩,(R u128 (R u127 Z3297 127) 128)⟩,⟨⟨(R u90 Z504 90),(R Z5205 u86 86),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1381,Z6916,Z1381,Z1381⟩,⟨Z2339,(R Z7715 u116 116),Z2339,Z2339⟩,Z3668⟩,⟨⟨Z716,(R Z5393 u86 86),Z716,Z716⟩,⟨(R Z1629 u64 64),Z7098,(R Z1629 u64 64),(R Z1629 u64 64)⟩,(R u49 Z2543 49),Z4130⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4640,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z989 24),Z6722,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z1946,(R Z7262 u116 116),Z1946,Z1946⟩,(R Z2991 u26 26)⟩,⟨⟨Z366,Z4856,Z366,Z366⟩,⟨(R u24 Z1196 24),Z6837,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2146,Z7601,Z2146,Z2146⟩,Z3378⟩,⟨⟨(R u76 Z602 76),Z5260,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u76 Z1428 76),Z6980,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2367,(R Z7745 u116 116),Z2367,Z2367⟩,Z3761⟩,⟨⟨(R u79 Z751 79),Z5443,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1760 u100 100) u102 102),Z7128,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,(R u49 Z2597 49),Z4242⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4716,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1064,Z6744,Z1064,Z1064⟩,⟨(R (R Z2029 u111 111) u119 119),(R Z7359 u116 116),(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,Z3086⟩,⟨⟨(R u1 Z411 1),(R Z5077 u86 86),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u90 Z1268 90),Z6862,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2180,(R Z7631 u116 116),Z2180,Z2180⟩,Z3495⟩,⟨⟨(R u79 Z648 79),Z5307,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1496 u95 95) u125 125),Z7003,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7784 u116 116),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3826⟩,⟨⟨(R u79 Z793 79),Z5659,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u36 Z1821 36),Z7159,(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R u113 Z2732 113),(R Z4310 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22923 ok22923)
